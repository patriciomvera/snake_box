import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s31858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371702677753190219800) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 98418102403120) (lf 15503515783) (lf 15503515783)) (node (lf 876635) (lf 738675005847797786) (lf 876635) (lf 876635)) (node (lf 2056419) (lf 96764271755312) (lf 2056419) (lf 2056419))) (node (node (lf 11678113926) (lf 9298239962830412316700) (lf 11678113926) (lf 11678113926)) (node (lf 1450033) (lf 1071984266676387944) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 8191093047033168429088) (lf 6376087579) (lf 6376087579)) (node (lf 9445881521099734106334) (lf 999907975236288582) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12416393365) (lf 8412616123096857378880) (lf 12416393365) (lf 12416393365)) (node (lf 4362543145) (lf 6936768483318561112078) (lf 4362543145) (lf 4362543145)) (node (lf 64328208785445) (lf 8781695102167609573408) (lf 64328208785445) (lf 64328208785445)) (lf 3293467)) (node (node (lf 8191210140627843072142) (lf 135799619026964) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 8781370836397368541204) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930667) (lf 999902477677985834) (lf 68727060930667) (lf 68727060930667)) (lf 3162463))) (node (node (node (lf 89070240841860) (lf 9371954879332323426328) (lf 89070240841860) (lf 89070240841860)) (node (lf 128105521225897) (lf 103366106054716) (lf 128105521225897) (lf 128105521225897)) (node (lf 5839167571) (lf 792718201376342042) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1044938474622844988) (lf 16443547829) (lf 16443547829))) (node (node (lf 1812127763) (lf 8412724196293774934056) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607913) (lf 5903651735997144842254) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826911) (lf 792721499911225376) (lf 1826911) (lf 1826911)) (node (lf 70926889590881) (lf 7248511056) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 102265185853586) (lf 8855464086054305038408) (lf 102265185853586) (lf 102265185853586)) (node (lf 67624059232299) (lf 846754802519474190) (lf 67624059232299) (lf 67624059232299)) (node (lf 131407277777095) (lf 8560081973902582349860) (lf 131407277777095) (lf 131407277777095)) (lf 3440943)) (node (node (lf 87046201075363972919820312) (lf 1112485875721568288) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197744801) (lf 81371108556820) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129856700463) (lf 108858899480618) (lf 62129856700463) (lf 62129856700463)) (lf 3195245))) (node (node (node (lf 4764852231) (lf 7822194192156302082076) (lf 4764852231) (lf 4764852231)) (node (lf 33538393350187) (lf 12013142084) (lf 33538393350187) (lf 33538393350187)) (node (lf 134154714497172) (lf 84668569911322) (lf 134154714497172) (lf 134154714497172)) (node (lf 8523833403) (lf 999902477678247996) (lf 8523833403) (lf 8523833403))) (node (node (lf 117108525670547) (lf 9298023798844391161900) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661720085) (lf 6936696425724523053070) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690051153) (lf 8781496943784004911136) (lf 53332690051153) (lf 53332690051153)) (node (lf 9482770506746634698944) (lf 1153043558988234844) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 103914386186389) (lf 9372063005305799114848) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 1071934784022380558) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500755017) (lf 1071946878650187812) (lf 66527500755017) (lf 66527500755017)) (lf 3375425)) (node (node (lf 6644129827) (lf 98417028988960) (lf 6644129827) (lf 6644129827)) (node (lf 55531042054213) (lf 81370035027988) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856946257) (lf 127550597431338) (lf 62129856946257) (lf 62129856946257)) (lf 3449251))) (node (node (node (lf 122891) (lf 8412580074508629049372) (lf 122891) (lf 122891)) (node (lf 61026184060943) (lf 122057803939920) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430052505) (lf 1071941381092245530) (lf 14430052505) (lf 14430052505)) (node (lf 140754468946108) (lf 6174670916) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10671546515) (lf 9298167915131978907694) (lf 10671546515) (lf 10671546515)) (node (lf 1564857) (lf 738668410388643854) (lf 1564857) (lf 1564857)) (node (lf 6913040483) (lf 9445624766435030515744) (lf 6913040483) (lf 6913040483)) (lf 3293455)) (node (node (lf 122606352326811) (lf 1044933529370951694) (lf 122606352326811) (lf 122606352326811)) (node (lf 106115557138605) (lf 7305604288900155785236) (lf 106115557138605) (lf 106115557138605)) (node (lf 132506789388489) (lf 999889284478255140) (lf 132506789388489) (lf 132506789388489)) (lf 3260747)) (node (node (lf 99517413499043) (lf 98417297424420) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259987013) (lf 1071938082557493268) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192074417) (lf 1071953475719954480) (lf 132507192074417) (lf 132507192074417)) (lf 837764093187670060)))) (node (node (node (node (lf 286727) (lf 7379472332187444281368) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 98418102501424) (lf 3288670245) (lf 3288670245)) (node (lf 7449747535) (lf 8560027925209495666714) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 999895881548021808) (lf 1859763) (lf 1859763))) (node (node (lf 401423) (lf 9297933719155262193694) (lf 401423) (lf 401423)) (node (lf 7583703087) (lf 6051198666989325418510) (lf 7583703087) (lf 7583703087)) (node (lf 68725987057755) (lf 792721498568998944) (lf 68725987057755) (lf 68725987057755)) (node (lf 9408965512754617893054) (lf 1153030364848586822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 50031738707987) (lf 9150593972437638709312) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 792711605917188110) (lf 12416622745) (lf 12416622745)) (node (lf 134155989721314) (lf 846766893926006820) (lf 134155989721314) (lf 134155989721314)) (lf 3326241)) (node (node (lf 35736342749213) (lf 806241100657721370) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 7305649324896429572116) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930661) (lf 1153024867290284074) (lf 68727060930661) (lf 68727060930661)) (lf 3318163))) (node (node (node (lf 565253) (lf 6346391615862070296604) (lf 565253) (lf 565253)) (node (lf 1044936280432255140) (lf 103362079621180) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 117661972979858) (lf 792718204060696602) (lf 117661972979858) (lf 117661972979858)) (node (lf 974935) (lf 891816085681651772) (lf 974935) (lf 974935))) (node (node (lf 10403111059) (lf 8855464068462118993960) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564880044) (lf 6936669404126758780942) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 69825364418591) (lf 8191147090228696973344) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926621089889) (lf 122053039210576) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 51129505521691) (lf 8855473093253559795784) (lf 51129505521691) (lf 51129505521691)) (node (lf 105016045559963) (lf 78070694838286) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143297191) (lf 846766896073637924) (lf 131407143297191) (lf 131407143297191)) (lf 3391797)) (node (node (lf 123705863954585) (lf 1112492472791433248) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 792714904452071444) (lf 106115557105825) (lf 106115557105825)) (node (lf 110621361578709332567638062) (lf 127550328799274) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342701))) (node (node (node (lf 13355901063) (lf 9297933718055750565916) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 127555362160708) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104422856248672278) (lf 1071941381092048922) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139654890217658) (lf 8560289152679581302844) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 117110136316053) (lf 8486403088396713525292) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 720654011879129102) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332689952801) (lf 87967104794656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195139) (lf 1071984262045859944) (lf 3195139) (lf 3195139))) (node (node (lf 12684894365) (lf 9150666049822886068324) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977629) (lf 1071934784022478862) (lf 35738221977629) (lf 35738221977629)) (node (lf 66527500738633) (lf 90166128148516) (lf 66527500738633) (lf 66527500738633)) (lf 3195205)) (node (node (lf 1351717) (lf 1071944680231256096) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 891794096254402580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 70926084202577) (lf 7305757426680649449520) (lf 70926084202577) (lf 70926084202577)) (lf 3383707))) (node (node (node (lf 1417349) (lf 9298059818845317169180) (lf 1417349) (lf 1417349)) (node (lf 97318524477583) (lf 12013371472) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711950537) (lf 8781650062872800903194) (lf 16711950537) (lf 16711950537)) (node (lf 70927023726687) (lf 130849266335812) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14429642887) (lf 9297996781644673400884) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 8781388847497343172622) (lf 1466535) (lf 1466535)) (node (lf 15504007331) (lf 87968178634784) (lf 15504007331) (lf 15504007331)) (lf 3195157)) (node (node (lf 122606352326799) (lf 135799216373774) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298023808194401697964) (lf 693635713723482132) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 136904835670185) (lf 8781695104366632828964) (lf 136904835670185) (lf 136904835670185)) (lf 3211601)) (node (node (lf 8412490009117514285188) (lf 135801497583658) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 6493974574551758274586) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507124957360) (lf 8191246178216592326704) (lf 132507124957360) (lf 132507124957360)) (lf 1080987063388209219)))) (node (node (node (node (lf 548899) (lf 7379535382582227583000) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 135801497944112) (lf 7046832169) (lf 7046832169)) (node (lf 5302181903) (lf 846761396367867930) (lf 5302181903) (lf 5302181903)) (node (lf 7852564565) (lf 8781695110963702595632) (lf 7852564565) (lf 7852564565))) (node (node (lf 401441) (lf 8264916056523206393896) (lf 401441) (lf 401441)) (node (lf 91882494649641645491191848) (lf 666610814739972110) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53332555767837) (lf 87966299275296) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023841345) (lf 1071965570348056646) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 85232590957988797898440714) (lf 9298239982621621616704) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 8781442890692871716878) (lf 16711688377) (lf 16711688377)) (node (lf 134155989721252) (lf 1044925280483098660) (lf 134155989721252) (lf 134155989721252)) (lf 3326245)) (node (node (lf 4362346527) (lf 135800021549082) (lf 4362346527) (lf 4362346527)) (node (lf 1581121) (lf 8560027921910960783380) (lf 1581121) (lf 1581121)) (node (lf 13429734148749317144620) (lf 122052099473450) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3514795))) (node (node (node (lf 1220741) (lf 8412471988117571960860) (lf 1220741) (lf 1220741)) (node (lf 32438613270563) (lf 999902483382517820) (lf 32438613270563) (lf 32438613270563)) (node (lf 46734814781461) (lf 846761397710192666) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023639) (lf 8781541995173441486908) (lf 2023639) (lf 2023639))) (node (node (lf 29138736029715) (lf 7084360466799689891884) (lf 29138736029715) (lf 29138736029715)) (node (lf 483379) (lf 8191048001141289992206) (lf 483379) (lf 483379)) (node (lf 140202833862815) (lf 9445525687243228184608) (lf 140202833862815) (lf 140202833862815)) (node (lf 116061638510497148659695712) (lf 1071984262045827152) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 33537319477269) (lf 9298185950421209350228) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126004372998078618) (lf 78072573886478) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266164902) (lf 8781496945983028166692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408183)) (node (node (lf 1008894837821505688) (lf 135800424005664) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695665) (lf 9445525680646158417940) (lf 141300197695665) (lf 141300197695665)) (node (lf 139654084813030) (lf 122052099670058) (lf 139654084813030) (lf 139654084813030)) (lf 3309935))) (node (node (node (lf 335879) (lf 7084387479601361141788) (lf 335879) (lf 335879)) (node (lf 103915728511141) (lf 108863664291910) (lf 103915728511141) (lf 103915728511141)) (node (lf 14967038103) (lf 999883785980477466) (lf 14967038103) (lf 14967038103)) (node (lf 70926889492541) (lf 1071960072790048828) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7822230220957885309074) (lf 8412724198492798189612) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702322458773) (lf 8781370833098833657870) (lf 134702322458773) (lf 134702322458773)) (node (lf 70925010313249) (lf 1071944679626932256) (lf 70925010313249) (lf 70925010313249)) (lf 3326211)) (node (node (lf 18144022454287) (lf 1112477078420455438) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 1044913186124136462) (lf 33538661785629) (lf 33538661785629)) (node (lf 108807751488355205487820872) (lf 1071946878650286116) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342661)) (node (node (lf 55528894308389) (lf 846775147242684452) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 81371108868116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129722695729) (lf 846773494217146416) (lf 62129722695729) (lf 62129722695729)) (lf 1080947480969371672))) (node (node (node (lf 3154370575) (lf 8855446047466539712540) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221903) (lf 130849870561360) (lf 131403519221903) (lf 131403519221903)) (node (lf 1008923978503880856) (lf 1153006175593005082) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304358985919) (lf 7248511044) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 2214797333) (lf 8855464075059188760628) (lf 2214797333) (lf 2214797333)) (node (lf 2023615) (lf 891790796242894862) (lf 2023615) (lf 2023615)) (node (lf 59930162520101) (lf 1044923081460252704) (lf 59930162520101) (lf 59930162520101)) (lf 3326229)) (node (node (lf 105014032031887) (lf 98416223141908) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808193998979228) (lf 6936696429023057936404) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9150666052579047833768) (lf 96763197653034) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490133)) (node (node (lf 3154452519) (lf 16576544810) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 720660608143589402) (lf 15638012103) (lf 15638012103)) (node (lf 111830139851395718072385586) (lf 96763197915184) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 6198808653873847435288)))) (node (node (node (node (lf 1335429) (lf 8412616101106624823320) (lf 1335429) (lf 1335429)) (node (lf 128104984289447) (lf 98418102730800) (lf 128104984289447) (lf 128104984289447)) (node (lf 6510223439) (lf 999883785980166170) (lf 6510223439) (lf 6510223439)) (node (lf 16980549861) (lf 891816085010546748) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 8412580081105698816040) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 8559955861018387841038) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839366271999406669852) (lf 87968178323488) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70927023743073) (lf 1071965570348187718) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 837756402579759250) (lf 8855446071655795523656) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9150449853405299277976) (lf 846754800640425998) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 61029808136231) (lf 7305703376888051138596) (lf 61029808136231) (lf 61029808136231)) (lf 3244331)) (node (node (lf 4362346525) (lf 1112479278651703328) (lf 4362346525) (lf 4362346525)) (node (lf 96718788228421268288241712) (lf 81369229508628) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1957999) (lf 140746078847018) (lf 1957999) (lf 1957999)) (lf 3424613))) (node (node (node (lf 122887) (lf 6641602571436743295004) (lf 122887) (lf 122887)) (node (lf 90068884532266470469812234) (lf 1071960077420576828) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 8781496940485470027802) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956185273) (lf 1044938474622943292) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980840616371656237074) (lf 7084387488397454164012) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1532083) (lf 9445426598155821203470) (lf 1532083) (lf 1532083)) (node (lf 139653010940062) (lf 846764697050382368) (lf 139653010940062) (lf 139653010940062)) (node (lf 141304224686273) (lf 1153052355081388112) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 88521223397525) (lf 9150666047623862812768) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026781) (lf 78071500242958) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500755045) (lf 90166128050212) (lf 66527500755045) (lf 66527500755045)) (lf 3277117)) (node (node (lf 1008911880453062808) (lf 87968916832288) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595545760) (lf 8191201126827155750932) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139654017630382) (lf 140746079043626) (lf 139654017630382) (lf 139654017630382)) (lf 3391859))) (node (node (node (lf 335897) (lf 8855274910680699322396) (lf 335897) (lf 335897)) (node (lf 103365905588388) (lf 6174670899) (lf 103365905588388) (lf 103365905588388)) (node (lf 14430150857) (lf 1153006175592775706) (lf 14430150857) (lf 14430150857)) (node (lf 141304224768189) (lf 999907975236206660) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 2080579607) (lf 9298276000423524368428) (lf 2080579607) (lf 2080579607)) (node (lf 9002839869819446395028) (lf 6936714440123032567822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321377) (lf 8191246169420499304480) (lf 15101321377) (lf 15101321377)) (lf 3326217)) (node (node (lf 86441664369572614550765582) (lf 98415820701710) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 95509714830349899919622172) (lf 5903651739295679725588) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136905372803303) (lf 90167201988644) (lf 136905372803303) (lf 136905372803303)) (lf 3293511)) (node (node (lf 88255274378863047984037892) (lf 891811143516471332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126457260597382) (lf 81371108966420) (lf 126457260597382) (lf 126457260597382)) (node (lf 70926084153425) (lf 96763197816880) (lf 70926084153425) (lf 70926084153425)) (lf 954848888546885643))) (node (node (node (lf 81605370723245044522893318) (lf 8855464061865049227292) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1071961176731410598) (lf 12013371484) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 738678304382681120) (lf 6376104027) (lf 6376104027)) (node (lf 140204578824415) (lf 127550597431364) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10268893333) (lf 8412616119798322495546) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 1044913185855193102) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 999887085454999584) (lf 57731139018789) (lf 57731139018789)) (lf 3162395)) (node (node (lf 122608365592719) (lf 98416223453204) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 720657310414012436) (lf 8523341883) (lf 8523341883)) (node (lf 7449960547) (lf 1153018270220419114) (lf 7449960547) (lf 7449960547)) (lf 3244381)) (node (node (lf 11745419427) (lf 12013371434) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 720660610022637594) (lf 876623) (lf 876623)) (node (lf 2007251) (lf 1071953475720052784) (lf 2007251) (lf 2007251)) (lf 7379400274593406222360))))) (node (node (node (node (node (lf 155653) (lf 6641602569237720039448) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 135801497747504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12175328519692063621130) (lf 738675006653104154) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2056403) (lf 1071953475720151088) (lf 2056403) (lf 2056403))) (node (node (lf 11678236815) (lf 9298275991627431346204) (lf 11678236815) (lf 11678236815)) (node (lf 35737416622121) (lf 1153052358504087662) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107586587) (lf 8560027928508030550048) (lf 6107586587) (lf 6107586587)) (node (lf 9445881521099734106302) (lf 1044943972181082182) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416458905) (lf 9298059838636526469184) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 792711604306575374) (lf 8120639513) (lf 8120639513)) (node (lf 107598678076773038304280612) (lf 1071944679627259936) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326235)) (node (node (lf 8191210140077751713934) (lf 806232304564568090) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 9445453623052120358932) (lf 12819325103) (lf 12819325103)) (node (lf 68726792478821) (lf 1044938474622779434) (lf 68726792478821) (lf 68726792478821)) (lf 3211615))) (node (node (node (lf 1089541) (lf 9298239960631389061144) (lf 1089541) (lf 1089541)) (node (lf 1044931881915957412) (lf 135802303053884) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14430150867) (lf 792718202181648410) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 103361341325372) (lf 16443416757) (lf 16443416757))) (node (node (lf 82814444134824463330082835) (lf 8855446054063609479208) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 864788446912544936) (lf 6051225688587089690638) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825498701915) (lf 7305703374689027883040) (lf 69825498701915) (lf 69825498701915)) (node (lf 70926889590849) (lf 130849266434128) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1286173) (lf 9150611991234194735176) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 8781496933888400261134) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407277777063) (lf 8781442902787499622436) (lf 131407277777063) (lf 131407277777063)) (lf 3457327)) (node (node (lf 88521357631641) (lf 846764694902824992) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557171377) (lf 1071938082556952596) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826438291503) (lf 1071965570347876394) (lf 69826438291503) (lf 69826438291503)) (lf 3244397))) (node (node (node (lf 10134610055) (lf 8264916049926136627228) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416811) (lf 7986610244) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 999883785980379162) (lf 1761367) (lf 1761367)) (node (lf 17114833147) (lf 103361341521980) (lf 17114833147) (lf 17114833147))) (node (node (lf 117110136283283) (lf 9371810775139363586092) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 720654010268516366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 70925010329693) (lf 9445579730438756728864) (lf 70925010329693) (lf 70925010329693)) (node (lf 9482770504547611443392) (lf 127550597431388) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 12684861595) (lf 9372081019704308629600) (lf 12684861595) (lf 12684861595)) (node (lf 33539064438813) (lf 1152999578523009038) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642341) (lf 1153011673150816292) (lf 66528037642341) (lf 66528037642341)) (lf 3408193)) (node (node (lf 11208532131) (lf 87968917061664) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910847266882) (lf 81371108769812) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129856946225) (lf 130849266565162) (lf 62129856946225) (lf 62129856946225)) (lf 3187075))) (node (node (node (lf 221195) (lf 9298023790048298139676) (lf 221195) (lf 221195)) (node (lf 61027123585067) (lf 135804584968272) (lf 61027123585067) (lf 61027123585067)) (node (lf 16711868569) (lf 1153006175592874010) (lf 16711868569) (lf 16711868569)) (node (lf 139105000128700) (lf 122052099571780) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 14429642899) (lf 7084387492795500675124) (lf 14429642899) (lf 14429642899)) (node (lf 1515687) (lf 8191093037137563779086) (lf 1515687) (lf 1515687)) (node (lf 106993846205060452603936802) (lf 87967104892960) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3326223)) (node (node (lf 88521357582479) (lf 78072573747214) (lf 88521357582479) (lf 88521357582479)) (node (lf 139101174472885) (lf 693635711844433940) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506789388457) (lf 8781650068370359042084) (lf 132506789388457) (lf 132506789388457)) (lf 3293515)) (node (node (lf 125906229502117) (lf 1071955128611618852) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 1153002877058121748) (lf 4899528773) (lf 4899528773)) (node (lf 141303419363505) (lf 1153018270220582960) (lf 141303419363505) (lf 141303419363505)) (lf 1026915279751897132)))) (node (node (node (node (lf 548871) (lf 8412490000317058220056) (lf 548871) (lf 548871)) (node (lf 57727649128485) (lf 96765009854512) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465167) (lf 738675008532152346) (lf 5436465167) (lf 5436465167)) (node (lf 1728691) (lf 8781650074967428808752) (lf 1728691) (lf 1728691))) (node (node (lf 663567) (lf 9297942726354516951070) (lf 663567) (lf 663567)) (node (lf 4362477609) (lf 666610812995141646) (lf 4362477609) (lf 4362477609)) (node (lf 68725718605909) (lf 846764694902751264) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105473) (lf 999907975236386886) (lf 2105473) (lf 2105473))) (node (node (lf 85231410240267290920763402) (lf 9298167925027583557696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 8191147080333092323342) (lf 16711622837) (lf 16711622837)) (node (lf 1099005867797004452) (lf 90164517224484) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3178789)) (node (node (lf 53328528793629) (lf 98416626106394) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 738671708118220820) (lf 17114325167) (lf 17114325167)) (node (lf 62129722662957) (lf 108856349327402) (lf 62129722662957) (lf 62129722662957)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 9297870667660967264284) (lf 2483200005) (lf 2483200005)) (node (lf 25841543503907) (lf 135802303152188) (lf 25841543503907) (lf 25841543503907)) (node (lf 1744981) (lf 8781442897289941483546) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 891816086486958140) (lf 2040055) (lf 2040055))) (node (node (lf 14161240211) (lf 9298185926231953539112) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880040) (lf 693632412504244238) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 105785658228184424664186958) (lf 8560081971703559094304) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926621089857) (lf 1071978764487606352) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 33537051025429) (lf 9150620998433449492552) (lf 33537051025429) (lf 33537051025429)) (node (lf 138001394393243) (lf 78071500144654) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076870068535266394310) (lf 8191201135623248773156) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424565)) (node (node (lf 123705863938201) (lf 87965494042656) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197728433) (lf 8191147083631627206676) (lf 141300197728433) (lf 141300197728433)) (node (lf 110621361578709332299202606) (lf 7248412714) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3211631))) (node (node (node (lf 13356032135) (lf 6862999529118679597084) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 12013371460) (lf 59926672416805) (lf 59926672416805)) (node (lf 14967038163) (lf 891797393983979546) (lf 14967038163) (lf 14967038163)) (node (lf 2072701) (lf 999902478617788476) (lf 2072701) (lf 2072701))) (node (node (lf 117110136348821) (lf 9298059827641410191404) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 8191075022739054264334) (lf 101716973625493) (lf 101716973625493)) (node (lf 70925010329633) (lf 999887084515262496) (lf 70925010329633) (lf 70925010329633)) (node (lf 3227907) (lf 1153052355081388140) (lf 3227907) (lf 3227907))) (node (node (lf 12684861589) (lf 9298240002412830916708) (lf 12684861589) (lf 12684861589)) (node (lf 68723839311925) (lf 1152999578523107342) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500738601) (lf 999889283538616356) (lf 66527500738601) (lf 66527500738601)) (lf 3227973)) (node (node (lf 29139809902627) (lf 1153019921635999776) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630279) (lf 81370035126292) (lf 1630279) (lf 1630279)) (node (lf 70926084202545) (lf 846773492338098224) (lf 70926084202545) (lf 70926084202545)) (lf 3408255))) (node (node (node (lf 1417373) (lf 8412670146501176623132) (lf 1417373) (lf 1417373)) (node (lf 131403519221927) (lf 16576774224) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101141145) (lf 9445732849527552720922) (lf 15101141145) (lf 15101141145)) (node (lf 115457138711704186634747966) (lf 140746078945348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1253401) (lf 9298023803242437673012) (lf 1253401) (lf 1253401)) (node (lf 1466519) (lf 9445471634152094990350) (lf 1466519) (lf 1466519)) (node (lf 126459139874978) (lf 1071944679627030560) (lf 126459139874978) (lf 126459139874978)) (lf 3227925)) (node (node (lf 122608365609119) (lf 1071955127135223822) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697948) (lf 6051252713483388846100) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9150666052579048063176) (lf 1071946878650515492) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244369)) (node (node (lf 8412526037914533249156) (lf 103366105989162) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 6936696432321592819738) (lf 5436416069) (lf 5436416069)) (node (lf 140753663541424) (lf 891809490490933296) (lf 140753663541424) (lf 140753663541424)) (lf 1135030259721961483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297996766251510611992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 89464347826477860678582308) (lf 999897535378866224) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7449862223) (lf 84666959085594) (lf 7449862223) (lf 7449862223)) (node (lf 7852433461) (lf 1071953475720282160) (lf 7852433461) (lf 7852433461))) (node (node (lf 663585) (lf 6862999535715749363752) (lf 663585) (lf 663585)) (node (lf 97318524526761) (lf 666610815545278478) (lf 97318524526761) (lf 97318524526761)) (node (lf 68725987057693) (lf 87967104581664) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023808625) (lf 999907976175927366) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 85232590957989897410068490) (lf 9372026958916594040896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416524441) (lf 9445525677347623534606) (lf 12416524441) (lf 12416524441)) (node (lf 1892455) (lf 1071946878649974820) (lf 1892455) (lf 1892455)) (lf 3408169)) (node (node (lf 6509830175) (lf 98416626335770) (lf 6509830175) (lf 6509830175)) (node (lf 70922862567473) (lf 8781388850795878055956) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314407980) (lf 127550328700970) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539297))) (node (node (node (lf 1351813) (lf 8855193845887406506012) (lf 1351813) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 1112511166368432188) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 64327672045637) (lf 846761398515499034) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 9445624781828193304636) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 7379508371979579588652) (lf 46732801187861) (lf 46732801187861)) (node (lf 417827) (lf 8559982882616152113166) (lf 417827) (lf 417827)) (node (lf 140202699579551) (lf 846764695439769632) (lf 140202699579551) (lf 140202699579551)) (node (lf 116061638510497148122693696) (lf 1153049056546455632) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 51129505521685) (lf 9298167937122211463254) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548349) (lf 1071934784022282254) (lf 1548349) (lf 1548349)) (node (lf 9076870067985174806694) (lf 9445579732637779984420) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567)) (node (node (lf 8265006124671624773784) (lf 1112497970349654048) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197695649) (lf 846758098370002964) (lf 141300197695649) (lf 141300197695649)) (node (lf 131957436235950) (lf 127550328897578) (lf 131957436235950) (lf 131957436235950)) (lf 3342703))) (node (node (node (lf 598023) (lf 7379535384781250838556) (lf 598023) (lf 598023)) (node (lf 11879686309) (lf 108859637760070) (lf 11879686309) (lf 11879686309)) (node (lf 14430036119) (lf 1044919782925271066) (lf 14430036119) (lf 14430036119)) (node (lf 70926889361469) (lf 1153024867290677308) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 7822230218758660702340) (lf 9298167914032467279916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 6936804533563976614036) (lf 9445453619753585475598) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 70925010214945) (lf 1153009474127560736) (lf 70925010214945) (lf 70925010214945)) (lf 3383707)) (node (node (lf 52229017165851) (lf 806234502782550030) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 9445777878926756741134) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807456308923179341512744) (lf 1153011673150914596) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439)) (node (node (lf 55528894341157) (lf 1112492473059868708) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1071938082557263892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 70926084186193) (lf 9445579739234849751088) (lf 70926084186193) (lf 70926084186193)) (lf 774704902311346204))) (node (node (node (lf 5301854223) (lf 9150593952646429409308) (lf 5301854223) (lf 5301854223)) (node (lf 131403384938639) (lf 135805658841168) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867253227672) (lf 738678302637850656) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304358887647) (lf 130849266434116) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 31338296188949) (lf 9298239976024551850036) (lf 31338296188949) (lf 31338296188949)) (node (lf 1368215) (lf 78070694625294) (lf 1368215) (lf 1368215)) (node (lf 55531981545509) (lf 87968178733088) (lf 55531981545509) (lf 55531981545509)) (lf 3375385)) (node (node (lf 122606218076303) (lf 806241100255068180) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592303) (lf 720657308803399700) (lf 4362592303) (lf 4362592303)) (node (lf 9150666052578913616040) (lf 999895880608120874) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359063)) (node (node (lf 6912598055) (lf 12013240362) (lf 6912598055) (lf 6912598055)) (node (lf 15570903238) (lf 720660608948895770) (lf 15570903238) (lf 15570903238)) (node (lf 2023669) (lf 999895880608383024) (lf 2023669) (lf 2023669)) (lf 6346382606463792283672)))) (node (node (node (node (lf 1204359) (lf 9298059816646293913624) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 135801498075184) (lf 101716705222821) (lf 101716705222821)) (node (lf 7583965263) (lf 1044919782924959770) (lf 7583965263) (lf 7583965263)) (node (lf 16980549845) (lf 103359462277180) (lf 16980549845) (lf 16980549845))) (node (node (lf 1543675923) (lf 8412616109902717845544) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 666610817424326670) (lf 132504104607919) (lf 132504104607919)) (node (lf 12839492374438441861148) (lf 1071944679626719264) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023743041) (lf 1153030364848816198) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 86871888846994) (lf 9298167929425630068808) (lf 86871888846994) (lf 86871888846994)) (node (lf 1531963) (lf 846754801445732366) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798886) (lf 792723699739787300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260715)) (node (node (lf 6509830173) (lf 98417028448288) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268019740704) (lf 81370034814996) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856929895) (lf 108857020432426) (lf 62129856929895) (lf 62129856929895)) (lf 3408231))) (node (node (node (lf 188423) (lf 6862963500321660567580) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 108863664209988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308438262509879316) (lf 9445579727140221845530) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018041) (lf 103361341423676) (lf 17249018041) (lf 17249018041))) (node (node (lf 83418980840616371454885892) (lf 9297996777246626889772) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466531) (lf 6051252710184853962766) (lf 1466531) (lf 1466531)) (node (lf 1144037465621446814) (lf 8191201133424225517600) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9482770506747171700960) (lf 1044957166320730204) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10805813403) (lf 9298240000213807661152) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311931) (lf 999877188910710798) (lf 68723839311931) (lf 68723839311931)) (node (lf 57731273498697) (lf 999889283538518052) (lf 57731273498697) (lf 57731273498697)) (lf 3309885)) (node (node (lf 1335331) (lf 135800424103968) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 8781496937186935144468) (lf 565315) (lf 565315)) (node (lf 1974385) (lf 1044957166320730154) (lf 1974385) (lf 1974385)) (lf 3506547))) (node (node (node (lf 598041) (lf 9150422815860589019164) (lf 598041) (lf 598041)) (node (lf 1433647) (lf 12013240400) (lf 1433647) (lf 1433647)) (node (lf 14430150809) (lf 999883785980575770) (lf 14430150809) (lf 14430150809)) (node (lf 141304224719037) (lf 1044943972181000260) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5838675991) (lf 9372062976718496792620) (lf 5838675991) (lf 5838675991)) (node (lf 9002857884217955877012) (lf 738668408778031118) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 141302345490593) (lf 8560181050895361425440) (lf 141302345490593) (lf 141302345490593)) (lf 3162383)) (node (node (lf 88521357615255) (lf 135799216046094) (lf 88521357615255) (lf 88521357615255)) (node (lf 95509714830349899516968988) (lf 6051225691885624573972) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132506789404873) (lf 1071946878650384420) (lf 132506789404873) (lf 132506789404873)) (lf 3162443)) (node (node (lf 88255274414891845003001860) (lf 98417297195044) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126458200121478) (lf 999880488385232916) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129454063665) (lf 999895880608284720) (lf 62129454063665) (lf 62129454063665)) (lf 1008892084880637963))) (node (node (node (lf 96217938911367) (lf 9150611967044938924060) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071953480082833550) (lf 7986839644) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241869907) (lf 7305649331493499338784) (lf 6241869907) (lf 6241869907)) (node (lf 140204578824383) (lf 130849266565188) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10805780631) (lf 9298059835337991585850) (lf 10805780631) (lf 10805780631)) (node (lf 4362543157) (lf 78072573673486) (lf 4362543157) (lf 4362543157)) (node (lf 64328745918533) (lf 8781650066171335786528) (lf 64328745918533) (lf 64328745918533)) (lf 3195163)) (node (node (lf 8191075032088930599054) (lf 135799618797588) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 8191075026037589147668) (lf 12953575611) (lf 12953575611)) (node (lf 7449960491) (lf 103358656905258) (lf 7449960491) (lf 7449960491)) (lf 3277149)) (node (node (lf 15503515811) (lf 16576774186) (lf 15503515811) (lf 15503515811)) (node (lf 647179) (lf 8781370839695903424538) (lf 647179) (lf 647179)) (node (lf 2007219) (lf 1153018270220681264) (lf 2007219) (lf 2007219)) (lf 8264843990133075312664))))) (node (node (node (node (node (lf 286725) (lf 6862963498122637312024) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 891811144321777712) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 738675007458410522) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1153018270220779568) (lf 2056371) (lf 2056371))) (node (node (lf 95668115988614) (lf 9372062967922403770396) (lf 95668115988614) (lf 95668115988614)) (node (lf 62125695688745) (lf 5682263785514463297550) (lf 62125695688745) (lf 62125695688745)) (node (lf 8255135771) (lf 738678307067035680) (lf 8255135771) (lf 8255135771)) (node (lf 9445881521099733975230) (lf 108858899562566) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 828750302635278484) (lf 8412724209487914467392) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 7305703364793423233038) (lf 12953526453) (lf 12953526453)) (node (lf 128108474425509) (lf 1153009474127888416) (lf 128108474425509) (lf 128108474425509)) (lf 3522847)) (node (node (lf 1318945) (lf 1112477079225761818) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 738671705568083988) (lf 12819325087) (lf 12819325087)) (node (lf 59930565189677) (lf 103361341259818) (lf 59930565189677) (lf 59930565189677)) (lf 3277151))) (node (node (node (lf 172037) (lf 9298275989428408090648) (lf 172037) (lf 172037)) (node (lf 1044936279962468516) (lf 103359462211635) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295916691) (lf 792718202986954778) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 1071960072789721148) (lf 1040503) (lf 1040503))) (node (node (lf 10403094675) (lf 9298167911833444024360) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320616) (lf 693632410759413774) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53332690001951) (lf 792721500716531744) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889525345) (lf 140746079043664) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 18143888236565) (lf 9298185943824139583560) (lf 18143888236565) (lf 18143888236565)) (node (lf 67623924883483) (lf 9445579720543152078862) (lf 67623924883483) (lf 67623924883483)) (node (lf 128108608413863) (lf 846766894463025188) (lf 128108608413863) (lf 128108608413863)) (lf 3211569)) (node (node (lf 106113677910173) (lf 846775146974248992) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 792714902841458708) (lf 106115557171361) (lf 106115557171361)) (node (lf 110621361578709332567834702) (lf 6174670890) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3260781))) (node (node (node (lf 11208351879) (lf 8412490002516081475612) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 16576544836) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232641470535) (lf 1044919782925172762) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980598971) (lf 1071960072789917756) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321931657349) (lf 7822320301741961707564) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 7305631307199385174030) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690051105) (lf 891800691847757856) (lf 53332690051105) (lf 53332690051105)) (node (lf 9482761497348356702400) (lf 130849266565212) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10805813397) (lf 8855473108646722584676) (lf 10805813397) (lf 10805813397)) (node (lf 68723570860077) (lf 1044913185855602702) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227529) (lf 891802891542118436) (lf 62129454227529) (lf 62129454227529)) (lf 3547567)) (node (node (lf 15235063971) (lf 135800424333344) (lf 15235063971) (lf 15235063971)) (node (lf 11953868501719538221060) (lf 1071938082557165588) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 70926084202601) (lf 140746079174698) (lf 70926084202601) (lf 70926084202601)) (lf 3219847))) (node (node (node (lf 352267) (lf 8412616103305648078876) (lf 352267) (lf 352267)) (node (lf 61026049810447) (lf 127555362160720) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101239497) (lf 8560289133987883630618) (lf 15101239497) (lf 15101239497)) (node (lf 140754468896956) (lf 127550328799300) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 10671546503) (lf 8412553066105004310580) (lf 10671546503) (lf 10671546503)) (node (lf 1515671) (lf 8560027918612425900046) (lf 1515671) (lf 1515671)) (node (lf 15504023779) (lf 999887084515360800) (lf 15504023779) (lf 15504023779)) (lf 3522835)) (node (node (lf 122606352326807) (lf 98415821029390) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472877) (lf 693635712649740308) (lf 139101174472877) (lf 139101174472877)) (node (lf 136905372803273) (lf 9445732855025110859812) (lf 136905372803273) (lf 136905372803273)) (lf 3342667)) (node (node (lf 6641602578041397330052) (lf 1153019921904435236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 6051252716781923729434) (lf 5436416071) (lf 5436416071)) (node (lf 141303419314353) (lf 891809488611885104) (lf 141303419314353) (lf 141303419314353)) (lf 1135001672419213323)))) (node (node (node (node (lf 286739) (lf 9297933715856727310360) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 135801497845808) (lf 3825541157) (lf 3825541157)) (node (lf 6375989319) (lf 8781388854094412939290) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 9445732861622180626480) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604687) (lf 9298023791147809767454) (lf 3288604687) (lf 3288604687)) (node (lf 7583703081) (lf 6493920524759159963662) (lf 7583703081) (lf 7583703081)) (node (lf 68725718605853) (lf 87965493968928) (lf 68725718605853) (lf 68725718605853)) (node (lf 70927023841401) (lf 1044943972181180486) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 85232590831888008332066826) (lf 9371954901322555981888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 8560081961807954444302) (lf 12953526441) (lf 12953526441)) (node (lf 127558718603428) (lf 90165322530852) (lf 127558718603428) (lf 127558718603428)) (lf 3227941)) (node (node (lf 35736342749209) (lf 135800021450778) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 738671708923527188) (lf 17114325151) (lf 17114325151)) (node (lf 68726792429613) (lf 5369266218) (lf 68726792429613) (lf 68726792429613)) (lf 3440993))) (node (node (node (lf 4630683653) (lf 6346436651858344083484) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 103366106251324) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 9445525683944693301274) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089207) (lf 8191246184813662093372) (lf 2089207) (lf 2089207))) (node (node (lf 7748434236364146507923) (lf 8855220876281263800364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564863656) (lf 693632413309550606) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 105784551419033653416149022) (lf 792721502595579936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926620958785) (lf 1153043558988234832) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 51129237069845) (lf 9150666034429723279432) (lf 51129237069845) (lf 51129237069845)) (node (lf 855787295844221082) (lf 999877188910612494) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076870068535266394278) (lf 8560136017098110894116) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473717)) (node (node (lf 123708011454621) (lf 98417028661280) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728417) (lf 792714905525813268) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507192058031) (lf 130849266335786) (lf 132507192058031) (lf 132507192058031)) (lf 3260783))) (node (node (node (lf 891803995751956615) (lf 7084360458003596869660) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59927477755949) (lf 16576774212) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134471) (lf 891797394789285914) (lf 14430134471) (lf 14430134471)) (node (lf 68727732019293) (lf 8781650081564498575420) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6641530511650192507012) (lf 8265096202707324796972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 8560009904213916385294) (lf 103915996881045) (lf 103915996881045)) (node (lf 70925010313297) (lf 1044923081460056096) (lf 70925010313297) (lf 70925010313297)) (lf 3293443)) (node (node (lf 846764701413228692) (lf 9150666050922397696102) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738221912093) (lf 8560289127390813863950) (lf 35738221912093) (lf 35738221912093)) (node (lf 66528037642313) (lf 1044925280483409956) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 29140078338083) (lf 98417296883748) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687899719) (lf 999880487445594132) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084186217) (lf 846773493143404592) (lf 70926084186217) (lf 70926084186217)) (lf 3178881))) (node (node (node (lf 11544002692) (lf 9298113862040845713436) (lf 11544002692) (lf 11544002692)) (node (lf 105015240155279) (lf 130849266335795) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711753881) (lf 1044919783193903130) (lf 16711753881) (lf 16711753881)) (node (lf 141304358985967) (lf 122052099670084) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 18143619768341) (lf 8412616116499787612212) (lf 18143619768341) (lf 18143619768341)) (node (lf 1564839) (lf 792711602964348942) (lf 1564839) (lf 1564839)) (node (lf 1876069) (lf 1153009474127659040) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 87421577519247) (lf 1112477078823108628) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401632412) (lf 720657307058569236) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9150666052579048063144) (lf 96761587040298) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260753)) (node (node (lf 8412526040113556504708) (lf 16576446506) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028805) (lf 720660607338283034) (lf 7047028805) (lf 7047028805)) (node (lf 140753663492272) (lf 8781541988576371720240) (lf 140753663492272) (lf 140753663492272)) (lf 1135030259721961539)))) (node (node (node (node (lf 1106053) (lf 8265006119719660945432) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 1112511165563125808) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989263) (lf 84667764391962) (lf 6375989263) (lf 6375989263)) (node (lf 16980582645) (lf 1153018270220910640) (lf 16980582645) (lf 16980582645))) (node (node (lf 663601) (lf 9297996775047603634216) (lf 663601) (lf 663601)) (node (lf 106114751783085) (lf 666610816350584846) (lf 106114751783085) (lf 106114751783085)) (node (lf 68725718556701) (lf 999887084515049504) (lf 68725718556701) (lf 68725718556701)) (node (lf 70927023808609) (lf 8781650087062056714310) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 87421711769747) (lf 9372062987713613070400) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622825) (lf 846754799835119630) (lf 16711622825) (lf 16711622825)) (node (lf 61029942616163) (lf 1153011673150603300) (lf 61029942616163) (lf 61029942616163)) (lf 3162411)) (node (node (lf 53330676293663) (lf 1071955127940530202) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567457) (lf 792714901499232276) (lf 70922862567457) (lf 70922862567457)) (node (lf 13429788191944845590572) (lf 7248314410) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3309923))) (node (node (node (lf 11074183301) (lf 9150341751067296202780) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 103366106382396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132995510293) (lf 8191201130125690634266) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114409) (lf 103360267681852) (lf 16712114409) (lf 16712114409))) (node (node (lf 83417800140907063963435012) (lf 8264952087519248678956) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417811) (lf 693632415188598798) (lf 417811) (lf 417811)) (node (lf 139653010940118) (lf 7305757417884556427296) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304358969537) (lf 130849266565200) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 51131384602653) (lf 9298185957018279116896) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026805) (lf 1152999578522910734) (lf 35738222026805) (lf 35738222026805)) (node (lf 1908841) (lf 891802890871013412) (lf 1908841) (lf 1908841)) (lf 3440955)) (node (node (lf 1008911880453079196) (lf 87966299349024) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197630113) (lf 846758099175309332) (lf 141300197630113) (lf 141300197630113)) (node (lf 139654084812974) (lf 7248511018) (lf 139654084812974) (lf 139654084812974)) (lf 3482023))) (node (node (node (lf 2751668231) (lf 7896044218846057807900) (lf 2751668231) (lf 2751668231)) (node (lf 12685025453) (lf 135802974240838) (lf 12685025453) (lf 12685025453)) (node (lf 9076798001593970114710) (lf 84669643751450) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 108857020432452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7822230220957683957892) (lf 9298185928430976794668) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 738668407033200654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12987084341976450596896) (lf 891800692518862880) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178761)) (node (node (lf 52229017165839) (lf 98415820488718) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570810909) (lf 1071934784022609934) (lf 68723570810909) (lf 68723570810909)) (node (lf 132506789404901) (lf 999889283538714660) (lf 132506789404901) (lf 132506789404901)) (lf 3211591)) (node (node (lf 88253503491431971867082756) (lf 98417297096740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 126458200129735) (lf 1153002877057892372) (lf 126458200129735) (lf 126458200129735)) (node (lf 70926084186161) (lf 891809487940780080) (lf 70926084186161) (lf 70926084186161)) (lf 783712101566103580))) (node (node (node (lf 5301985295) (lf 9298167905236374257692) (lf 5301985295) (lf 5301985295)) (node (lf 131404458745999) (lf 140749501890640) (lf 131404458745999) (lf 131404458745999)) (node (lf 1117015867253129368) (lf 6493992592248802672672) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304358887615) (lf 122053039210564) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10330428900450345598996) (lf 9298023806540972556346) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023591) (lf 78071499931662) (lf 2023591) (lf 2023591)) (node (lf 59930430971973) (lf 1071944679627128864) (lf 59930430971973) (lf 59930430971973)) (lf 3408153)) (node (node (lf 122608365592731) (lf 846775146168942612) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 7305631310497920057364) (lf 4228341807) (lf 4228341807)) (node (lf 7449976939) (lf 96764271394858) (lf 7449976939) (lf 7449976939)) (lf 3178845)) (node (node (lf 11745435815) (lf 16576643114) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 8191075029336124031002) (lf 647235) (lf 647235)) (node (lf 2056437) (lf 1044931877553176624) (lf 2056437) (lf 2056437)) (lf 6862891440528599253016)))) (node (node (node (node (lf 1335431) (lf 8855446045267516456984) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 1071955129416925232) (lf 128104984289445) (lf 128104984289445)) (node (lf 7584096337) (lf 84669643440154) (lf 7584096337) (lf 7584096337)) (node (lf 16980549813) (lf 103360267583548) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111379) (lf 8486403086197690269736) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 8781316789903305113614) (lf 132503030833321) (lf 132503030833321)) (node (lf 12839492372788973043740) (lf 1153009474127347744) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023611969) (lf 122052099670096) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 102265185861787) (lf 9371954905720602493000) (lf 102265185861787) (lf 102265185861787)) (node (lf 34638710399019) (lf 8191201123528620867598) (lf 34638710399019) (lf 34638710399019)) (node (lf 131407277777123) (lf 792723700545093668) (lf 131407277777123) (lf 131407277777123)) (lf 3309867)) (node (node (lf 4362346521) (lf 135800423792672) (lf 4362346521) (lf 4362346521)) (node (lf 106115691323553) (lf 999880487445282836) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856897071) (lf 108857825738794) (lf 62129856897071) (lf 62129856897071)) (lf 3309929))) (node (node (node (lf 319495) (lf 7084324429206577840156) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 135802974158916) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 891797393312874522) (lf 14295916693) (lf 14295916693)) (node (lf 16712016057) (lf 1071960072789819452) (lf 16712016057) (lf 16712016057))) (node (node (lf 83418980840616371656237060) (lf 9371783753541599313964) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466515) (lf 720654008523685902) (lf 1466515) (lf 1466515)) (node (lf 139652943757470) (lf 8560136014899087638560) (lf 139652943757470) (lf 139652943757470)) (node (lf 9482770506747171700928) (lf 122053039210588) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 103914654638235) (lf 9372026976508780085344) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504365) (lf 1044913185855504398) (lf 33539064504365) (lf 33539064504365)) (node (lf 66528037642343) (lf 1044925280483311652) (lf 66528037642343) (lf 66528037642343)) (lf 3326269)) (node (node (lf 2885984291) (lf 135800424202272) (lf 2885984291) (lf 2885984291)) (node (lf 581699) (lf 9445579723841686962196) (lf 581699) (lf 581699)) (node (lf 62129856946281) (lf 122053039210538) (lf 62129856946281) (lf 62129856946281)) (lf 3539315))) (node (node (node (lf 598057) (lf 9297996768450533867548) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 7986708560) (lf 26941189349391) (lf 26941189349391)) (node (lf 15101255881) (lf 1044919782925369370) (lf 15101255881) (lf 15101255881)) (node (lf 140754468946164) (lf 108858899480644) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 5838659603) (lf 9372080991117006307372) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123072213014) (lf 7305649321597894688782) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 17248821409) (lf 891800694397911072) (lf 17248821409) (lf 17248821409)) (lf 3211535)) (node (node (lf 88521357615247) (lf 98415820800014) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187765) (lf 693635709294297108) (lf 106115557187765) (lf 106115557187765)) (node (lf 132506789404841) (lf 1153011673151012900) (lf 132506789404841) (lf 132506789404841)) (lf 3195211)) (node (node (lf 88255274414894044026257412) (lf 135800692539428) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 8781650059574266019860) (lf 1646665) (lf 1646665)) (node (lf 70926083956785) (lf 1044931877553078320) (lf 70926083956785) (lf 70926083956785)) (lf 1134992876326379548))) (node (node (node (lf 95668115988614) (lf 9298185919634883772444) (lf 95668115988614) (lf 95668115988614)) (node (lf 1071961176731410574) (lf 16576774236) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8255152219) (lf 738678305187987488) (lf 8255152219) (lf 8255152219)) (node (lf 140204578693311) (lf 140746079174724) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 101715631349909) (lf 9298167921729048674362) (lf 101715631349909) (lf 101715631349909)) (node (lf 3825639465) (lf 1071934784022069262) (lf 3825639465) (lf 3825639465)) (node (lf 64328745918501) (lf 9445732852826087604256) (lf 64328745918501) (lf 64328745918501)) (lf 3244315)) (node (node (lf 8191210140627843104918) (lf 98416223551508) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 8560009907512451268628) (lf 12953575599) (lf 12953575599)) (node (lf 7181459499) (lf 103359462211626) (lf 7181459499) (lf 7181459499)) (lf 3293533)) (node (node (lf 11745419399) (lf 130853897093162) (lf 11745419399) (lf 11745419399)) (node (lf 745539) (lf 9445453626350655242266) (lf 745539) (lf 745539)) (node (lf 2056439) (lf 999895880608481328) (lf 2056439) (lf 2056439)) (lf 8412417942723020161048))))) (node (node (node (node (node (lf 155655) (lf 7084324427007554584600) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 96762392371248) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 8191093043734633545754) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 8560289146082511536176) (lf 1859795) (lf 1859795))) (node (node (lf 270351) (lf 9372080982320913285148) (lf 270351) (lf 270351)) (node (lf 62126769446959) (lf 5903624714399380570126) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332555817045) (lf 8781388857392947822624) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445881518900173848766) (lf 1071965570347958342) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1269787) (lf 8855446067257749012544) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 792711605111881742) (lf 12416622761) (lf 12416622761)) (node (lf 134705812644005) (lf 792723697592254500) (lf 134705812644005) (lf 134705812644005)) (lf 3178785)) (node (node (lf 18144022470681) (lf 806234503587856410) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 738671707312914452) (lf 17114325179) (lf 17114325179)) (node (lf 68726792478765) (lf 1071960072789655594) (lf 68726792478765) (lf 68726792478765)) (lf 3293535))) (node (node (node (lf 303109) (lf 9372080980121890029592) (lf 303109) (lf 303109)) (node (lf 1044936280432255142) (lf 103366106153020) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14430134419) (lf 8191147086930162090010) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 1153024867290349628) (lf 974951) (lf 974951))) (node (node (lf 14161191059) (lf 9371954888128416448552) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328744) (lf 6493947546356924235790) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332689936415) (lf 792721501521838112) (lf 53332689936415) (lf 53332689936415)) (node (lf 70926889525313) (lf 1044957166320730192) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 33537319477275) (lf 9371972920119112007752) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665754) (lf 891790796243107854) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 131407143526567) (lf 846766895268331556) (lf 131407143526567) (lf 131407143526567)) (lf 3375413)) (node (node (lf 123705863954589) (lf 846764698862321696) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197728441) (lf 792714903646765076) (lf 141300197728441) (lf 141300197728441)) (node (lf 110620845065368920025317422) (lf 122052099571754) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3309933))) (node (node (node (lf 13355835527) (lf 8855211860285916020764) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 12013240388) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232641372183) (lf 84669643653146) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114816699) (lf 1153024867290546236) (lf 17114816699) (lf 17114816699))) (node (node (lf 99516339658901) (lf 8412616112101741101100) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916265447589) (lf 720654011073822734) (lf 103916265447589) (lf 103916265447589)) (node (lf 70925010329681) (lf 87966299488288) (lf 70925010329681) (lf 70925010329681)) (node (lf 3162371) (lf 1071978764487721054) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638229) (lf 9150621013826612281444) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977645) (lf 78072574083086) (lf 35738221977645) (lf 35738221977645)) (node (lf 62129454227497) (lf 891802892347424804) (lf 62129454227497) (lf 62129454227497)) (lf 3178821)) (node (node (lf 1017911383462019235) (lf 1071944679626792992) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953940559313576148996) (lf 891794095449096212) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856913489) (lf 846773491532791856) (lf 62129856913489) (lf 62129856913489)) (lf 3416479))) (node (node (node (lf 1286277) (lf 8855337961075482624028) (lf 1286277) (lf 1286277)) (node (lf 91277957943850287122137102) (lf 135805256138832) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711950549) (lf 999883786920116250) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 7248412740) (lf 2089087) (lf 2089087))) (node (node (lf 14429708439) (lf 8855274923874838855732) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 738668411462385678) (lf 1564851) (lf 1564851)) (node (lf 15369789603) (lf 1044923081460154400) (lf 15369789603) (lf 15369789603)) (lf 3178773)) (node (node (lf 105014166282383) (lf 78073312411662) (lf 105014166282383) (lf 105014166282383)) (node (lf 7084401006900703232156) (lf 8191048004439824875540) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 132506789159081) (lf 1044925280752042020) (lf 132506789159081) (lf 132506789159081)) (lf 3178833)) (node (node (lf 8412526040113757855906) (lf 98418102239274) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047028807) (lf 720660605593452570) (lf 7047028807) (lf 7047028807)) (node (lf 140753663541480) (lf 891809489417191472) (lf 140753663541480) (lf 140753663541480)) (lf 1008916274136809539)))) (node (node (node (node (lf 548883) (lf 7379481339386699038744) (lf 548883) (lf 548883)) (node (lf 7046766629) (lf 98418102599728) (lf 7046766629) (lf 7046766629)) (node (lf 7449731143) (lf 792718200034115610) (lf 7449731143) (lf 7449731143)) (node (lf 8389566517) (lf 1044931877821808688) (lf 8389566517) (lf 8389566517))) (node (node (lf 5436219407) (lf 9298167906335885885470) (lf 5436219407) (lf 5436219407)) (node (lf 7583834161) (lf 6936642382528994508814) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057749) (lf 891800691847544864) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023841377) (lf 108858899660870) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 85232590957989897477251082) (lf 9150666030031676768320) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 792711606990929934) (lf 12953526425) (lf 12953526425)) (node (lf 134155788370084) (lf 90166127837220) (lf 134155788370084) (lf 134155788370084)) (lf 3309861)) (node (node (lf 53328528793625) (lf 98416626204698) (lf 53328528793625) (lf 53328528793625)) (node (lf 9371810785588751483038) (lf 8191093040436098662420) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13429788193594314408036) (lf 6174572586) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490145))) (node (node (node (lf 4630814725) (lf 7379454319987958022172) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 135802303250492) (lf 58827026571307) (lf 58827026571307)) (node (lf 51132995624981) (lf 846761396904886298) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023655) (lf 891816087560699964) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 6862999537914772619308) (lf 1220629) (lf 1220629)) (node (lf 434227) (lf 693632414114856974) (lf 434227) (lf 434227)) (node (lf 105785658228184424664121374) (lf 8781442900588476366880) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926084087873) (lf 127550597431376) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 51131384569883) (lf 8412724220483030745172) (lf 51131384569883) (lf 51131384569883)) (node (lf 1126004373065261234) (lf 1044913185855406094) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076843046387410583718) (lf 846766897147379748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359031)) (node (node (lf 864779649745649816) (lf 87968916733984) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115288670369) (lf 8781442893991406600212) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203907735727) (lf 140746078945322) (lf 140203907735727) (lf 140203907735727)) (lf 3285391))) (node (node (node (lf 204807) (lf 9297969746852769595420) (lf 204807) (lf 204807)) (node (lf 59927477723173) (lf 140749501890628) (lf 59927477723173) (lf 59927477723173)) (node (lf 14967038151) (lf 84668570009626) (lf 14967038151) (lf 14967038151)) (node (lf 70926889492573) (lf 1044938474891575356) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 7822122132367603810436) (lf 9298113870836938735660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702859460757) (lf 720654012952870926) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332555735073) (lf 87968178536480) (lf 53332555735073) (lf 53332555735073)) (lf 3318163)) (node (node (lf 1302559) (lf 9372063014101892137072) (lf 1302559) (lf 1302559)) (node (lf 68723839311917) (lf 999877189850349582) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642281) (lf 90167201890340) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)) (node (node (lf 29140078370853) (lf 806241101328810020) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 1044916484390387732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129722695761) (lf 8191201142220318539824) (lf 62129722695761) (lf 62129722695761)) (lf 3309953))) (node (node (node (lf 1171471) (lf 8412724189696705167388) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 130853897093200) (lf 131404458762415) (lf 131404458762415)) (node (lf 1117015867253227720) (lf 1071941381092376602) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 141304358985951) (lf 127550328897604) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2214797335) (lf 9298167918430513791028) (lf 2214797335) (lf 2214797335)) (node (lf 1564823) (lf 78069889318926) (lf 1564823) (lf 1564823)) (node (lf 59930162520133) (lf 999887084515459104) (lf 59930162520133) (lf 59930162520133)) (lf 3293461)) (node (node (lf 122606218076311) (lf 806234503185203220) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298010295745849426076) (lf 6493974571253223391252) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9150634525732254580904) (lf 96762392346666) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293521)) (node (node (lf 8412526040113757855876) (lf 12013142058) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094345) (lf 7305631313796454940698) (lf 7047094345) (lf 7047094345)) (node (lf 958547) (lf 9445624775231123537968) (lf 958547) (lf 958547)) (lf 1144037459110920259)))) (node (node (node (node (lf 1204357) (lf 8412580072309605793816) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 1044933531652653104) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731087) (lf 84668569698330) (lf 7449731087) (lf 7449731087)) (node (lf 16712114357) (lf 9445804919216218685488) (lf 16712114357) (lf 16712114357))) (node (node (lf 5436219425) (lf 8265006128515753967656) (lf 5436219425) (lf 5436219425)) (node (lf 132503030849709) (lf 8191020979543525720078) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839492374438441861204) (lf 1044923081459843104) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70927023808577) (lf 1044943972449714246) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 102815008792731) (lf 8412724213885960978504) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622809) (lf 7305757407988951777294) (lf 16711622809) (lf 16711622809)) (node (lf 61029942616135) (lf 792723698934480932) (lf 61029942616135) (lf 61029942616135)) (lf 3195179)) (node (node (lf 2214830105) (lf 806234503990509600) (lf 2214830105) (lf 2214830105)) (node (lf 70922862534689) (lf 846758097832984596) (lf 70922862534689) (lf 70922862534689)) (node (lf 13429788193594314358828) (lf 130849266237482) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391845))) (node (node (node (lf 1105927) (lf 6420241642551826022428) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 135802303381564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 64327672045589) (lf 846761399589240858) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018089) (lf 999902477678149692) (lf 17249018089) (lf 17249018089))) (node (node (lf 83418980732527781374738436) (lf 9297969755648862617644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 8781343811501069385742) (lf 1482931) (lf 1482931)) (node (lf 123160269340830) (lf 846764696245076000) (lf 123160269340830) (lf 123160269340830)) (node (lf 141304224686305) (lf 140746079174736) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 51131384569877) (lf 9298194964217533874272) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026797) (lf 891790796914212878) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454243941) (lf 90165322743844) (lf 62129454243941) (lf 62129454243941)) (lf 3178813)) (node (node (lf 1008911880453079192) (lf 98417028759584) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545776) (lf 846758099980615700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144046262788341934) (lf 130849266434090) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3359091))) (node (node (node (lf 4899282951) (lf 8264979100320919928860) (lf 4899282951) (lf 4899282951)) (node (lf 12684992677) (lf 108863664521286) (lf 12684992677) (lf 12684992677)) (node (lf 15101255893) (lf 1071941381092147226) (lf 15101255893) (lf 15101255893)) (node (lf 68726792364093) (lf 108857825738820) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7822230220957885309060) (lf 9298239971626505338924) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759956) (lf 6493992582353198022670) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17248821471) (lf 891800693324169248) (lf 17248821471) (lf 17248821471)) (lf 3227913)) (node (node (lf 52228882915343) (lf 806241099852414990) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570745373) (lf 1152999578523238414) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608659657) (lf 1044925280483508260) (lf 128108608659657) (lf 128108608659657)) (lf 3227975)) (node (node (lf 88255274414894044227608610) (lf 135800692441124) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117661167575174) (lf 999880487445692436) (lf 117661167575174) (lf 117661167575174)) (node (lf 62129722499121) (lf 96762392510512) (lf 62129722499121) (lf 62129722499121)) (lf 810733699330375708))) (node (node (node (lf 43433863536647) (lf 9371954881531346681884) (lf 43433863536647) (lf 43433863536647)) (node (lf 855780697969049742) (lf 140754065293392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1117015867118911640) (lf 6936714450018637217824) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 141304358756543) (lf 1071978764487606340) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88520954929301) (lf 8265042167208377647162) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361316282518) (lf 999877188910399502) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 59930430971941) (lf 1153009474127757344) (lf 59930430971941) (lf 59930430971941)) (lf 3522841)) (node (node (lf 122606218043535) (lf 98416223354900) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 720657309608706068) (lf 4228341791) (lf 4228341791)) (node (lf 7315742763) (lf 1071953475719790634) (lf 7315742763) (lf 7315742763)) (lf 3195229)) (node (node (lf 15503532199) (lf 135804584968234) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 8560009910810986151962) (lf 745551) (lf 745551)) (node (lf 2007267) (lf 96764271657008) (lf 2007267) (lf 2007267)) (lf 7084252369413516525592)))) (node (node (node (node (lf 1335443) (lf 9298167903037351002136) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 1153019922709741616) (lf 128105521160357) (lf 128105521160357)) (node (lf 12396716473473078771784) (lf 1071941381091835930) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16443547861) (lf 999902477678051388) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570207763) (lf 9298059825442386935848) (lf 5570207763) (lf 5570207763)) (node (lf 132504104607917) (lf 9445399576558056931342) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839492374438441811996) (lf 6936768493214165762080) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889590897) (lf 127550328897616) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 102265051635858) (lf 8486529204579442917448) (lf 102265051635858) (lf 102265051635858)) (node (lf 33539064422427) (lf 8560136005003482988558) (lf 33539064422427) (lf 33539064422427)) (node (lf 128108608643271) (lf 8191147092427720228900) (lf 128108608643271) (lf 128108608643271)) (lf 3326251)) (node (node (lf 6510092321) (lf 806241101060374560) (lf 6510092321) (lf 6510092321)) (node (lf 141300197744817) (lf 1044916484390076436) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826572574799) (lf 999907975236206634) (lf 69826572574799) (lf 69826572574799)) (lf 3178861))) (node (node (node (lf 581639) (lf 7379472334386467536924) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 5369266227) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443416725) (lf 84667764604954) (lf 16443416725) (lf 16443416725)) (node (lf 9445854497302812360888) (lf 1153024867290447932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321931657363) (lf 9150449846254446313516) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 6493974567954688507918) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 846764698124124192) (lf 1843297) (lf 1843297)) (node (lf 9482770506747171569856) (lf 1071978764487606364) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10537361557) (lf 9298276029010826690656) (lf 10537361557) (lf 10537361557)) (node (lf 33539064504349) (lf 78072573984782) (lf 33539064504349) (lf 33539064504349)) (node (lf 62129454243913) (lf 90167201792036) (lf 62129454243913) (lf 62129454243913)) (lf 3350935)) (node (node (lf 2886000675) (lf 87968178397216) (lf 2886000675) (lf 2886000675)) (node (lf 811075) (lf 81369229721620) (lf 811075) (lf 811075)) (node (lf 70926084202605) (lf 1071978764487606314) (lf 70926084202605) (lf 70926084202605)) (lf 3252619))) (node (node (node (lf 9740205152083657146372) (lf 8265006121918684200988) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 61026184060971) (lf 16576643152) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101255833) (lf 84669643849754) (lf 15101255833) (lf 15101255833)) (node (lf 1153060609606975676) (lf 1071965570347876420) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10671562903) (lf 8412616113201252728878) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 738668409583337486) (lf 1515699) (lf 1515699)) (node (lf 140752589668512) (lf 8781541979780278698016) (lf 140752589668512) (lf 140752589668512)) (lf 3260687)) (node (node (lf 105014166282395) (lf 135799216144398) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399665325) (lf 6493947549655459119124) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904835915945) (lf 8560289139485441769508) (lf 136904835915945) (lf 136904835915945)) (lf 3244363)) (node (node (lf 88255274414894044227608580) (lf 98417297293348) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 44535120453701) (lf 1044916484659019796) (lf 44535120453701) (lf 44535120453701)) (node (lf 141303419363561) (lf 96764271558704) (lf 141303419363561) (lf 141303419363561)) (lf 1080956277062393896))) (node (node (node (lf 10604372102) (lf 9150666010240467468316) (lf 10604372102) (lf 10604372102)) (node (lf 1071961176664227982) (lf 1112516666208354398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869851) (lf 738678305993293856) (lf 6241869851) (lf 6241869851)) (node (lf 140203773386943) (lf 108857825820742) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805780629) (lf 8265042170506912530496) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 1152999578522697742) (lf 3825639449) (lf 3825639449)) (node (lf 59930162274341) (lf 1044923081728786464) (lf 59930162274341) (lf 59930162274341)) (lf 3277083)) (node (node (lf 8191210140627843104910) (lf 98416223682580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 720657311487754260) (lf 12953575583) (lf 12953575583)) (node (lf 8255266859) (lf 103360267517994) (lf 8255266859) (lf 8255266859)) (lf 3342685)) (node (node (lf 15503581351) (lf 140749501890602) (lf 15503581351) (lf 15503581351)) (node (lf 876611) (lf 6493992588950267789338) (lf 876611) (lf 876611)) (node (lf 2023603) (lf 1044931877553274928) (lf 2023603) (lf 2023603)) (lf 9297861658262689251352))))))
set_option maxRecDepth 524288 in
private def p31858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a746288da70cae3d5a145cf7b0106025c202840f1e723e0c03f801b1eb2096c1fc828b11260a442c98c551ea636aa148c097080a3dec041825b00fe005400d8f59081e3ce47c1828b112609d400e828107ee1e843d287c50f5e1c9439c877b05220d6c1ac820500b2017415f8f9109363dac3308f930ac20edc1878311104a208c34a85af104d15864608903122209642f6856103d5224e041827500fe010c022889314d229ac75082f70ca63d541d98eb69e573dfc62a48938ca2195c7b58ea485173dec03f801b1eb2020c13a8741012e10147c1825b008601141fc839107263d5414588930b261e7c3e187151ed636bc7958c5891270e4419d834b0cae297c52d8ea505ee136c39181b70612224a7aac08304ea01fc021804514d229ac75b82f709b63d5279cc07f00363d64041825b07f23ad47518c57049a195c2c9879f0f861c5479c4fa3836a06c418783b69f1300547c44f83849a3e0a7d0c4230c193e6e0cf849a9ef7025c7bd8f9a9f3f19cc71f4f2f9e5e164a7cec4d71ed93e6e2028f87812232da3dcc7b90be13dee04b840d080a3e1c7bd4f99863e369a7c0c3fb07ee3e027c3c0971f0e10147cbc09119d13e1e0488f869f2b00c409f80a501a93e4e62c831f1b5d3e46627831f1b493e2e00e81e89f1300740f24f87849a025c208840507f60fe41fb8ce3158e195c2c9879f0f4a1f0c3d786f90e721dec7c4814f02e62fc40978f87021d3e2604b840508222b1c6718f8b1f120d6418d8c91063e2fc47c7c1211f1b006c03f4f8b824604bc09b8bf11e4e2dda7c4c097080a103c675839319da19cc67183f7093612fc25c4f87863e32427c2c31f15e53e0e1208daa9f030d640878ed10e6d3dfe18f8daa9efb10347bdc09119c93dbe0488cea9e733cac6d64e338eee1da204bcf6f1c5210242038e2d1c5e3ce4715864f1c66102c58b8e311ed6025a7bcc7a10f8a1da204bc09719691ba63e286e89eef03ac0db4f758f7e1baa7b9c6f91ee31f0c3a34f6f9e7202547b44f6d8bbe18dc35d47098e7e1c227b5c1691eb93da674286571cfd3d9e795831f0e361bfc0874f6587420bdc31c86c49ec73a5474384131d013a5620484071d293d860b0811a9ebf027405a4f39812a3ce40448b369ebb136c32d4f5b8cfe12e27a8c5f70c02198a7a7c6730b693cf6322832e9e73025471480951e723cfc66a81351cfd3ce604a8f391e9e3d447ad814f02ba3cf27adc07f0036312c7acc13b02353d4604a8f39020e3d440a78f3c9ea302547a84f579e563d042c94f518106096c79c83f91ea23a127aac103036d3d4e18f8f2b06b21c543e187369ea3164c3cf87c30e2a3cac6cd4f4f812a3d227a6c4c309353d2e15f81de9e93024466a4f47861a0eda795c3fb07f23caa7a2c2cb01a53d0e1d081b69e833bac3cf4f3f9e7e0574625812f1cfd3cfe091807f1cfe006c097811b18953cf61fd83f907ee3a1462585930f3e1f0c37c810f063e366a79dc09d004a044419a80b49e7309347424f378856034a79ac7a506b23cce3d787388cdb177c33685b48eef1f143bb4f31802a01fa797c7a51e5b3b9424d4f2b863e08da794c13509353c9e052811a9e4b18c431684bc9e4718c431684b49e4313d427c8d6a9e3f0ba4304852c9e3b14842f085b28f3b00a427c820f0f3a0f1a78dc27101011bfe3d786fe9e33178c2da465b8ce612e232cc6590cb6183278bc6370bbe1b1278ac5931e270d7c3be43a187420ecc17b4f01857a0aec01043a7874e0bda3d3c169096d1a160b1816705ed0d7e3c487a6865b18b41c38f0085ab18b434241e185720d7c16b82d5065a00d40f08f11814a0082786c2b91e19119e35e84670d811d963b284029e1f1d243b44f0d870a0cb236bc7bf0dad3c2e3e287a0864f0ac4193463f8c560c5431f4f098902055c08647498f8a1d22395c7c10e5509de1c482769e0f0ee417781048b9717742ea85cb1d693c1607f80cc9e070e2c2d942c5855e0b123dbc62d0c861a021b1c2b706c60c1430e82d685b70adc16d417f856e0c1416b417b82f60bbc0bf46d38da61edc2f847298f8e1ca2780c6470d093bfe29182f68f9318b41c586850d0e181413582f68ee70adc16a42d9856e0b6213ec7c90ee509ee13d82ed04f93bf637680b68407070c10146ed8e9a19963d786ec85a70adc16946618cca17d4330474185720cb2397c61b0cc50e6e1b9839b05ba1cbc3a045118c5e07ec274852c8a1b14342fb85109df73bec5638095157d3bee0488093160d3be6486893d0d56250277bc2e105da089277ac61f0a113bce1d8839f05ed3bc622783d68f3b1d3c2a986cf8d9e1e723dac7a30e971efc3a5472184ce0b7439087c10e651c8e1868313036d08a63da872283ef07dc298422384460b8c1144eef83fe13942964eed8ba23b9a11ac06504693bae3e187149dd30eec27a8029078d3b9e27a85909dcb1ebc3bd4ee3877613fc1e34ee1877613fc01783c68e3b1b3c38e4edf805e0eec1e381dd1dbb1d3c387c7890e1d3b6e21a849c8e2f1f1438b478f8f1e1c5a76cc57b04be08d276bc7c70f711d4e3e187529dab170c2c84ed38aee1642397c7c90e5d1b6e3e186da9da31f0c37c478f8f8a1b72386c7bf0e1903163c8878e817f02fc0628020925b07fc299453b8a6e14ec49642198442086417b4ecf80920f6a766c4e10a35) (ReplayFast.packedGroup 6 0x11fc7a3810c9ea73b4423f81111e8f003c3644f3f88fe3cf604e81109e77145c1e84f098b4e1ec43ac4ed98c9e137471f4ecd8a26199c2d247bd8f7a0f1274ac21905551f3e0dc80f781ee03f417b44eb8a0a147427547c784e2020a3e2c11d18611f0e02380848f83029406747bf87920f1427a87bd87ba1e7471c47bb8aee1ee612e82368f3b14841ec4799808e01fa3cbc21d05591e56041807f04e2011c71e840f1c511c962fe87248f230fb43ce478980c63c22119c065046508e603282388cd7189c766451b8c4e146a1e2c3bb078908ee032823a846f019411b453b80ca3b621e4c3bb07910f0e1dd83c2878f0eec1e344498c52112229cc6250cd50f4e1de83d28227018c089410b80c6042a088c0630221043e031810e87a30ef41e842c38a7214ea086c06302190abe15782c280f3018403c43cf877a0f3a3a2c2b91e7917762ee84051d29028e3a280a28e0b1d1438246f78e8a1bda16ec7c105b91cfe3e087988da31cfc368473d8e7e1cf238fc73f0e3d1c4639f87108e071cfc38146f18e7e1bc2371c73f0dc51cce3e2873280271f1400947718f221dc23c0c7c70f711d8e3e3879689c71e2427147618f121f3a39dc7890e751b2e3df86ca8eaf1efc3ab46c98f861b22363c7c30d8d1d7e3e187808be31ef42f8475d8f7617c2271c79509c5100e3b084028eb71d7c20147338eba100a372c76308051b263ad840285bb1ccc16e40a38dca028a009c6c900251b4636880128d9b1b3400946cb8d96004a363c6c700253c7e1dd83ed09ea00a436c4eef8c5e3bba0fbc62f03ed3ba61f68ee88d0318b4340433185720cc2344c62d0d111a0e31686828d0f18b434340ad857a02b216bc2b705ad14be317852e925b18bc49645338c5e14ca295c62f0a5514b6317852c8a6318bc29841c78576071a22ac63108a917fe2ff8f1e8f5f16a425787ad8f5a1e163d787849e570bdc07e8ed78596033274cc4ed03d138be13482f68f631e243d84a2f8cd216a20e5c1cb0169224e13885b28e6315d42d446d9878e19be3da85908cb71cfc36c45cb87ee0a1e32b849a83df025c0f782871c5238ec206840f0baa38dc71e8e3f1ed607bc1438f86851b0b742f88ed70e610a1e04b84050bae38ba0f7c097051a172c7c1865b0cde224c20681ef029e05746258f3f1b360c7c74982871f0107be04b828d0b96196c3378893081a3e0c041807f04b6006c6cd8f3f1eb207bc62548939f0628bc0a7815d18a23a740978893050e369c749c3fb07ee3d9a517cf83010601fc12d801b1b4e3d6474e8c51025e07be1478f5283cf087c17b401983de00640f3466f851a025c2e5866e84e701141398080912731447cc8f808e7305b417b466f9ed2103474e86571d51196e14680970b963df404b828d0b963d222eecf63081a103c75545cb880a101c2eb8e92851b025c140865b02d2020c03f801b0cde1774202840f0b9609d43308893051e0a347ac87410e7223d47a388948e733e4c2ea8f2a8cdf196c0b4807f008601140418f571eba136c04b85bb145e103c5378eb514e6174475884b909b60e840db86770cde0bdc7b28723062e198c2fb8619125a15b232dc0970cb6177420280911d31196e7ab865b0246209c79c465b812e3d5c7c1865b029e05cc0488f3b0e713dbe78985948e730fec1fb8c910e722fc41438f668cb73dbc26b865a9edf3d5c04b8f6f145d3dc638e87009edf103c7b74f578836025a7aac63708ed1ce6648873917e11bee3e286fa9e7733a432b8ce29e733ce4097813517e13ce66718127189d172e2e58eb89d3333a42ea8cec8bbb3a6474285dd1d353a662ea85d71d1128be5178e8508123a62517c5c30bae3a1a413c173104d28b65168a2f05ed3cbe70e864f1c4d2446488812f026e2a12488ca9502562aba481c02d07ee0fd421a849d078a1dee3bd87af0e99209e7c6811a904b195c2c947159ee21c523d0c3f907ee195c7974739863e3e02392c6010a5e16e237cc4d109351bae18f8c988ac3194432b8b4a865f0ae419742918ca2195c67b428b8df202dc3e186e6812f025c2078411081a10141408f7b05162c6471b8e3d02d20a44091872501050a4604b840505163dec2088b19081a38dc0b4840f1c7a38ec14083f907ee020c71a82751afa090c7b58e3f0c9e164c3d287af0ef6126c24e84bf1f4605145da84351c350a2e7bd809708221034202828b16762cfc1488161155a15840978b388ac31014208840d16760584556814f049a0fec1fc83f71672195c2c9879f0f861be47c2810e8523025c208840505160a440918b39025e04dc5568f2715250a4604b8411080a0a2c59f824d1ef60fe41fb8b390cae164c3cf87a30f4a1f0c3df87af0df21bac39c877b09361014208840d1676103c5a08561155a12fc3d082909047051407f81b08f43104420283fb07ee0e440da81b7028a03ac79d8a928ac304ec08e8f5d06362d0c1c9835885233e141ac428b9ef6025c206840505160a440b4815d18a204bc74e4291812e10147bd840f051601fc00a801b1eb21584206808304b6048c036823d05220a04392c2751ed613647d145619d4604bc62b428b9ef6025c206840507f60fe41fb828b029e05a40ae8ea918a23e0c74e86570b261e7c3e186f91f32043a145cf7b012e1034202807f0106006c12d8f591f060a2c148c3f91d52)) (q (ReplayFast.packedGroup 6 0x3f0276cc4d909711e160a28bb5024638d40e683f71c761e140a78faf034e06947b18e3d0dfa3b443a587751db2386a212c42501593b6601684351ef6127427a864b0c9e38e478b8e3e8f0b07343c28b190f2b1e543cc81ef1b951e160a28bb5024638d40e683f71c76105c20a8e3d1c6e386c01684350f0a3d8c37e8ed10e961dd47bd8ed9093a13d4325864f1c7238fc3c7c6731ed91e1603981cc8a7719cc25a448d86be1b320e6cd7d1c761e3c58c8fd91c360eec0e681691c6e0574618848100c615dc7d387650eb61c443a5853b1a4e00bc27f81bd091914ee7ec878f163207340a7815d186205a471b84811c6a018c70d83bb1c7615dc20186ff1fb62ed4018806d0dca0d7c3ad874b0e661eac3b2871f0f0a3e9c0b18167144e28ac1298dcb1ed23bb471f8e391fba04347ef804504e6020471e825b03fe170c29d85a70b2612542498005078a12b41ee83cd07b238a27efc16302ce1a141d080f7059618e410f83189fbb289c5158099001a3cac29d82731c793d5607f84dd1ea93f6e04e812d021902ce27f809d0776018c2bb81bd08061d943ad86ff0e221d2c08681dd01660f227ecc1cd0f1e2c640b48e3702ba30c4240814f1c763d8c61880630dfe35f42bb84030776386a7eac0e101ca00823c7cd7d039a053c71a878f1c7601842bb8e1b07761d6c3a587330eaa1b7401c8ee900f238e4044825b04ca372c71e85e11e3a16cc71485131f630f8c1e84fa7847a091c7d8806c9ec7048c09d814518622ed404e810c8f1f11fc23c8c3102c238da246c1d900ba0f1a210c0790f1e08d20e6ce3b144a28a424685991c6a386c1dd81cd16321f1c3cc807f0106372c714801b006e096c1f18f59005235f461880650aee090c23f87330d923d8c3aa879f0e8e08dc11a83cf07a23bb41e383c5064a07040df84210a3613ec7d341cd839a35f27e3c03100d93ede30f84408b0f10d401686fd1da21d2c3ba8f7b0b0612722c2c435005a161c2c2849d0ef63dea7d9cf731ef53d8e775871d0f3e1b947b48f62839b38ec2bb80611c3638d47e380891b963f540e6806900663edc4148fb31a4e01c438f8fd7837a08d27eace1b005201841dd8e3b1c6a123403681cd04a6349c27f8fd51ef63ba41e38bb51c720f8c71480ff1e3a0a540d74fd58e9e1d1c1af86c90b2a11e47b38e369fa710ac7ca4fd18a420f527e6c74708fe1b227e3c02900ca0eec091813b028a30c45da847f013a10d43b286c90de21d1c05b805b07893eee15f8f949f6b16ec2da4f698c9e17542c945a9889e0f52254c577037a1b443b2448d9c7638f424685bf0b8638fc6e583b50952048c7e344a99c7a38ec24685c31b9616fc71f83b51f8e38f471d848d0b86372c2df8e3f076a3da458c87991c520ef471a8575027605146188bb500c611fc04e87650d921bc43ba8e1b1db200b421a81b701d602da246cfd11ed22c6425481231c3638d47db823d1f9e1e6471483bd1c7638f42ba86c9091a1e7c3a385931f7612546e58d7d0a7600147e444a99fa238ec71e85751c6a3da458c87991c520ef47da8fcd1c363f3c7e98dcb144e28ac39987650d921d543d587030e3e1e7c2c9864f1c7e35f403f825f0a76006c01b8043008a16a4006811b07420f8c61881b5079e043426d84a91c6d3f4e7dd879f0d923f460328d7c9f773eec71d4fcf88fe11e461888271c6d3f367b48b190f3238a41de8e3b1c6a38f42ba813b028a30c45da806308fe1b243a38e1b1f9700b421a8fc987c60f127dace351ed22c6471d8e3d0aea08f470d8fb51e6201b27dac13b028a30c45da8063005a3ed27e1c3bb09fe0f8c36c4f699c7638f42ba80611c6a3da42df85c31c7e372c1da81cd1f86048c7db81b504a6386c26d8d7d1a4e0eec71b8265037a11e47decfbd04693f0e71d85c31b9616fc71f83b51f863f1e26e81b49f8b1dd424c4fc39c7638d40308575027605146188bb508fe386c1dd802d086a1b243a387751ef6162424e448d9dd61c743cf848d0dc93f062c887b51ef53da671e8f691f7f02246e54f699c7638d42ba81cd1ed23edc70d82531afa349c13281bd09fe08d47a085909f773b9c7dd8e389f7b1c7c3b24f699c7615d471a81cd00c23da470d83bb00523c7c71c8fbb0f3e1e8c364874b08fe30c408d8f27002e2ed40368f7b04a613fc6934fbb9c76164c2c8864f09fe38fc69383b51f73179412987969ed338ec2ba8e35039a018409d814518622ed423f8025013a386c1dd84350eca1b24378879f0eea02dc2c98ed901d6193c7b481b6839b08f47db8e1b00c200e401481cc9f6f048c03680170062046c5da812d1861073611e8e1b07763ecc3788fb500da005c018803302362ed46938c31086a027405d81cd0da13ed61dd8e3b027605146188bb508fe10d436487470eea3dec2c6849c9f67386c1dd876508fe30c409d811b002e01b27d8c0331a4d3ebe20984171c6e05a458c4fad87e20f627d5c6890d7913ae0e284ea9f53137423a4fa78f021e6a7d2c1391e4d3e8e13282349ec73d8c71f4f9988f21d927b3c64f1ece136c71f4f91838600827c2c47f021d3e0e327849c9eff0ed42f182aa9efb04e43e04f7b886a0f227b4c3b51c7d3d9e325864f1c7e0ed42f186c18ce61b0276cc4bf1db2126a7b1c4791eba38da246c48d0b253cae01a8f2a9eaf1ec42d34f479da2) (ReplayFast.packedGroup 6 0x3f3c6be83c700ca15dc0de874f0e8e1b2436c835f0e3a103c20685bb0b2a3cec71e8e370c9e3e7c2da4a2787e21e741eb8e3d0886104c2ba8a268a7314e471d4a2987e21e741eb8e3d0886104c2bd8a279fbe12b2512c5d11e3d14e6039901d027e386c80a8539008e289c3cc8081071205f40738ecf07ae0fc482245398a7238ea3e5c24b20a114e680e8e351c36289c71b8e29027e30c40398cb702a613145128a29007e00a41f1902b085a10cc6be840d077a11fc03185770d921d6c39987650e8e1dd43ab87830e060f1c24d83d1095e043c277858d0c9a193c1bc8781208e1f2c2d18538a0a315d48208ed4a08f018c2bb87650e061c7c8234a27a02a386c5138047089e1d741ed90451c75413e76e81d8a08b38e4774874f0e8e1c7476890451af93bb61218eeca08b4054023901d1c6a04fc618847f00621e64040814f04b6043404c800d004240cc28882711b95289e70d8029203a38d41dd9015027e30c423f806300de01cc65b8a25145238a401f83e30122372c6be8a27047a094c71d8d270aee06f427f9045078e053c3a787471e8e1c3c38e86c7081e076411a823901420834103904d86ea1c82513d01500e632dc0488dcb1afa386c71483e300520eec71d8577144e349c0de84ff048e0f1c36c874f0b761c3c38e81d91e7628ae10282a6944f4074018901500e632dc0488dcb1afa38ec2bb8e1b1c520f8c71a83bb027e30c423f8063144e28ac82687470d92103c71e87c704e609c40bc817701020bdc00e82cb043607927f1c40f1fc5413680a8029203a00c45138a2b1dd20f1c71c84ed043a00640f482cb003a412e717904982ee01fa823d02f021941161de80830f8e3cec71e871d081e1b92821c57704861644820c35f0dc940fe01784ff079140f63c087cb0a7140ee2bb86c8a0731d5c3ad503788a60f5a802c3c9085640120f1c1e30ee540d62bb8732a06715dc1218234a06315dc11a502ba0560f12817c00d046940b621a8faf20571dec3c250298c9e134424f5027829e0432812c4f50db1407680e8e34a04708e4810c715078d407e227875d0a5a0f6a80ed0151c362ed40398cb7086a40747d783dd07c60fb47148e39008e1e643ce875d07ae053c71e8e37088611e42628785082612b43af8774a03b01cc65b80911b96386c5da8435202a03c4016874f0e9a1c743328ee5016e1e1404c800d013a38dc618817301061f1c090825b1c7a0c6c6be857b04753ffe1f8879c8ebb0fc47784647813a3ffa1c3c647070e1a0a062c0c50eb9406e1c2811e9f5f00b47d750198722068280bcee5080540560398cb71633021c58c46e18f621b82809c0911b95404618d811e9f0f01cc7c34ed589fe15d476a4fc588fe3ffc2628ed11f893bb62bb8eeca01f104c3644e2f80fe38bc040500d8de21dfa805c085201305dc0bc82f69c5f0e247174785898a1e12803c0a5023d401604c800d01aa0afc0ee500385ee18f42b9500185c205f27ffc1531ffb120408641cb83961b1a7a2c1011e893cee12d82711c7a35f43b8c57b04691ce6021804505ed12162078f3a890705c439c443b8906121421d87710eb93fee1c38647065d3fe600e81ea81f3040407c82f69fef012c17b4ff5813a02da225c44b08513fce2ba859d0b213fc60fa82789fdf130c24b4fed8e3a1b32192c323064a0a327f5c0cd0c46033a7f4c3070ee53f9e221851307b53f9606680cf0c461dca7d1c25b0a2616ca7a5c57b037a3e8a1e0c42b07823d2c0684fe38af61cca7f0c4ed078d3f7e399878287eb103c1fa40d7803e07a2068c0d7002e03427eec10303713f663e3827104e6059c0b1868504320ebc15547638f361d8c2814fc19e4e30c27dfc435016d3ece27c83c69f5f10d41e24f6d8c6e13743624f678d8a1b0c7b1c6430d113a661c386470d11222e272852c911301fc02182f68f7f1bfc20147bd877600fc1f186d10ea20f123cac4810eca1c0c086478588f212621fac4f907c20fd21fdc7530e8d0fd61e385170e8e1d4c1e841cd83763a62039ce35039a0fdc71d87851c3601cc58c8795029e3ebc0b4815d1c7a38dc618840d1c52011c78d83f5176a0fec018825900d90fee5158a2700e62c640e687951f5e38f413981671c760fdc71a87851c36053c0ae8c3102d238dc2068e29008e0fd45da80f7010235f478d8dcb0486096c34283f900660b2c06b842b07f61e7c3d18eeb0e9608d400287be87f738ec0e683f71c6a386c0398b190f2a053c7d78e3d02ba30c40b48e37081a38a402383f5176a35f478d8dcb048609cc1fc8a2714563da47768e3f1fbe38e21fac02d086a3f6c03b86fd09ea1d2c3de40779f663f6a039cd7d1f7e38ec3c28fa7039a105471b807302c230c420b8e3d1c3638d41fd83f907ea3d9c03a8d27005e13fc0de87c50b2a01dc3cf87a30d8e1c343a58099013a07741e48bb5057e10ac01880d480eb00cc129806c80e735f40e684151c6e105c71e87851c3638d41fc8e3b1f4e01cc5da803100da3d7471f864f00ea1f1469382531f7d1f1627f81bd0b2a3d0411a40739c761e147d381cd082a38dc20b8e3d1c3638d41fc83f7086a01cc6e5825d1eba38fc3278f690f3e1e947758ee5046e127418d812d0f8901ce71a8785039a105471b84171c7a38ec7b38f5d0cc201cc44480751116136414a81b48f2b1e540e64f17805a))) (q (q (ReplayFast.packedGroup 6 0x17c20f80eb097e43848118e74a1cb03ac25f81b6a1c7024c73350e18982399a86fc4dd1cf943761fe800f07fe435418f90db8e02436638e8238a1af052412a806ca1ab0c7c0978110a1a702a40ad811aa1a3052403650cf859a0792866c0470f3942ae2bd90aa8f5f01fc040814f04b61eba865c1a70f3139de20484071ced43262048faf1e1e416a1b2c3650cc1431e2bb8a24a18b018c2bb8249063e100c37286ff0e3a044400686f49dc700bc771874f0e3a0d7c27f81bd048e15dc76f86f50b2a0afc18d864b06dd430e23f81290219430609a84c5050f11e41434e379da23bac0878233029e38da85fc02907d60f1283cc44320f142f601f83d0a1770f143bd8496a17301fc0db8043008a0e8285bcfa7036d42d63a7835f0b1d42ce2fb8440a16305a43cc50af874642b610d82aca09b413411c4fa98c6e3ea27fbc0491fed42ae33485a4a1530c8414650a7808e0f5a852c30f07713fe600a8ff89e0f0c3c78350a3803e07aa572c411181122e625888b1871a1a1a457c8af15b62b9427a8ae6915f22bc27c84ff16a122be59884f7165d20f62eb85d31ba50d361a683510686238a19ac8af067220e419a883c867322bc19c833f116122be41d88af069222e2848d091118222dc19a88baa123424445c83411161424619d834b115d410e03290428193032484850a1812a022c4ab509f87de0fac524509d8052009c4ea508987de4222105c20b1151426e38781d4a1333dcc0864edd9dba077a84bc6310c5611ca84ac0e30041176e2e885db1ccd1e461dd8790a12718bc31685b8a123188c16c508f9bae0224594439b811602545814283850607c41cd508d89ee226a845c041082201e2844c3ed07ce3952843ce6302ae2ca2842c40b1609420e317862d0b61420602483d8a0ff00d4066507d89ea13dc4ea507b8aea10243644f198ce63c6283cc14f096d41d60238ef0a06b1d247d74d6988f2101c3994d1180ca40d2224c4491a22320a6b3cee5093d0e1608f83850235355e380871d046d34f618982249a5b0ea41544c0980820f3a5c8c161096d11266ab84491acd17be79f80bb06821272224cd691722353469e843501162b9483a874d1dca11242f7813b02923024696847f20ef195c24e4fdb88fe3f6a83acd4d1aae35a45c88d3d07d63eba839c77b093935a66b48d4c8e7b1cf43bf4f9b8e023b4439d87751f360d6282cc4dd075a06e26b4c4490126022c6418ae5028a17bc6b34d5f8e061dfa07ec0fd075e06e2690c3c50ef61262224cd5f1a4234446418449024600c40368d5704aa3534696808b025e2b9482c8c089abf02546a64d1181263532224cb910892320c0998d5688932e440918d57026e04b46968c091ace353469e809501160fac6908ae51f5e1124413874b1ad2357c3b584090b824182433c2c901991bd62bb82388de700fc1e745ef90ce1bcc0188b91002a34f41f586f504e234446b480650aee102403f8d57029e0eec7d787470d923d1c23c85ee90cf025469046f39aae01b411e8d3d07d61bd41dd825504e20a5c6968d111ad2195c0328577081217042c988670de61e641f946f59a7a0fac0408083002a011c03683f3012a024c6908c8304aa059c0ae8d2d1a2230243a0831f10a51bce0a7879f06be3d1c83485ef981205cc6af444984aa052403680151e36022c57242ff83fe14b213ec0db05fe03d437986f504fa1ca422485ef058907e60108f0103f20bda838c015003a07b2837c27520db059c041506b84be08da834c4790dc92d2e752808b1695419e0238080a0cb18dc26e8472a0c7190c16a4f4d88f23d326bec3bd1af94186260841ea0bf154c3678758a0bb0e34344505b899a172420f505982ba3c9a244c41f0912163a82bc4ff1a65415636490538f3e164a81cc1bf03e608d280dd01b1e4d0e161c28744a04705a40db4fd98bc23f6280ec4d9096d40560218ef2a02704fc7934fc1888614ea7d3c10301f60bda7cfc4031dca125a7c3c13902c23c9a71ec62b0ad938ee0b4807e9c7305a40da4e3784b6020a71ac161036938b61da81b89c530ed41564e1b8d921d9a6e5c09d08fe12a26e4c2470b9e15dc27b8591196e1c4638887a89afb12142ba90389a4f19cc25d4b1988162c6265bc1bd03b130c678d80450fb52ed623f87328f2b02743ca4b19880a101c2048cb51c62372458b8e2d145305a43e34a2782d212e23edc7c704e21a141d7821b0545115e01787151dc501ce6be8073196e2c640328e1b0fb60fb471c83e31c52115c0918073196e38d40998bb5025230c4793814f07763cec0238e37098a11e451447db9afa01cc65b84571c6a04a4618812302662ed4052811f0636386c0148e3b0aee3e1c6e587db1a4e06f427f824720451f6e22b87c1824601d229cc42b0789078e31081e288af38ec80a8e3d008e386c1dd8539203a00c40398cb71f3e38d47d383dd07da0f5c7788e391c6e13147e08a2700c61f6c618845708be1f027e0c539203a01cc65b814f02a63f027d3cd7d00e632dc80985771c36405471e8047005214e403a80811f4e349c12d84ff037a0f1c38a82349eaf3d5c3725051810a411612d82369c7b38ec7148073196e38f48094fcf8f7e04427cfce350a72405480e847f08f230c471b8f3b82e63c9a71ece1b07c600a41dd8539202a4074018807500da349c71a823d09fe) (ReplayFast.packedGroup 6 0x413e31880e705ed38f63178e3c861b0a9c154830d044928be2098a2e9ea700bc8274301825e3d4a141c30105051ef601487bc80ef00b403b47c5848e1f127a3c0631e8d060e3db818284830904835434d882642aa19cc34d067141a620390689fc701947f1505b8812416a1fac02f07e93f160948fc48b0f10042c3458588021612604c41118111eb626d87aca18f004486e44e38486431a1dfc3bf09c5028e15a80a28f77090c3dd4f7b805a3dea82bc1611eb93cfe0968f3e8cdf19bc1e340c986120322816c2b1056612162bd823887c30f842424f0f87c60f1a781c79f0b293b5623c84ac90cf04044334e539e0616c2723c15f073a06d271fc035219d389e07880b49ba710141f290bc9b13092c76a4d339e1e107a661c1332059046609e832902be046261dc161027a046a5dec443096d2c961c482788db30f7c7704051a202330c0288c3b21f63e34592441b8e1a1c62028c0511ba6025471f405188361b643a7870f1c4e00a46c48bbd1a66394c02884ff048e017465b4bbda202330c7138075028a391a028c41b0db21d3c38787470856018c8808cc31c4e00a41dd81bd09fe091c65b8edf00a20afc3638099013a2ef4018814501a91b66713802900e60fac04a83c71ba61b64723cbbd086a391a36cd1011986389c0a2807520ae394a20dce27083642fc71f441b80c6389c01483bb0e8e01cc1f58d89221a34cc723847f1ca613fc12385770db2106c364510d80e602546e98d890e9a3b943a380631c4e0eec03a8e530246391c2bb847f0d92106424c510b88263d5a884c44f07e23f42883c0471ffd441623c849aa207011c3ae5101812638fa323c1250c8d3cee09f8f3a9feb04947fa4dc9804e3722766c44f0b523b3425d4a2b84b628aa87fc3bd08f2103436450fd87ce35f26e4c20f1b91413e82783c6a1f7022c0394c0987c6302287cc479201d40961dd9024a1ef0f9c2424fcf80c60c7c2bd8fce850f130483d8775050d3e460258f9086db114425b41838d0e0cb41c0836c81eb039c0c140db81b603d287ac61d0ee512362bb81bd091a1642879c38b0d0d0e0e1c185b49b9700ac6e550f19dd63b4411b82330802003408847978bca1e5a16bc30b05ad43be18586170ee543a6123857b04ca1f12870c3c721ab1d2c3ad4f8d82ba3e347ac47ad8cee05ac25c45ab8b561eb4255506b88fe0c7c86a8f7116613f9e22784b49cfb085c292820281b3028406c810c9cbb11fc18f90d5001a38da0d4c1a91002377a598c57b20d5227e023879907ae053c22184ac9003025473346b98d7206e214ec30905a506a60d48e67053a0f9472e429d9cce06a41ee889f008e3bc473a83d708a60a745258a4d07de39e42f085e51cf639f4334805d00b6024c03f8e2f199e059c08186871001227e0d58e668353399c0d58d9500ca43843b48e670126333c73881a91e3638ec73d8e750af62cc46b483bd1cb906a644f8e671ce2024c6678d9521c21d9c87481a9002a011c86b806d07e6388c091813b0bc2311c7a98e7a913f399c7388093199e365403290e10ed21c5c0d4823d052e094c44f90671a7e006c72e83f3037a0ef42f08e7b0af63f8c6b4823908fe39d418d8c4702d20482598cd95166243843b3875f0ede1ec473390e90b76419c3cc804704b609c40a7815d1cf6311c738857b08fe169c7f384aca1cf110c1ed4b319cce43c45988093199e43bc85890e6a1e3022c73350e19cce06ac8708e6721d216ec20f90ef8352399c1f985e51cfa133473850e19cce43a42dd80470126333c71d8e751ce2438420f50e98812102c2028e7b16621f9c72e4f5380c60c7c2bd8f52913b38cc24d481b9cba39ec3f3c27120cd06a673381ab053a399c0498ccf03521f9c00a8047008a435c72e881b04a634fc87485e50bc639e473d8531041e145c44e50e99ce2388c73e86610ca6133448d481b9cce024c66787e7002a39c40238e5d080a435c7118d95035216ec036813b028a311c5e1847f013a435437f876d1036107a3f3cd9500ca399c0498ccf035216ec78d8e3b1cf639dc73a857b1ce2438423c87e71c37386c20f489f852e020240dca4b149a206c44f8e7502d238ec041804504da3e9a40dc81b21cf39d444fd0e11ce1206e0b490230536020a0d4d0e91cf2178473d85e51cfa399c0498ccf01162cc40d480151c7639d43348409097e16ec6ca8e710af6439a0d4ce67053a024c667808b166243a473c85e51cfa435c71186611ce2194c44f80590352206a874ce6721d206ae0458b30835306a40d5808300fe0a5c876c01500d943a629a8e6721d243ae0498ccea1d313747388e7d0bce3c6c3e3801502ba069c86b8c471c461984097865310d1439e23c87ae9f1700547c550e3881e42f2784c40f1e1242f23d9c5a70a571c7c3d942a189ca14aa14ece6721c6333c150829d053216ec5258a4d01162cc48338e5d080a0f9401f90e721d21d9c3b587530ebe1b5c85e851321d612fc87681af029e05a40b1815d02ce39d46238219090239e425784850cce16e473d50ed8352020a875c205149629340dc81b501d60c4c342805f042a009c69f50e99496293420f84bf037206d403680df0626005471750e78532022c59890671cba00fc1f2840521c6333c15082050b76048c0a4813b028a39c46ca8e23188e2f0c18f8f3f004a1bf437f86d70eda)) (q (ReplayFast.packedGroup 6 0x1cca376cfaf0dda3efa63ac24d0cae415239ec3f1113d10f61c08686814f10f405346bf8e7a0d6a1d3cf49012a0e9c35f8409012632ba35fc09523c60e9c01486bf012632bc63a85c10aea13fc337824719111afe04a91e3074e0eec35f8093195232bc2e08ca7098211e420f87691a2232225b7cdfd222a30923b1cbab222a2d7a35fc0290776024c6578ca70b8215d435f841f097e32ac3cf8747217e0f1c7d7842b091e13b45b785930ec6327c1248c8899571d4c8d18be902e61e6425b8ca31343110c37946bf87761da43b3874923463ebc8f543a7a3c602541d386bf0126460c6548047006632244d08fff195526862bb840700520eec2e78ee909ea19bc3a3823d049244540368c9f02862fa235fcde90126328c65486bf18ea3b843a787470e961c743a9875f0ed646dc85e8513194e11e4260841f010616ec0a790fb0b6d1afe4cf89a100520eec64480650aee1afc653847921fe35a426087470eea1d5420f8273217e3ba41e38faf217a174c2158cab09da16245b7851319621d8c24d91db193e04bc10f8be90906404a35fc57700ca0eec3b48d69194d0e9e8f18095074e1afc049918398ea3b843a7871d236e419a35fc3bb0126328c63a84051dc21d3c3a3871d236e020c0b98be900c61afc364847f194d1afe2bb8c88874f478c04a803323da011c7808093074e32222a8c12f1cb90e9e2bb91832252011c884844f19560f6c65385cf1dd213d478f85130a521d3c124835f0d9e327c2c785510c96193c3198cb10ce6135c25d86bf02ee0e9a8f6d1e3012a024c6518c89080a329c8f687550ed21bcc22191ef083e174c65891f189ae14ea8f7c4bf099a14ec65851ed87761d246888faf08fe47ae5b78f3b17d147a61248e92a3cf15dc87f51e59f5e10d40998d679ace1d328f1c095012632b28f0c52907b5477e093831f221947760958f3c889733c47d78b7c814f029c22551db8bbe476631b856ca37315dc1218592a01f019480751a380c646e279ac03323450e4e1c98f34a3af192c7ce51d58a26474e023844f07b547462ba85928b0710043a487770786160c24b50078cf219223b1c03304ae052c16680d5003e07b228dc13f200d138627087630a35473e33186bca39b35446d691c19dc200bc8e051cb98ae36b475591c9890243128e3c5750b8646928dfd1bf179d461e8de91870b863ac28dfd1bf18a54716142874ea30f458c8c38d4ca3872f3c8de8b9888af115c8c751c18e9e13fc14251bf9ee63a7a8dec5d1230d46ee0b98798a37311fc83d51b784b6463c644516ba2d6107a8dac74f06be165a8d9c0630f2946c627f8f52990713fc27a8c82a35f12047e751ad88fe3ef28d5c5770f8946a688a8c0ea34f13fc8c64d579aae042a8d2c02f09fe092c3374de9880a101c6f451a384ae466a8d0c5770aea35da8cfc2bd056e034c4b9519d9eea02d28ccc67323313ece0178fb2a337052c036519989ae1b0a8cbc31b047546560a0811ea32713b411e866ea323037c17b518f8aee091c7eb518789ea15dc1219187000a19ba8c6c5750cdd462e23f812f218938462e785c11c21462623f9158a30f3bb47a09032a29715ec8a55185803e07928c1c17904ea1f0a769c17301050a16125835f0aee0a147694fbf825200a4078809d1f7d460612688249f1f05cc7c7517f8ca2164a8bec0290486082427f8cb6a2f70fb4757514387da37d2769c2431da50a1638e870f196e0a147eb4f49a2860fac8b883e31e9145e62bb8cb722ef1c442ca50558aea170c82a4f35849a17543288f350b2545b61f18e84a08712048b69042a2eb00cc8b9c25700d945c61f18de4a2c7092c2bb9162a2db092c24080630aee06f488a916c8f970eec3e5516fa1fe1dd4860516d8e163ef41428cb6a2d741ec3b34e3f84ae38fa8b4c2c703c93e763398f9c83cf085c0f35167815204828b1d163229d45962ba915a8407148c101514d84be090c8a651639e823f5a8b0c0f10c8e049404e828aa2bf0d7c2ca515d82a61204256515b80c612043df86469e2b430432b8f14a2b3049c8625151826645428abc0a5027e033a8aac6370d7d454e052814120fd42ae12b90aaa2a310d43c2511580c644528a6c7711e8236228a1d14d2285453e27f824b0b2145361ee804707b214948668b258f322c94833514b84be169a8a4c3eb228f0fb41f18e82a28b050c036514387d60fb467380911be945061f582571a9e343468d84e31a9944fe6a987711b5d44f674e8ce3189e191c5e5513b84da020c1bf82a881af005c06b51399922369c5cc8cc31b4944de15b82bb03d944d610d82cb003141260219048a26735246618d4aa263352475187711b490dc61d48370a25f0114717512d84da020a895c0470f32058c71751298c5e18c402383da80fb09b40b3807c9ee73ebc7b98fdaa24f10242038ebea24b0ea41da8050a2470ebc11082aca24310242028cde99fb13042668cfca23f06f47a9511d8c5e0f6a3b8c1bd0ee1446e20485c7083d446620786f2a22f101c88ac4810d9141c600c907105320202807c4790af6403a1f0c03f07c1444e10d90aaa22310242028e90a21f11fc23c8c50a21b12040a9810e9d830af415c811e899313242698ec0a20301fc0b68e2ea1f7199c25750dd82e601fa867c169010542ae1638018a0d7029409047738c421dca444c6851111) (ReplayFast.packedGroup 6 0x42fc7748443098e10ac6ff90651c091e3e312804304e641bc3c78a1514263e9c3e285d31c1a3d0c0a78a1a8f8b18940238de9008609cc83787c48f373b8427f824f0f351f166fe8f8d184e11fc50a8a131f4e0eec6b98a1b1a22053c3b48f43083e1334706478f8c4a011c0218f8d04e641bc1dd816909b2204c65487c50b76173c2e9878f1f4e3d0c6f78d79080a20f23c7c4d90bf6181450b8a1f0ce61e3c31b86c3075a198a41ec5d31f4e3d0c0d88c2d0246052423f90c510791f160b484d9195241bc1398f8d0c4a010c40987c513ce3e9c4448f4303621c8c6bc8149099a193c330881f914a016440f47c582d21364654906f04e63e343128043219e204c12d8047003a00a40c283bb0aee3e5c44a8fa71e8606c40a484b708862ffc2028b191a32195c3e24bff97fe1d543b486f3083e13346f74bff8e2e34448c7847f17fd3e5e1dd8a051312101423f8d110ed2107c2668f5d143d225626c816904e641bc7d38889036e1c8c50381eb23260792409ca11141e30946b88fa711123d0c0d887231c0a05243a08dcd0cc20c7c3288641912a016440946259f1a09cc8378599005238ec03f8081029e058c12d8a1b1f3a160c2e98379181e27a44f38d791ee63e9c26e83a1172a162e0a281b886f3174c23c84c1080e0eec03285771ebe344483486c9086610b43c1871d0e8e12bc1e3862509de162c7de823705660de4320903c8b07130420383bb1cba107c2bb8769181e27a44f387490b063dcc7d388891dc210ac5ca8f971a0d3e762038f8d00520eec5088a0f184a35c44448063090215dc88b87650e8e1c7c7708ee9078e34746ff84ed03ce42ac6e6831f049208da50dcf8d142a284c6fe8c271ae63e9c4448f730aee2eac0a2806d047a286c2e98e0d1c0f13741d081b89437284c50a80291e3e19bc70384ed09fe347c79582cb03ce428a396c72d002a00c403f814f02ba02546148bad1ee63802396c27320de3e3404a8a1b143238046148fa7111211fc3968e09080e13047ce87470e9a1d2c76887530ebe3b943b5841f0b7640e45d6814500da40ec11e814f095e199c2d88d750a26374c6f5889f058a15446e8503b80fe006c0668305035d40e623f8435025a12627a1c4dd1e853e761398a1920de286c4448e01217e3ebc2158bad028a034403682cb05920962396c273143241bc50d88891f4e30a4700816909b206dc1d983a51aea38543308dd10e821cb27cbc145059603427afc3bb0aee34443648f9f0ed21d1c20f858907853d267bc841e9cbb11e416e87690ece34448d44cb1a0ce2c940ff8fac995f095c8684ca98c6218b425d4a0b9c76007482484d902d241bc0db81b10292281c0f5821f03ce0edc2fd86050cc63e72503c27320de0adc182888891fb093432b85968f37195c8da473584be15ec0de8fbc8e5b1334329831f11f91cae27c823f223d195639987aa8b43019481d43a7a1aa3b821bbc0ff028e0b3406843758cae04bc24d4327879600fc37983d10886144c238847307e6159431b90630b6d0c8e221906485bb101c83042c5828e0e9416481b908ca0342114c47f2189072e1be83b682b318ac23a40ef9e920e9c0ac8df7194a1e6c68d8ee109fe1d3c1af8df101de093c32b85950aee35ba077cee10e9a19943a7871d0e1e1d1c27f8a07141600a41dd82291ade01942bb8247037a32dc8c7878104723b7c103820d06ea193432a83270e6a1cac16e82c5013603bc01d8133039508a6039806f0dda2e9c018814b064637cc114806c864711fc0318d6f1dc21d3c38e870f0e8e13fc01483bb0aee091c65b918f0cde1e04364820f0c96193c2d08df51bf63e746fc4267805203c4160813106ee3b7a114c23d1dc21d3c38e870f0e8e13fc01483bb1ade15dc0de8cb7231e44543c082391dbe081c10684130c1e0c8c162826704521cb25dec12701e20b047af479b82b237dc65283bb0f3637cc6f88cc3174e3cd403990c10eea1de43a58ee91bea35bc0328577201e43fc6fc91071bc91e6e0ac8ca51be237dc3cd8ba71e76308c79a80731ade195c094847f04920c7c7cd8e5d021e1cdc0c883588f371bb47d7813318461d1c41381730ea6050c3cc80731bca195c8f28903097e2ef43794781878e0a263da859482b300a40ac809119d232a41448ce48cd745cc039428999622ddc6718f35192233a40398657049a11e44dc89b500520eec032857709c632bc673879f0e8e46042ca83c50b8613ec277842d19d6441c66a81ef007e1ccc37287550e3a0f4481c866b0f361e041908289046d38fe2ba90f8996333a46718faf0e8e3244657c3bb00ca15dc271900f21fe339c675910719a932ae8838d448f273a7c73f91071d451c161e3866f0e8e170c87f8bd3220e2f1a1bbc00d016905660488f97005232a40488f9702b22ddc6718f3b17e211fc1dd83771e6a01cc0f78f39218a32421bbd10319ce138c6484159937226d4250802900de338c7d784350e9e1d341af871d1dca03645f8817302b201cc1268657026e127424f840108fa11ec7b4859509aa13ec27780c482b3050c648811d023615dc121831b0036414206ccfaf0e9a3b9433287471da210d4096809d08fe3dcc79f80b70932127406c83770c9e056426a87050f2532a663e8ee109fe1d3c1428c90994f052c1668e3f003e41fa64fc575081e1b22644c575081e)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc0b483bb07a244a4506897b14aa298c4f88f35081a090c039812f208d111615e844487a3090412d8029036211fc139816302d2059c0a786851f4e0f440a28f35059609d40688073013210ac097909907890f4623f8f7300c60eec5d38bcd23862e6488381e70aee090c5e38705081a13b482390ab025e01ca120c029036211fc0a78f7304e6018c0b4816720ce020400d844521260f443428fa70b06051406780cd0856281c16482410789160e01483bb174e2f1c5e68b8b081a13fc8218b98888b0adc4bc80ff0873051406643d1810200dc00d906704e605740b1816902ce053c1dd86851f4e09d45e38bcd173210342bb8d110d921d543cf83d10a262e9c2bb80290486138c8df81e70e0a3da427691db17a909d60a28ed6848306e4039874d097e04bc32b8f2c836309cc2cc806302d2059c1dd8df114be297452c8a5b1d3a1a147d3848105f200a40d8825b1b4a15dc12184e30f2600fc2068d110d921b947de87550e8e1c740e081bf079e0f141e38237088a111c3088324836300a452d827314be1a1417c81691d3a058c0b3814f0102006c0d88bcb028a033c066806d1e5610ac15f823d1a920f1427f82091db906c6040803720ce39fc52c8a5d1b4a0274206848100c60eec2bb8d110d921d6c3b287550e8e1b2c38183cf078a07040df8113088a111c21c832480f701ec00a81b1029e01fa0d8c32701de01ec2c18c5500622f447b98ea080f70c9c5358a6901de3e3462a8ea100f61e64742808303623ad403f804504822f4407f8145207606bc1be88888483103c23f806307763ebc3a386c90af636aa0d8cf8d18aa3a840418a6b14d209d4139807f1f4e22246d580431e863adc0d884bf0f8a204c5e841b183621c8c0a480730e82198418f86530c8101ee19380ef1d423e3462a847f00c637dc1dd814f02d23dcc7548bd1028a01b411e807b1d6a104c395825b0482353c39a8daa848311fc0318f3500e636ac120857b001a3ef2395c14501fe058c0b38ea11f1a31545358a690102006c02280cf019a3cac342830705920c143c7407b81de0c9c7c68c551d42053c7b98bd1028a01b411e80ff02c6059c0318a6b14d237dc139868513d2096c03d8dab005228446a7825904121cac0de82c9058a3abc06880cd0f3a10ac04c87bd1d09284679a82cb00e60344097831f085643c43a383c493d309cc0a280ff1d423e3462a8a6b14d2020400d80cf019a3cac503830705921e3e6a781b900e60824232812f105d1d8e2e185751f5e1ed48c0432787d60c9a396d0391abe3f6a2d3c5750b4d18967898596864f0c9c07743a78b82469a1bcc063090215d41d3432787760c9c396809506f2005401980310b0638ec312840713d213043c785c10aea107c3b487670e923ebc3b1478f9856348c5d7878f1dc127a68d08625080e0eec5b78d1d13431d1c77046258776347c7058c271dc21d1c8d18dfc86f3025439683270c4a101c7c683bb234227a426084791cba174c2e08e111c2e35dc0328f5f1a2210ac21a87550f062ebc1bc80ff1bda268483249e9a342101c2508f8d0776380c6b88c2516de170403284810e8e1d9c3ad87651dc242fc774841f0eae1c0c68e842b1bfe12fc2638e0514221e646f386f30886129483289e901fe2ea2508c6371f1a30940a7816313d22ea407f814520ca11dc067842707e211524f4c09d021a048c095806d04ae373244ac661107b174c266893a8c4b3e3404a872d064e00a41dd889513d217042048a11083e12fc41e8625184e35cc8d1847f0e8e42fc7d784911756431479a8dce907b05a441e4a1187761da43b3874923463ebc6138b5f02d2136441149e99aee30ac705847f02d242c426c8e3b219e37b4022840504f234441c58755134212ea44acdfd02d2136441ece3b219e011413c838b09711cb619380950e591f167d7878f8ef640e2397c14f0f311cb67098409077635d4032857b0e5a382439785c70b92383c70a84dd07763e346148e01222e13046b487470f0642fc7d7842b175a03fc0a290650362110c0a78ed48e5f35d403283bb1f1a30a470091170ece0b72396ce131aea15ec03281692162136471d90cf1c0237ac0228f8d04f230a41c5847f09761d6c2218757223119b681387988b07005c0ae8f5886f3011c3cc9067164a053c0ff90e71da90c9e014872d012a0c9c00a8033006238ec03f8081029e057412d85830e5e0de46078b951ee635c21bcc4070b320de4336472f9a3e115c6b9458384e641bc01486250b0635c420380290cdb309468e8ba90902091c05946259a3e35cc27f82470aee19ba193c72d012a1e3c3e285bb080e1894021801b1f1a09cc8378029064e130423c90830cda279c0328f5f085610d48cf80ff12e519b62e98fa70cda303c6bc84dd07423d0c0dc814f028a3dcc5ca466d8ba60eec03285771ebe1b2421584350e8e1dd41e385890936048c0678e0717610c9e39680950f1e1f142e985cf0b76101c2508625008e010c7c6827320de0eec5088a0f184a35c47ce8de71c0a37fc7d384811a22096c26e83a11eca19b43aa81b9064e052439747c58c4a011c139906f080e3e341dd87c50982160c72e82dd029e15dc3b48c0f13d2279c3bb8fa7111240e45ca8813828a40ea3e2c40709420eec5088a0f184a35c46f38fa7090215dc6888b6f0eaa1da43a386f3083e) (ReplayFast.packedGroup 6 0x309e0b584b6984b180c32e4c0fa3461e7a5ffcfcd1f5d2ec62ba85bf0b1d2ebe2ba85bd0b1d16de31685b6975b13fc27a84489757053c0854ba9814a3caa5cac4ff236a3b825b7c5bf23a12d7e27f8b318b7e4632592c2c100e52c66315862d0d85289651281b894bb3fdc7784a5982ca42da512c0df0369287e2ba85bd1e3d21e62bb8ee69027179429088792102204c10c4a1ba1a6086250ac5750b82164a508c5750b82164243cc5e510f1282e31b8f66940f113c25b461989ca18642b949e98a0e187400c48998c6e15ca43cc5210f3a15c4840804b0c720bdc409c26f0cea16da272c5730ae2139428747cb89fe16523e1c12303691be632786f88f270b348a9478f8cee1b0a1dfc1c1077d1cae2e0918c8e47158c2f4470599d213fc63e466b898a4412320c31f21e116b62ba85bd1dcd10ee23f843a8b4f18dc26e86c28b0710d423c90768a9718f418c44a7806a3d12222c40d22290f4624187c2838b0714010439389ae349a1bcc54b10f10c9e20485a6851f177c31b919884830c1417b41cb89f23d4a0d8c5cf204903be31e847480f701ec1ee8327036203bc120917081df06c4077807b07ba3e3419381cb07c60904625407788fe01da12cc0630902442a0e5c1cb036203bc03d83dd064e0eec1f182411d0e366c12c914d1a8a09d60198cae8483011c120425980e639fc0f7918b1b3509061ec906703fe2c920e5c1b100f60c9c8bd916d008e32c20d8c0ef00f63e3419381cb036245c4883914283970fb41f18c53220e312a0d8c32700f603bc0e5827320de16640d88275002a00c403f814f02c609640a483ed07c61e4c23f828f09fe092c03b8241220e2f3a147ccab1a9909d60d8832700f6072c13a87990106096c1f18d451b3645f420d918e84eb03bc0d8832700f60f740e5827320de16640b18259029201b411e83ed07c61e4c12080472252441c1ec90671e0222248a082230a1a16b41d284ff0412226414788a8848300a46a28d9b14a2295427f820905ee3e9c8bc83a50c9e06e426e8e8883630c9c03d80ef039609cc83783bb006632bc03982590f3201fc00d8043036211fc09783e3048109660e58073049a16641dd814f07da0f8c3c9847f025e090488390671b52096c74990c4848301cc6cd81ef2189072e8bd910722d9057611e806c81b3104c88a407b82ba3cc406c815d00f603bc1938f8d1846313c1208c570aea170c8d28c03195e01cc3b18b6301fe0514411903b035e13740e58082848303640778f8d064e313c0ae87991896262c4c68c2300f641bc139808300fe3e9c12d804300523d0c60a8c5900ca15dc12191bd0baa193c7b4878118a646943cf84ed180643fc5058c5081b30574798806301de05743cc807b064e0364120825908fe09d41dd8d1b1bf237947708c9f0e8d09d61dd91cd0aea170c8d28d0d1a8a097c8c38243081e322482a86e50f56192c32786570e3a1cc489f80730cce13741d6915484b3352475191c71be1090606c80ef02ba1e6403d8327077632bc039824108fe04bc32b807304b237e46f28d6f081e431212cc07300c607bc12690c520aa36b2120ccaf00e63a8c6f8824d0f3239fc207857500c60eec6d2831f16621c6438e87570dca44642408443203a3a7206cc0ef02ba1e6403d8327030a01bc03f801b006e09d412080d90b0603fc0a2806d035e03341b0825881b30eec01680d91ee61f147d784a5094e1d1c3a99115079e15dc6cd42419a9209046f8427581de057403f8043003609cc83780630f3201ec19383bb00de32bc03981b108fe04bc32b82750aee43141bc81ef088a28345d38fa710260bda13ac18513e227bc7d382f700523d0c13a8daf1732036426187c4836332bc0398df114be296c6d28fa705ee15dc18f8f4304ea3a945e5812b0725057603d80ef064e05740d88c2307a200cc32043d182d2057462883bb189e11e41e88c570aea170c20991a5180632bc0398657049a41540328c1487a305a40ae8c51189e11e44c5898d02c6059c139868507a219066018ee1005e13fc3a7828518290f461398c4f131626346578c1500e601942bb82430cae0de45b181451e560b2c00f802909c61e0462984ed03ce07aa1bcc3bb1f5e04dc48190d48363053c03d8327036200cc01883791ee6160a1bcc1b1064e37c4019807b064e3524120d1c11b4906c60778169029e01ec19383bb036209047b983d10c8237cc68d8df908260de2320c47f029e3dcc03181690c820514036823d08fe018c1dd91cd0aea170c8d28d4b1a1a104c87c825f20aa1d1c8238fbd092a00141e24641979a2e2c5e984130f950f4623f806302d20eec6578073025e195c1e8814500da08f43208df31ade37e420990c48c83018c0ae8169029e0eec32083f90bba011c8338b2504b607fc7498fad144a36a2320d05523950f465d38bcd17a60934164c41320a9090603183bb1be23a7475184810aea170c20991a50dca1d946a4871d0e0609045e581451e6a01b4039823d1b4a0c7c5984241813a0434091812b0cd506c60a7807b01de0c9c13981b11ee600a4120825b088a0f442c1814500da09641649083141a27744f885bb22c50b2623f8167029e1a147d382c9074a033406881b9013210ac25f83c50e8e1d347688ee50226125c18d864b06d5160e5d38b8b23822e621e8c14f03623dcc222824104b6)) (q (ReplayFast.packedGroup 6 0x400e0a1817321ee3e3a793c3c70e9a3b943a38ed10e9e0d7c89c8f270e8a2cc489e8249200543ee10e85e51c121e5c1538073029a05fc12d81e50376007486e9139049240c2795c25300660874705807502460ef41e585991f16035c0e28081125a37ac7958bd512f62ddc5e58b9917a2193c840910517993cae10e82531f1601fc0a783bd0b3243ec6638ce307c63ebc7b9874717e205cc79550fb87960874019825301ae3e2c0e28599010224b46f581e9038606ec00c82bf00fe382c87d83dd0ade18ac31e900909060f8c889c40f077a399c7319165187d43ee03a8123004a03c487d910b9d42399c21a90fca1f701d4091840f077a15d487d8a451b1a3984735864f2102441473150fb81e20094040825b00ea048c87e843514be369487d9105a1ba412c6b8814ca1f7048c74e90fb22b601cc0a18c4ea1fb32ac1e250fb849208d438d8f331dca373c79350f79ff612f2878c01d21b9439e6b88f8b2095439638e9030a1c717943cb82a704d23bca86dc2511c11434602c81d49ef3416c7bc8cb0a16f00fc87b50a989ae1b1283bca451457027c51586d5006240940398b25881e0ef47508dab00ca15ec1228b2520ee3152592c57b00ca103c1de8f3b014a04fc75484790eca047c38f831b20791b5667483e316490746031802f01e21bb404e8da5037a1b1c36a86e70e8e017c05a81d1078d2c960178bd11d4203c409984350dda3ebc6618c550e9a3aa43328827017a050c59250a3813a0c7c3658719207913f612284fca0ef11fc18f905f8eca1c7c81e504388864462515c09f1ccd073e0de870f0e3a07545158770813f027c0e7840f077a31f401890251a1a35240398657026a42046a58f3b2312300a7f9c6572101372e052919489fb0c7c81e41cf839e13fc017809f0aea103c2cc8031204a01cc12783e31dc21e043a787470cae0d7c38e875309fa44c25dec79f0b2123460cc86b2839f027c0e78cc68e0b00fc20790fc839f103c1de8031204a36347308073026a195c8408e631e76462461f409f813e073c1f18704916f3ba41fd83e08e8b193c5d841cf8aea073c5c583e301e200a468691331a9204cc21a86ed1f5e300c3a7874d1f1e05cc38e86650636020c05b825b0ddf003411d44fd9fe642f20e7c1cf07c6428a0e7c02f081e0f8c01f80f104ce3b8403987470e9a1d4412a87530cca196c85e805f040a13f412381cf1b4a04cc21a80bc89fb3b843a7835f09fe00bc2ba866f16623fcc2dd8457055a0eac6d7409f813e331a278c5170b7a0f9c10784f720be438a242c47f199641dc041409f8aea103c1de8d37177e00fc8218d8d00ca06f4730809f04aa098c61f814300da209c00a8e63010211e412d8fbc84c701946e5409f9cc204cc6c680f10056290c5208a3f00e60b0432b809f210223445de8e63013230fc824882721ba05cc0228083024201ac136874505ee203418488b6813f0b040de806500561bbc373870f0e3a1b1c0ee81d5231e121404f809b09e213f4103820d04c642a284cc657093d1c1663e87051dc21d3c3a390991921099e770874d0cca13fc1278266a1472e2c27f8ee117321d3c3a3909988ae091c1af87531fe6438a840d00f0eea19aa30ec61d05b541de0b98beca0c3195c03950518e221642823d0470c8d239e160831f11cd411e8ae878b8e061e2a3d9c57b0f661dc2821cd37048e3632468c02b0262410a448c8b5112207444685043858202d281ec1bd090940ee240812b063e06f42bd824521b63cf2813c2c103b9409612a919aa047091c65b41f984da07e26f4d00f0e8d26061248de892ff26044bf82f6a0430954153501d9916324c0a191a317cd404667c8cf3098210d423c8d20a007050c0394d77805e091c6bb43a7805e0e9a7e6c41322b53e7601790210ee13b767d984f91db93e5e1da879697573b445d54f658bb2348a7afc63906320b6c2fa861d1f553d663d885a49e8b107c67e8cef1a4633da7a1d0110909132626784c89e63134474e4f2b9922338c672900f19d53c9e7568bd522a23a92780c39506b13b9e0de8afa9daf086c10a82f683fb3ebc3a68ee50cca10d47b9809d2072053c87280b680ab07e40fe82f6800f07540038055016938f61718e3c9cbb0c7c1fb4e3d85c209fa70bc0a50272047a1fbc3f707f20446088800d047138563298f4c9c27194c24f48a7814a04e406648a382a2430a44bc8a3114e1a6c44b4e0784d6381a708c1411e4d383e317862b0ae138361d582ac9c170adc15d81e49c130eac3cb4e0784de0bda6f6c04306fe37b2702c4ed1661380e10c82a69c030e8c1514dff841e32da6f6ce3d1bd937f61d182aa9bdf08648014ded83d6090615b82409bd717948ec4203808a080a44cc5e5113137a618f86f5001a042a152c3ab0549379e2f283ab0551373e328839506b52bfe2e98afe9b9b037c0824d7987d60f8c7444d7789fe463c20d8cb69aeb17cc2fe862d239d35ce06c8766905f15d427a85bd0cdd1fe641780590ff12ea609c8ba8985b1a2c61685cd1d611a3e347841e96df19445b74d7184a2444a6a6d0cf04da13640b48ca91c7601147d38889075e408a693c4ff0f01348e263841e9a3f05845034d1d89fe164268cc4150d9132c63278b6e995f14847ff85710c7a394c7fb4cab8e9a199405e4c2d8b7a16fc7594c2b858220e2614cee50939) (ReplayFast.packedGroup 6 0x28a0e8c1f7054214440f4409f8126026c0189025013e103c1de8d8d1cc201cc7338613231201d409f8c3e839f3d643ac409f8126026c018902503a200a41f1840f077a01cc4f88dab1b4a04d445b809f1b5201d410e813f182a018c23f8c9f19121d1c3ba8755078e1be485e84ed039e36ba0e8c09b03a208ae018902483a3024c04d807303a2026c115807305060b6c5928d4e85b7103c1de809f23122632141c073013608ac09a83bd1e76029409f82fd14560bc42fe832f023d08ae6a48a5f145507462bd802907c6103c1de807504a6048c09f822b03a222dc124865723121e04840898b131a314c2768c51043a07e682481f883a315ec032802907c6103c1de8a6914d6315418f847f060207447f187471d521d541e3904907c213b4757821d03f108ae03a813f04a600a41f1840f077a297c52d8ea1189e22dc12491591d3e120410e8e9d209214640fc8e051d49084e122857b00ca00a418f903d0e321c743a586e5217e10ec1e341f9806a44d40f48f8b01ae070c0fc900a83a312043df910c839f144c6f5409b8136084c5bf82130136333c109809b19320744109809b07ca103c1de80650af6073c1158143104e33cc1418cf884572fe45ff8cf2839f084c04d822b190a073c1228cbe839f084c04d822b190a073c1608cbe839f074411582130136321401f83f507ce0f941e581cf07e633c4459843505b6188c46241cf87ca32141f3802719e63ebc864874f1a0a17940e7468f8e8e3f821f3c02707ca00fc1de823d04aa326465f83e717f212146678cbf19e604dc808448580d6209a141cde91f5d026e0e8821304560f9404d828309e21404666428383a208ac109848481370f94242850116e60f942428501007e103c1de8283136226b46468247013633241318f7917da334c0a185e5075601b4156801504424402141c3e5090a140411e8255191a026e1f28501004e00fc1de81bd00ca26ac4d78cb319920b0409b8f790cae28543cf87a30f4a3bac363870d1e66463c04d82828a03170420783bd074e3b8411e824f048e1d1c3a5876b083e407464984c100da468c64a801521ba2f9a242cb6b18f231cc1f283bd18fe3ebc3a7874706be1d4c8d1900f22322f9464084430d1e209a225cd690ed20b7221dc50109e610ea1fdc3b10d8908ae0e88075042608ac22583e507f5112e5b98b7f116e2df21fdc44b19e6333c1fd8cfe88971c4c2e08575077a112c6668c8d0a2e42dc0328f090eaa1c1412d8d690909112e1de88b70896325c3a7874706be1d4c8d1900f22322fdc221868e8e2733c445b8cc88457084c129807503a20ef41158b7316fe2de41ef871316b205348d18e090ece416c5c1471396fe15d45b9802916da2de44b6825300660874705807502862dc432b82490f023de42768b831f1600643cb8305220108ae1298033043a382c1098075024607441f28025045633cc6679011138a432482485191a0908ae0e883e504a600cc10e8e0b042601d41de822b0e2632345d88cb3028638245f68cd323461d9c82d4bb19362195c1248f79142a334c3cf8519201e412466547138b820f941298075077a3ebc864874f0e8e1d2c1af875323461dac88c82dd08861a3c0a68e0917f91a3e0a19003192a32ec32b8249142908ae0e885c10aea00941f2803f04a600cc10e8e0b042601d420783bd079633244de8c9300ca1c4c5f9814d013a382467b8bb121ce13b433783c70e9e1d1c3a5835f0f621b1c2c7822b0e621dac3474bb18b8215d420783bd19de35cc7a247139926332410e825300ea00cc2cc81431972092439584ed1f16035c0f481c521ba070c2998cef1bd633dc148866109be131c4694213812607460e8821285fb0bf46a7421384261b5663e89bb14550a0e0ea828306b50f9e0de80652145074610981d112f628ac5c541d183a2084c1f1861283a3084c0e8861285fb34346a48ff31a95074610983e705fa027c0e8807313ba27c412a8ee283a3048c01f83bd05fa027c03989dd028607444c64613a0ee34da1f3c2130daa353a17ec09f04ce2772109c07504260f9c30982fd198e339c45b8ce88c272efc5e788b717a10f9e1e5914707ce399217ec40f0c2639947338d8d1cc200fc28b85bd0aea019417e8d7d1e1211fc12d8ed3187d184e3098ea11d5e0fee7d783fb216d184e45b8e9f1f5e1bb4661874718a63a9c3a990432005084e129807500663cac27685070c26084c6638ce319d20f8c7d7874f06be1c743a290fb19d9184e795850709da094c03a8033177e2f2c5e883e300520f1c3a7835f0e3a1d1487d8bd484273cac2768253006608747058075077a084c1f18e67148a3634730857500ca0bf482485191cd61d143cf8eeb193e11fc61f814302e63e3c0398083063609248224213843a01d409182530066009407882131d42399c88586ed19860afc62a8ea921e20792109cf2b09da094c019821d1c1601d41de8213148a3634730806505fa412428c8e6b0e8a1e7c3a98c9f223211fc2219003187d146610e90e285fb048c1de8e63222642040a19060842703c4012803f1e56141c276853500ea048c12980330392103c14083c70e9e1d1c3a6875106be1c743a986650cb642f488c805f0a32110c87d8f272006053419990f705fa084c3898729055e184c30780b71762027462c50f7a1fa02d421a809d189d))) (q (q (ReplayFast.packedGroup 6 0x1ec58948e39e7a357c81c484f89fe01da020c04104c5212e0a78fda84673e147b882328eb3187c22086071de9155e15b830705ed0d5e1c58f6286a3155c445434386860cf41a9835110b90d0e1a1884b06ae23a21a1c3450686213a1a3c353068a238a19bc337069e0d1c47442118412084422443b389ba0eca10bc6970eb1027e0c2809e8407085c10149c18ba630b2222c3bd088926fe0129160899f133c67e425184a242ba4dbd129225526be1de8fe2890f052424349ab814a406a1dfc57d077d26960238fac933f0b6c4db499b8c9229a2246c06509191ebe20987ae878304d47cd4325805e0f02158c2b1064912a603284a8816700b4059499380ca3ef22d5c4130b55023e039808f1c45117e22f84bc811f023c51a8093011632fc59089931a9a22cc2608e429327023c0458b211b0a024c65f899b186e018c1f583bb13261d1c3a5876b134a3944204857b133d26963af8a290f8e09c4459814f080e1204257841f0cce3ed24c9c08b1642024c65f808f07d600a451b8a35078e13b44d28e510f8e3f6478d906f02c6264c69782531dae3e2a4d2c99b186e28d40498cbf011e022c5908d4d116612042038d8500c60fac1dd85990af61ccc3b4841f223616ec2e48e4f00a2449426e86370d863d9c1c5906c8b1703fc2c5499f8d9211fc721499b9336024c65f499b9f1a022c590499781fe00c47be408f9ba201cc03d808f1641264e27c84ff1c9d25fe139906f11110ece1d98fdc864f1704193496d8ebe227a4b2c3bd193d0e3e33f839d071d23162668050916701cc45988c4922b051403a481387e2204a459ce4b122a39341398073146628c470f807b1b0222cc4968e491b92024c69587db197524b678d804304e2178489d8e02916736042bb802900e60fac5198a31047a06c47248fd9116524560398e4b122a08f470f83eb00f60e9c1298d2a922b392c2ba80730812387c72083bb07d63604032809319763e3461a8bff177223260a28fc6918b022c58e48b3812632ea428cf1b04e64052426c3eb074d1fde1ee805e8fcb193c32b805083fb00b40fe47bfa11641e457247bd86fa0e240db47598d1a1a5448543a5874a06e239ac45508e51c4e04e8fc48e0b09c47bf46c18286209a357c5750b86460234cc1730971109626d86c0867308fc39a4335866a0ce4212884b066e2132212c347067a214208ac115084a242434d8940884b1a643578914822b1aac35486931219038601a82cd03d90306070811501821092071c081071201fa056c42701c602b2088c7030e3e044236ac2db14811a3e32e83688d0f011c1ec464981160b6c3098a4b05d20b9c16f82eb12ca01ec7c68429132627e44f083eb037a25fc53c809d00c610d47b987bd029e1e6452b46138062051428cc2b7057a3c1221dc2b9057a10ea280c3f10a0110e615b82bd006210e2280c5210ae1121e15c82b704aa0ea41b3443b82c20482003c009000d0f9e0a18ec083171bfc7ed41878316063c0c3885e831720540c587f685b7025416d809313810b6e16d83e70852024c4cb44298c1217ec15d82b704a600cc17e850903d90fd67f686f487cf0f9c04989ad004e024c12381bd0aee0b6c1f584ff0cde46c477084570f023b7c2dd85d3040a1d3c12d82ab13961c741d586f5068226921f3c09313350bf6129803305f90f861d58662860306f4015902685fb087470540dd81ba1bca178c3eb07ca28ea16dc093133d0b46067830901a9084e0239129042a086c10942a19da2092472e83008523029419591948517430432b824f1edd08a609a90988427402403f41f9863e36320e8c28b1fb5032e75284c51d59026e04d809f081e0ef41e582a107ca032c1f981d119fe333c6798c990b8e42dc032857b0eaa1d5c3a487330ed642fc243841e83a30f9401890250aea170438981d105a20b6c32b8a150b1e093c6418c7883a31c4c0189025081e0ef41e5859900ea094c091813f03a207e428b88b7119232341248cb283f3325c65e822917ed032e15083e5013600c4812809f015e103c1de81f9199e32fc4e189bf193200a40658c85048a06f4148821317f10a462bd806519e63cec052813f19f241a438e8f428197026c018809f199e32644e28cf3204a32fc20783cb0b3201d4129813f17f2032c180868e83f30a841f2809b0062409404f81f905220b4416d8657142a093c1248c7285b732cc2808c7685a30a442e083bd0f3e0d7c8d1876f05ba0b4479d8be50a022fb2168cc810a02332a148ccc90a0231fa0fcc2a10b8215d41f2809b0062409404f840f077a0f2c2cc807504a608747058123027e07e414882fd019613b41688cb317d600a416d83c685a317042ba86570492163c6078be68197087470591350032035c7c581e91c5e0b4406581c5010201fc0e182ef125a413c3a08deb0852198417842fd933a09244d442f1a0961834343864885230ef4207809b013e00c481282a107ca15d42e08253043a382c03a8123027e07e41e585991ef20a442768a110f3e468c5f680290cdd0a4610e80d71f1607a40e280810376096c4968deb0cc201441488c9d17fa1f948d641f9999226f46498cb917e600a412490c50cde120427681f919dd0a8604d8031204a027c20783bd05423244671807319d201d4091813f04522fc216dd1a30e8d0a8604f86d4850704fc03a40a381ba) (ReplayFast.packedGroup 6 0x27344f58519849e2132285c8ad0852022c4aa89530a13091c42642bd85b618142fd860b05720af41f3811f14b6198c039813f0cae25e422085fe8877144c193436b89ae3f9a178c99f1316462452d42bb844e0ba417382df05d60ae415b89df13e628b44be88e7131d08fe0a48ee2844f0dac1138a190a12285c178823d047e273c4f38249160200cc21d85631c15089e11382f11336092c12189cc844f089c178823d05760adc28585630a31142e178823d05760adc01981e4844f0dac178823d05d20b7c11345098a6a08fc28482f106d608f417482df044e2732284c50906d60bc411e82e905be090c11389ce8a130dac178823d05d20b7c4f08227844e142211fc36b05e2142c50c823f13f1142e1b582f1048e092c4f345098c1217ec15b850900310dae21482f113360dac2f685fb0c12142c4cd86050c160b6c243894d0b46184c22086630c92091c12789ea8c9327444b789df0cae17fe21a893086d717942f0899b08520bc411e85ff05b60dac2d1861307d6192412789e313ca25bc86489de8c930ba417382df05d628e40288a2d219225d22ffc99b08520bc42f6c9db0bd7091c4f7436b87520daa2d1c9d5049e220a28cc03303d90bc6178899a86d718142fd82b9056e1a3a178c5ed06d6168c2f285190bd617fc3248a41149e0bc47bc8a468c930f8c3248a7513b642745af4649874e27947bc89de8bff294451d89d905e20e9a2f5c5ed06d617ac2d185e50c0a17ec15c82b720ce096c14d82970d1e18142fd82b9056e197c848807313a227ac51083eb08ad156e02390a70ab60f6a2f6c36b05fa168e2f685eb06d6192414b90670bfe146430486050bf60b9c284894705e20fcc16d90cf04a61a244a68927123e168c46f464986d614642f686050bf60ba416f82b9056e179c4a3909f05b610a424383b5044a253433182a32122096c4e889eb1f3a28822f5c5eb0a320dac2dd894705fa2574520899b13b615d427f85910f3e3bac7a589ee8bd714641b585bb085217ac04589588bd719242ba86a909fe17aa354c0290c920fac33745eb8116254a28cc5ed14de192416d836b0b76121c51c842913c614644b58f8d12c227f44ca8dc9037a0c7c54086f50bca3bac541879f22fd14662f6808b14dd09e613c90ce887700cc12b913686d710ec04a836a88771aa41b5ca0905b60dac4b9814514120b6c018851886d716ec2f68a090c9217ac1b583330c0a17ec30580af0876283c3318a0110db1104436443b8b7617b450485eb06d6287450781230c920b6c32b8a150f3e3bac09d89890542279a1b5ca0905b62c041d68a0f02922874504864905b6102415c82b706d60d9c3258a150f3e3bac50e857505d20b9c12b827913ce273c0328f4b0876255c8338a0492c315dc2ba89fc929b2eb483e8a4892933bac8c749298982386a441c6d5090e2882020c3bd082201022f6c5ed0bc6220a2f6c5ed1252251e2dd8a65133627bc2bb8f1f148117b649485ed0852251c324808b12c225546e48952928f18142f682db0c120ba41738a291e3609c416a80470a5e16e2494c5e11107220c456ca09214201ec5004883812a1aa6044895d00f6290221dc3bd0b261e7c87f86c9142611fc21d89888027004c084c1090de91a8612188ac8a831a84439854110e11a8635088830d4a21fa350c6a90d41234e272850c919b2f941238bf890d700b47bd8435195514fe844853e9083022c5844495925221aa248c841092a12444694495892a124c46644918922233a4a2c1570e590bd617a912e808b011403f492f9aca358c6aa8d3b171e43246a5486b90fa21ac247886e8a7b01cc1f28e1885870b0c29e492b806601b2456c5c304be22b2491c923011e04d40978bf8925324a42488493126124a649784951269248e0478cf3024e317a443c073026e04bc5b148818112025459c48758112025455644e989d214441f88532907f012c8f046a18d4222022a0c69f0a81070e0e181e88d7720fc02e882c8d2708642b9454d8c5618b435d45498a923cbc04745498ca6194473845459102220c34988868a83220c35488748a7f452472d83e51cc9031e063810485870b0c2a2892b0a8624a229ec53d0a7e25142a689468a7f150429f89488a7b248c48f853d124115162a285491299303e2eb8de10b82375a2ebc5d70b8639a2270c59d09c121b632b8137086a21b2420c8431092123c420458188f2130421a8faf0e8e1d343a590ff1dca1dac24b858105b92c065808dc69773193c7a64bb189f2083c7a94b0180e6022c03d8b008b37166c85e4b83847a165a5bcc7171a22097c008903296e30ed414743c38dca386c364835f0e8e163c24783c289cf139c0104b6d8aee43625acc3bb201d07f631181ec83bf04b40fe41d783be00140eb488f89fe13dc737488d863e477c0de8f710de90646446890b0322223a446c19f03262232592c0271bfd2c862bb81bd0b2a3d0411c46eb98521e92181c08f0dd62fe206dc30301b52c767b88f8496273b8453c874d08023cb253cc02f1a4d29a60de899294af17d4300850e946f0bb41708225055528d651a8c8509f2333a51ac4f509ee31e2519cee50e3528c60fd84e9038d1ea608887a8945704443bf4a11889e03fc26c83f10eba11d431e8c271fed272e26c8d1e8f173f6c3c58ed491d323a46f149c3848e3d2a474cdfb0116)) (q (ReplayFast.packedGroup 6 0x3e82084c577037a3b843a787470e3a1b2408486c683c3195c31240e580520f2206fcddb00f62c2a05ec0a50062146c08d89ab030221cc06f80e51fd6078406640b987c625ca001c0bd000602e2100c55f0c7d07ee0fd82010041276e74c90a9070d276617685ed0d1110ee023906704b610ec1ed49d596d2023c0978bd893a70fac1f18e8093a33ce403949cf87c60fac74249cda07e1ed48a749ad812a260a4cac07b1309263e0458b0c9317377c6fb807b01162c3a4c4c07b1621261e1bd832e930b02540448b3e93070244663497d9bca0f8c6eb426180f6303c6ef425f84c22c1c12f8af284c309841328d6e92ef022c58249759bae13fc6fb497387d63792305c2a903ea08922c1c08b16650fa61da8f6c854304bc150434f826e160a0d8c3e903610ade2f182b6857b0ef415e4347869e0d1a1c0c3810c1513a60fd84e892e300c48ab496f809639f236ac1d70da912361708f5e800f091c24640018002001a4b5ce0f195d258620991ae850f11e414345519da21542059c24701650ce6032833892b300b487e42a19dd60a824abc02f1db925560128e2692a718ac6ba494d877a3222162c0ff0589251e0ab8202877305941b6435d860a0dec1ae83b892871854321865c928325042e685d31cc9250673c85d91ccd07e603981f9187d24c61f28dd48dab089c36a46fb8df61c5c4c049278126334a2a5cfa70a95247e2ba8bad0cdd17be095802d0bdd24361239178920709341248d6e91e7058408e48f1899a384a477c4071a45239e2038f6491cb41cc7bd41eb8a22222c0f548dd804a10d41f68d2091b70eec3b243e786260f9a46cc22703ae26b2322c6450cc523361bf837d010513860f984e091873f7c2574739881245aa1ccc37307310ede7fb83da810b1ce40424361860a0d841db41ff8c5e07fc17b48bf8b6207fc2da48ad89a2384a447ce71111e34e20d8c02f0aee091c0d84839805e32da1a0c341107121ae7b98be08d4715d42bb8da28d1b1a3443541598c620562312c47f025e093c312849a87cf07d41f34517927224ec3518906874b22247d383a4839f145c0e790b6910b18c431783d49107144c4d248779282250c351890c90e70b941708180818f0c24063486d86260c5423a468d90da230434688be90db1a5c34888d890d7237446186a311b516462bb82470b2120b63a68ee50e9e0d7c09b8657093a10042c7482588f2193c7f745ef813a11fc21a8faf0e8e1d3476886651dca17ba405c8291e1a20ea382c4f9196d12262ba84888d6b0fa40d846a988f210a21e1c3bb0785197e26084791c35192669283bb011e34a403989d313a20fac045809315b231dc6a68d09116601942bb8407098211e42b18e1b089217047ec8d308c2f024c56046139dae0aaa305c6b50d05182605581208c0b254489489b28bff17fc442869d10e517fe34b86ad10ed17ee071817c8bdb012c29483d88407080c5f4809517e117ae15f886a8407080c5f6450b8aee0924412420397e226144c183eb17f217ac5508be704062f944668dc90a1621345fb8beb17f60954496420397f217ac5508be70aee01945f883eb00520eec4c2898304a62fcc10183c70e9e1d1c3a5835f0ed612245fd8271090e16ec2f1858f0c9e2ff2244c4090b82122483d42038bd62a845f9825317f22f9c2bb806517e20fac27684f517ee080c10e8bfb1f16170404d8bef0bf61da416e85ec8bf70eec6b485ed8eba2fd22f5c08b17e1168e6b89008840709c410185e1043a3c6c04182ab002a00746f645638b9e34cc77444878102010c153913b1dad10a60308d18884b20b402c87f287cf0e248c842d78c2e0b5a08bc1171e190bf630b830b05b103a6074909485e3195c50a42eb848a40f2113c8ad090e075c52386050bf6288433182270c2625da15bc3b50849089e0eb8a4b0cae075c5208a4b044e0adc21489d5058223cc2e9841d149e137447742df87c642f215ec0650af6103c3b241d783ae266a15cc575082e1d92145c21d0031075e0eb828b00e60ae430485fb0852143c4ed84ff07ce262c2f588ad04aa267c15e814b14b604a442242bd933e0b7c1758979020a03c440542b9890e22b2145c1d70c1218142fd860b05720adc19984290a1e276c27f828b0c2625e416088e513de0c7c4c5813b0cc621b452d428b83ae10a44ed824f09fe18242fd850f07760a2c53789ef0a160f741f183ed14a22994866910912ba0af4530841505e10a2e0eb88ad05160bf2214c42911590bf621489ef13b60aee124850a851715d44cf81d7115a0f741f183ed14a2299417e89db09fe0aec83a8a610516296a15dc1d713b613fc30485fb0a1e0eec4ae82bd082e0bc44f741d78576158c30485fb115a0b6c214850f0c26121c11382b713fa27344f5897107d613fc12782c11dc223c43a785d301161c3c4ff895503ae08143824563915a0b6c3098487085201942bb856313a225bc1f585a3130e277c09583bb0cae240c5ff45a392de274430285fb0c1604ec331886d13bd158e45682db0852121c2d185770052089c27f81bd0ac60fac33784572362174c12d8205224a0aaa2b1c8ad05b610a424385a307d6142e0de84ff0aee3b8453c8edf0e9e0d045b642bb85b622b42ba84090b82142c2148f8d090e184c2b185a3109a01941dd898712de0fac5ff82ba8b47091c12489d08ac7) (q (ReplayFast.packedGroup 6 0xe1a159c2bb1165004e0de82470aee018c38b80130e650636032818d056522b633085d311ad0bc612782f0913709c42db481f8cae3ca240cc4b9209e12d23abc42b12e11afe09a88ac8cd704d435f866a8cbf28c4010463f92e23e5418490f48c3f018c5da4581899e33da2abc2451e9514be017810882ff15dc122817e8933091c08443ff801a1c7c11d43638cae093c589841d17290c0608888da85b70f7c3e241d980220ffc82881d8856b10d424c427d863e02746ab422f9ee2043a0edc4790982126a0e5c76d05b90656863918a82fb1eac8a541778e163bac11c40dd844237f2051c17d02ee028c06e417fa2ee0c0206ec08b158600a404a8abf007e10141f283bd159203740bf8abb12e609544d9417f8052022c04a8abf00ea094c55e80650aee06540c482492316195c1018781027e13b4543843502fe1ad4566417f8bc20874156828b02fe0d8c46741958456050c30f8a8681bb022c56483e515a222dc56680dd032a142455d419581162b440148095157e094c0198195031209243958f7909da2b4c2f282b4832b08ac86d8a8721922b4a06ec08b1579028e0ed81cb02ee05f40ca80a31e36010c3e382710116025420283e5077a0b6c117823d04aa09f403285771b9214bc06e8ccd136232cc2f0918b040605cc0b88ccb0432197c15585d310a2249a06ec1bd00ca009c01f840507ca0ef436c82bb23621d3c3a389a71346081c106871d0ea61b1c06e82b28a5f332415d8cb884fb0f946468c9319161b6432b8747172a1d4c2dd8dd30a26224a117c1db039205dc0be81cb032a028c20283e505b61fec1f9850d045e37241238ccd09fe231a117c1c90a1a32346498c9709fe173c2b18921099a178c64e41db839605dc0be819501463c6c02187c704e209cc20283e5077a0b6c0ed80650aee08bc11e825304aa266463f8c790c9200a432b86b5089217848c5820302e605c42418c81043211e4260858105563e7c5b583051fa508be0be817707ca10140e581950146076c2bb80650f8e053c78d8015077a0b6c3fd806d07e6048c117827d0456050c101847f1e8e1d943a387031fb62df47748b7284fb05dc0be81cb032a028c16d87fb07e608bc1f2840503b609cc13e82490cae232c3308f510bc614bc449427d85b6192465e8cb31352121c2b185e3118908be16d87fb07ca10140ed85770f8e09c41398c7f137a3324678848700523ba42b186b50bc61d1c25f824919ee1d4c65c84c70de633bc221900910da38020edc2db18e626746468c9304a6121c49685e3192e32742668562814700fc20283e5077a326c0518c87004e18fc66840a3993615dc03289c9138e10141f283bd04a600cc6688cf50052076c660824901461ad410e8d0083b733d466880750456050c30f8b80814700a42bb8065007e0ef432b82490f0213b427d84ef1f1607a404081bb04b640c44c9871908fa11ec23f874b0eae1b2c2f88faf01461bca0e5c09500f632820bec08b02fa2b3a058c6c70162076a0bec9e504e605f40bb840507ca278c1388f1b00863264679881f19fe321410781bd004e01944e2803f077a333c28683f3146a3ecc0e588df11361d1c122822f1dee34f42ab87530d8e43fc40c88ed0de602c413e481f9e3600544e28043003a1f1c138840507ca0b6c1298487199e16ec2f180291a0a133420f87690ece1d243a983c71ba613b428981e90b720e3476b417d81162b3c4ef8027012a05dc1f282db13ca09cc65687fb0bc209c478d87c7047a095400d8015008632640478cf302fa279c667417d99e6023c4e282710bc209cc16d8cf9098205f40b8848304320aac428830f1a0a137c1b28653103d05f60be838d0b69279e4e2817302f2402410182190bde15441558b7f0e8e0c141878f37078927964f181951a05278e04a8cac93c315ec23f831f02220af24efc08b159e025416d8cad032a340c3fd8253190925ce4b98ac093672b0c55e8065048e04247718143040525ce56182bb157916de31785b68ff71784841892c8c7f091c03282bb02123304101825502863b8a312c4a50de515b61228300890f094c1388486856b18dc10e81e90ada13a444c42b3837a091c2bb904d231d05de1598cdb02ee0ad463d42b385663312302c6570b261e847a442b381162b1466e8605056605dc63d82db07d626cc4968c8f04aa0aec65a46058566337c0ca808b158905de0198cc507d626cc16d860519b60acc1298cdd1dd2173c3a7874b06be1dac0458ac5032a335c66f8c8f05ba142c3e38f1b04e6336465a817902ee00748048ed722d1157e23b855f08e918164d982db0566094c0458ac5032a24b466f42b3812a328a0cac09b0566323c2bd819519b6171c6628f1f19b90ad66478dc919b9065604d8cc50566026c01483eb032a094c15a8c7a832b065404d8cdd0e560e9c2768c7b043a3e2c04042b3813610246628c8f07d615ec31241958566026c647857b00ca01bc3028271224209b41348cc5077600a41f58625032a31ec66e85c10e561ad466b865f09da336c7bc8cd90516338482482410f2d18963128c7b048e3372312c3bb00ca01d466e824919ae32d479a814316ea187e5ff82028c2f08747c542b5909a3372159c09b047a094c63d819599ba2134662418d85660ad436341898116185a0bfc62302fd061e0c38195031a06243fd455f8c3e) (ReplayFast.packedGroup 6 0x1a5c484863709ba375c03d8a0d0daa051407f8423043e06cc13d896f0741108e34b83dd1eaa10fc31b8b011be2195c6eb80291a3613941eac975040a24346b743398b421d1a191c4790591051e07f814703710b262d08d6e850b44a451e425d89fe471481f424d8aea2732105c98713c500260048801001226520f7c3dd05b9002604a80091cc2097410589831f1a30fc13a8073049a04bc6c6819503de419c3cc825b029e3a4a105c25d001239843a08d370416260c104824b08f239ac6c682851caa419c02380e31ffe39a42eb8ff108261f7c19c42859f1a30fc0318a41148a103414281951cd201cc4bf814907650a1623c83bd081a24e482a425d8012423a074c47701d211d2105c2230a1a082a004c07b110201ec50e874100f60eec142800916862bcc032824309c62cf412e8b3712ba11e449c821f05922d0212ec57700ca00a423c83bb081a0f8c87f8d110e8e1d541e28faf0de610ac1918a9280131d0403d83bb0012279a10fc52109d60fc448486370d4e0f542f6856b043e141c3384009882a018423c85770486344412e86e50dba264c38e80090f7601e418d814f02ae21d409d811c871b0d3c3bd8fae850b01ec1428b4315be00a410484ff071a2bcc49c890c871b2b7c10482230a1a2cf42e888a8850b1d0420a847913ca279c27f802f07760a12074c42301d1082e7328d370ba2082a0d9c6c31ece0e340d9496b9dca076a4a7c3bd239124fe16e8e3303b505f62098b7902f90d9e6a482c11795082e27b820a866b0d9c19a428580ca15dc14286e48ce31374442860d0ce21a4249cc64b0cae3db41d6807291ff16cc1c48efe8ce30e8433886c287d3007c1f447418e8223fc04580de923b10d44168fae922706c457b490f87e23d520fecfb703fa1102484c3f101f6114c7d449078c963db247fc0950e83398c03d874091fb02ec806849c91eb13d42e888fd11d71e8c3a58ee8911b18bc315856a90ff009c000487b85d2222215ac129056a40347df487787e2429a424c08b157d20ee0458ac2809f1c64027919c8b3b06f4122857b132626bc2ce89e080030b04122848113620c7c0958f3d0e02000437e47419be6022459d46ad813a258234ecebf17ba31a41f585ee8d2b022c56d4379882e06f42bd8265048a264a08ac11506f21a54356869d129d1a561bc811512261a54487445987e2116434843d5889a0f52355c91911fe1a6c48e43d1a2520f420e7c40f039d109e03186aa87d3005c21342f58bca0fa2174c2e905e9158e1f685628e73170439c46ab87762ffa353c3f112d5152634585488d4b091c59042b980c20ae229bc3ed17610bd617982f489c314dc270469f848e2232269c4d914b1133e0518cd488ab13645134427884e03a607484548197032c26784d31e623392264c8850d21032e26480cb19d9134e26584c319c5133e26984cf098e33ba34bd1431bad1a467fb903705ed18c660c8db1173a17bc6c84335866a01ca2c0c0172309153e525807287073fec1c187408a2f145c2a7893f0d56242a2a7c6a70d4a1a7c48443d987b611741ec4547806a02947c88ba8842f21dc10b893f0d22242222cc63122390e3e02384590d0d03d682780f5096622fa1c4c38d071216d21a1c1a505590d061a18849068220ea137c26f02d60e3a2a1c67309b61b0a1bcc1151df224e434b8906868f150c1a3854f06f10d1e43f854710f50cde19b9091068e23ac19e88f4866f0e4419b9090899313242c04a4b87d60fbc7104977812a25da22cc45907b5263e04a898e949304cc5104a47812a022c56b4a3b808e1a1c22e83da8cff05ac33f84ba80031c3c7ba80008e0b04dc5094177805e06f4382831f02ed28e60a78f768a033ffc0248500946b04dc70a4a0988fe04bc50445019fee086431e8500846704bc18f82328bf717ec03f4a2d94620f6a510cf7b0ef60ad2472c43511c928764f78efa943309bc1ce82a8942f130c23c8a13886a00b46904957841e255a507c1571fb527e64fc8b029413194c44e85d9899a176420f4a05837a1b424f5c027058227aa500c091158d27fe04a8a8c93d704dc21a89ea8d9b019436649fd885634824fccaa716122a342f78b008d9b00ac0de831f048a26c404e86cc85b70f7c0ef82db075a133447449f3810e32424f7c089010e32924f5cfaf12b21d3c02c909a93cf02246b74881910237c24f2c0891a35251e0aa89468273029409c8fe489e705ac7ad42b189e60ac241ac08716ed20ce30185f50881150e41988310a8620d2108c2111bea083c68d49e39ff61b0a42fc1b507ce06e23c9c0ff0f2514ce6ee807b16190b36166814720fd07ee0fd85328bff17fc42f47258cf21c92239c4d7212e11cc31d900886eb11fc1ba49e18eaa42f237cc12908fe1be24efc4dd1c591e3e1cf878e93930ed426e8a0a938f178413885b71fb1166e1de859a864703fc191459b8d921d4c2cd49c5827601d24decc39183e0aec62442b385662bda4d9c4fd0e3e0af2366c6cd080243624d8c12b013a018c0de831f0d961bf479e49a99572353463549a78bde44940ef49a39f5e2d724cec13b1ec12666286908c85670acc571497395c22c6c57a82bb165524ae7128d9723163122493cb2315d20aec57e49219ce6356c72282bb1b6d237e09789e091b713b446bc2bf0515231e7fd85b8918b050c495473389ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c34772876f15de009c04581bd05d60c6c4798b2d03b60b7419f81d580ba075208cc13b138a0ea486b8255002e0464869811f063606ac045895b15b62bbc0de8dc9048e2cbc37a82191dd60ab43cf85e519622cd220cc2850812106441d80930406323421d8cb30c0a333a21dc0a30f32053c101822b16e63f6c38087b10a9210ec6674549808e114c22785fa883343ac41d84190a92024c0518c8d1966419c0de824705e2096c7a090308a9310642e0809318f2028c6468cb300ea011c32b850b024643743d2896b199510662e0840904aa050c03a806d002a020412d84190126028c6468dc9048e333444187b28833024c63c42858daa0a142c186d5050a06ac48b84190daa0a14045854892572444489c3f11109243e09d81611e4a0474498863f9ff63b622a4c1c912561524596840712722c9c1de803f0c7e2aac489822b1522098c577463f87ca0ef423c84c1080e256c4988b1515de195c03285770b423e7c22587750856174c0ed890f026e18fc548493992b62442498c13b0bc20ea412a82ad1432286a2a4d109164e0ef420283e50bc21524555847f00c62dc459a84cd0ba6386c2bb8aee8a9304ec82b8161166a046c26c84cd0ba6005c86b854892572cbc6e48aee922f1b54142883a9223178434ac5210a03394c28045cb863e28aa20cc6d5050a20ec14281ab050a1a540458adb15562bbc13a891508fe15dc58a891312220c7c12484191456172a489cb150c0a2bba41dc09310751a564e2869490372c54302c24903290a1648b8f8d050a28a48588e3b1cbe00541de840521ae244a142cf8d050a24c4302881b080a0f9473d87c71e3609c413981a9149a311c73a8685002a00747ec84c1075e435c1f98e790556023c08183151412437c074460592623e344958f1b04e2005486b8939077a10143028fd90bc216da302c94b1af6364c6c88c130cae093c09784c10c09252e6e48c452316388249ccd8b1cb230f470c8247080e0652495ce5f1b2e39dc62483bd007e24ac131822b178924c67c683cb0fce419c3cc8d971cee312412d814f1036091c8c781950e36389437f822b1fb62f12142c285122f024c48b49298fce419c10991d30a223bbc0f4491799a21f9c05142859f1a0a141de840507ca245c4eb8d411a1630047ec8a2900ca11fc69f84491a7615dc2e78928922f3e3413a82530e66244e4958e7a8e6730c41389092850b0a146a087e71a690a161428f8d04ea094c40d8c311cbe38946cb8c492162092473b819482431d742278a07003612f439981208367137431b80ff0365243e17a8b349213192c17a490780fa2722302c3ef0b9e1812471c44f23e122a60179004831f0274016847f025228847bd8077031e3bf244ec657080313fc81f837f0e9e10048af48818d16177c004437fa0e640fa1bdc37b06fe41aa10fc21f089521d6202908490e3102458848498ac22c6a420cfaf0f6a142a400ca8f15362a148c58a8a8f43244c57146b98d6e1ae2283c47f0a0d181630287a10802227420f45498d161524330893a87bf10141ef8d330db11fa685a8f7a8f7712fc0a7872c8e832eb4286894a85231984148865c8d4f13d447242db85b627e234bc575084d17b62f68ab68ce313d42ba83c28bdb2a742f78b228baf2acc54c85ef03be0eb458f45d19f822b922b5c47f18510976017825c8a7311e41bc4533916638947228e311776130423c83df1425141e18f88e289d71b8c84544af8a3e1a1a004c009028e262a1d0c20f0aa5087e2bb8d6c828f051c004821f074201ec211c09319410f5603785cf04c2441c29943a18012051c10f83238126212210fcdd700f628720a3c741001223a40a38dd907aa087a0a3c741001223a40a384dd043e101c36a847909820c8c0a483ad16320e84211839b07663e344bf8c21181e468403187e91c35108e26e83ad1632052436a83dd07de37742d38f6d0c8627641cd879907661a121d0c3ad0292087c260847909ba101c03d83eb04ea06d4523814f1dc21d1c3a5875f0ed612bc16e86670b9e169c4c7432389822c04191839b1f1a1e64610814f025e0dd43be87750e3a3b444c08d6c86472c0432b84c108f2101c474807b07d60e3404589ff0052158c85d898f0856243a0a3c21f07d213741d083ad1632052410f86d509820c8c1cd83b3028e3e344bf8ba518420984096887086470e8413a83bb043e130423c83a1075a052416484dd080e0c8c2d38667036a053c25787830e9234447708d068743087c1d083e99bb20f5603d884087430e84580821f0592101c1ea8dd5077a0e6c7c68c21231635b21eacb01043e130423c840700f60e3458086570066022c54680290ac6051407f90bb131e10ac83283e9019d0e86580821f05920e846ec807b148e2c0415d808b15d90e8620383a11a2e093c1cd8f8d184206546b643a1898211e4164807b071a291c32b802f06c642ec097842b01162a344cb8aa686470fcc2868bad122d0b2605c8930843f375c03d821f075a09d419183dd0d2e241c16443239a362c1c20a83bb1dc21d1c1918df085930eb47b686371bae00a468d83d50c31087e2118b011bae01ec583841500520eec6f884790742087c5d3834f05921dd2211cdd700f600a44be8df107432c045838415077611e41c68ba7028a00c407f806d047a35bc0ca85a118461d1c29c8970843f) (ReplayFast.packedGroup 6 0x247411e9145031103261f584890b8203244e282750b362a1455490c9086a3ebc4168ab909ea0ed47dc8ab28b3715d420483eb0776109c4004489953643245ab89a7076a136c1a98ab48193032409d816111e6046c00b90d70c7d03261f584090aea17041e183bb150a2a8c86484351f5e13fc426851909b22ae43a787470e961fa411e8aa9076a0d7c3b5864b029206e420f848906e2032424987d88787018c23f8427078613fc544442388120fac1dd822b08462b3c5608519157601d4091813f040611fc8628abc8847102446489151f0e08f419fc33f074e046608c8aa287df22cc54b85ef15610d4e09d8e34843f24541158926809f003c027821e842b08540e1404f87de022c5a4804f168a2d1c01483eb08463ba427a882f0ac62b843a787470e9a12fc48a89c504ea01d41af8ed10cca2a545578b1b02462ebc04e8353068a212405a810b076a28e2027c08b168e022c01483eb0776108c570803304a6245410e89c504ea01d454a8aaf1636048c031809d15ea092418f872b09da0a2c0f482bf03761bd402783f4884721341238af487df102c2048b4886ab0ed44e484dd01fe0d521eac57b08fe04bc18f86ef1f9d0d560b381b6839711e420487751dca166c0e5427f8f7a09fa162c7a30e963eba009c35503b9003e009800f1bb100ae03081bd048e3d2c0158fec850f091c1248648850b18dc1434013801e1b5400982c51ce20f5472b828517820ef42028f1b012600546c78cc91f1a28a486b8c411cda38741f2c12b23910f5672b828507ca1f1c0498d8f0456332470e8f8d138e24546208f0d07e61434447831f11f10b266ce8d471b923a32162c00f00261f9c1424013801e1b5416282c91ce239cc72b91111b1e0ef404d8f8d1882004c69c807504ea048c70e90c509023534736401381363e34620803f07ca0ef42e085751b1e009c00987550ed21bcc20f8443097e0f545e086cd013a387425481490752120471c8e6c87ab3e346208d8f00ca08ac70e84fd0e3a1b9424087a71cd90e6e5e48b65129e2f5a178c2c1037a027418f86f50e323dd438690d101690b26162800f1ce2363c739906704b60b2469c82f101263322178c0750246094c6c787991f1a42c448a8275188239b45e08e1d022e0274124831f0fc22582164c5c10812091c3d98dc90a26269473742c5801e0a160458b2a843f024c0458ac8828f0ed42f28047216226dc03e86391ecd003e007814707360b246ea8ddf077a101404980a31f1a3084031847f043e433c6b6825b0aee18143b28b010e3e09d48c78d16843f3e3461080631bbe376c2c1821e83ff30ec1784147801e0e6c0a3828503fe376a142d1071bba0fbc6ef83d505ba1da43b387770ebe108c23c84c1080e377c1ea8a030daa3e344bf889f184206ac1ba8ba5058a2c02130c12908fe092414241478736003c0a381ffa162108a0a3c4231bb611e42608de1008e1b547c690670f32038c610816304c2377c0d58575174a1ebc0a2866911d2051c1d985e903fe26921cdc00f073506ae20381aa8b2704d409782028b0716ec2e980088a9f16ec004453d881621c221dd00f0ee90a9612d82a480ab38f402a44218aea099412381bd1326002c210441998da37040ea8448867f023c5738ab503aa2bea178cf8f1ff611520d4c1a915450bae863887e81df040c0774287889e135c23742858b96207a0f7cd130c0a34c20d4cadd080a046656c819515a9014e2a490a6801f0a1436a841900a63e3408c800f182635ec0d48d94835713043cc814f1fb61e2c37f84430eda07bc85341a9835235346c841a98cae15d4097806308120a1c0ed83bd0eea362c3978f46801f014c08c8409001e06a40d5808f1a7e075623f857b00ca13f4122871d218e1b920d5cf8d188d06a612981a9149a44ec43d83af2159003e2bd806500a604647c684090b8207540078123035611fc302812d144634941758bb3037a091c12d826904da00c44c980f700da0a5c14987d100b21f7a0d5c57b00ca300461782f10f3e3bac8c7825b20ce433c61e90ff1885003e03281ab08fe181469281bd048e0bac12d918f13261c6c1de800f0dfe19b470c42eba0ce433c70c853d11660ef422541d58b8215ec032805302323e342048075024606ac23f86051a9a22cc2608051008e386429e83bd1c350146260847f00ea048c204807f0f5e053c0d286691e8e01443b38fb90a9e0b720d5cc2f0cae142c3d28ee503b6353462141199f1a435c12a8275029208ac00a802300fa38ec08c8c1313da36546c8847f10f615d42e084c10f5e19a41d98d98823301fc0a78e3b00fa0ea4204857b0232311c0d48a4d178639d4156887b025a13041108f471cf21d9c1f7911a823315ec040825b0812170408c833f037a091c8c787190e3a3bac386876f0f3e164c325849306e2107c15f81d4823317042bd808104b638ec20481ab08fe0bac0de824702310bae23f8e3b00fa275c69d887b09821ebc33483b31a8506ae6008c43037a091c23c81198fa6264a029c1ab00a60464204808b15de206c55540538232095413a8149045606ac0458aab15b62a441758aef011617042ba84091b92091c59788470fa6179430f8263166a1da4029905a867f30040968b8685d72aac0968a90823304640d5813b138a17040458adb162a195c12782f10f3e1e8c3d2835f1dd6)) (q (ReplayFast.packedGroup 6 0x305c8d98b9a843f0fac1dd821f08ae35543248c0507ca2e3215bc3eb077608ac07b88c9122a051411e821f03720e9c03284bf1aaa30142408738819303243f38a29014503260648d4d0145087e68785191afd032602390b120ce1e6486e825b029e032410f8d0307d6080c7b983bb08122dfc159c2030456023c491830319322c741ea421f819242c467940c9a162011c86e82030f32053c833825b07d60acc15b821f193608ac66080c923d2181215bd0b1008e4374101847f00c6419c12d83bb081215d42e091d51ead0ace833825b21620fac649845718fe00cc1299103125106b60239129006204640d69100852b0fc44b6426f85c60fc431e854b0ae6188427242619f1a01d448a827502463af47628db518be023c3568bd8847f3e344648ebd1b6a317c6ac823d0af61204534421f84063dcc5c041f58aee09820d8c0470f3215242fd83d707b613a47ea41ad808e00c409f80a505a23c44518838e8233011c3cc85fb01ce28b47ea40fb9726115c5d140db937a3032064c1290b263302027c00f07d61b540278093011603245a38acf01b62d441e18a9b1f5e1d2c3b580fb169e130423c88e70f8a23743828b57156a048c04783b5138a09540fa40fb81f6023c86b83a9002e077c61d8ab481f73ebc3a68ee5086a04dc2f788f1156a415c5ab40db8116024c567896907d603ec5a78407098211e406d8a9b0f8a1c1455a8931011d036e2f08acf015e00c411588c9122a051411e81ad15f60194047896712c600a41f58ab5070604bc18f8d2110a6215c1808433085a11ac22e84690afe15f43fa885510b617c437b80da81f717840458093159e0fac4878ab501f6087c54d40fb956a08ac0a2808f025e2bec1c1831f10b2136420e88568193022c04983eb019203ec08c80a3159a173c27a8ee90e9e1d2c1af876b05ba2b2c0d788e315a506be2e7864f0bb20fe42c7411981f6032404583eb077604640d8833f036200a41f588af078e1d3477281af04aa05241d48423086a07d411f8407098220942b18b52847f1e845a641f58bc638a41d9860a835f0fac01488af078e1d1c1dd82b3080e130423c81ae836300a41f583bb0456245445782b3078e101c26084790e8e06be2b185a115f1046607d80c901160fac2508119035e094c4e2827500ea13640d484f31e461f94330836b099a174c48d893b07e6113c50384b502ca06942d78ed7054506be1f581af04aa435c0a483a9002e108c61d81df15662a940d88aa2835f06bc09d88f302c218fa0d7c3eb005222bc1e3874f06be143425084d9035e0adc2eb81a90c96173c5c141af8fca19841b584cd126906a62f183b50a86254c7148a19055218ec0fa84d31c0d0466045822b119224540a288af0a1a136407f89df03721f94330829f0e82107449a40fb8192022c04983eb077606a407d8acb12a2028c55e80650aee112c2e9881315a503ee0d480c901160fac08c80fb138a09d40d740fb8bc2022c1f580fb04aa05241d4842303be0aa47d7825b21061d3c498871d154a463c55140fb811600a41f581af02760acc260847901f61f9485d843515122a3c15d8a8a81f717841da89df12a60ecc26e80fb1c8e08647038f7e835f0eec1f78407098220043e2838d155104662f083eb006208ac4648915028a08f41598407098211e408c81ada1a6385c7fd85b1117e1484518804d1e21046601483eb077603fc4ef87e5217610ac067801b01323ffc14a803f02320f7c2548afe8353032404981af0126022c0d484a10bc20fac487823f04a609d403a821d1c520ab41b587e50cc206b441e423f921e024c04581a907d608fc12a81490752108c0ef8aa51dc62a8a11fc4a10bc2022c1f584d916e20dac3f28894835306a40d7d109014506a611585e107d63e1c4648915028a08f41c1826f047e0a54202803f035e144c7d887550e921b640d441afa10606bc2d940c98116024c01483eb159212240a48b1b0192094c57a857704921ad45a285e1043a38a45a588491159122603a80c88787232448a823d15ce3b9c29b436b9352269c54f433f938a09d403a83ef0246101c26084791426200214acadd15e20aec58b423f8bc2420c2908f1d035f16c4135829501ee06e425881ae843f1f1426689a681932b8457a897304aa08fa027c00f07d6013c049808b01922b445aa821f04aa052413a8ae91dc62bf210fcb55043e2a742f68b23138a2ba409b83628193022c04983eb01920cfc1b58a8715963ebc3a38b5915790dae049808b01920cfc1f5836b138a09d403a83ef0246130423c8a131536166c542436b87d60dac09d83c3169e2a6c7d7874716b22bea1e1c3eb0b820f0c12a84231f5e1d2c3b582dd15c63b8c57b442395123b8c54543c38b820fac1e18faf0e961dac16e8ae30a3222ca1e1ca8f0a322a221b5c40906d62d3c5588697152d0dae260836b15361f1455a436b881215d42e082dd07861da481a8a84867f0fac115833f159e2b2c56085c10cae146449f87c115750cfe20483eb0776232448a8145047a0cfc0528e17070a0c6c1b58b4f15ce2bec23c80650af6417a1b5c02907d617047bc83a7123e0bd4575433f88120cfa0c4d0c9134d0326049808b0846102401483eb01922b3c54380a30aea17048648faf084e2b4c3a782030f62113c1b586670b4a144c2d483db07e2005456684f5105e) (ReplayFast.packedGroup 6 0x40e45982bb1ac6271c22440518126028c7c6803d07d6014420384c10ac6040c12c87c7138e053c5cf8f731835040e7c6822b122a04244e38c1b0892040c6c141098312307a028cf8d007a0fac60c8dbf1b3e27dc3e38273138e41bc202897f029e36ec1d78f730ac62e7425f81450f9d00f61f583bb081215d42e0803d00ca14242258051021209d445986050a160b145b34109971e109c6034051845624541438194807b00a42e085750b320fac0a388c9122a051411e8f79074e247c68a83b50bca06ca000c0930076028c7c680c900520eec01e80511b6a3af47628f1b04e6271c62f8a7d002a3b0c86b808f02122f640008d5902cf094c3ed41099192245411e8d5901f706f429b40518126032401d80a3007a3e3401483bb0b32098475e8db500a2317c2bd80651d7a102424087651d1e35645ec803f013a2812028cf8d0456317c7478d59011e12044d9403d9f1a00f4028840701f601942bb810902ce01d4129827502461ccc2998c6104920c7c240830082cf15dc2038f8d00520fac0b38f1b138e00541648bad21ae0f1c14387470d6a111462e416780ca00a41dd8e9118c2356c01f8498821315dc0328f8d00520fac1dd822b1192245411e89210d6a3c6c4e3803718ba042422440fb807a01442038db713ea3c6c13989c720de25fc00a801d07e636cc2b184bf098e36e47d3863b01d1014675f8db11e36271c2bb80151d76435c2e78f1f049222ca01ecf8d00520fac1dd8599081200f402880fb02ce00cc03a825304ea048c0d581ad1322313461988b704923174395821d09da3e2c0e18019010201fc34282d7060a1e5c87986610d1a318a0d6c0650aea102424090c50f2a1ce46888e2b094a1d5437941ab87362eda0b3c50900ca17042ba84090b320fac1dd8b8d1a8e301422288b7090202743b384490e7226bc15e88ef097e1d543818d5d0de60ed42f289c9094a059c3e18ffc81f715d420483eb0776367460b82b700c6120403a8739129a048c3aa86250605014601e802907d60eec6d88c5b17ae3a2c032809d007e22dc75d85091aaa00cc1298275043a22cc124831f0e5607341fa403d8aea0fac11588c9122a051411e83a71aaa351c6028d29088a1e7c07f8b6f13be357201dc0930fce00ec01e8d0307d6032401e8cf3193201941dd84090af6014467c84c108f22d642258d690e8e171c3c18faf0e7a2df2028c799029e419c12d81ad05060aca01ed06704b61f9c064802907d60eec01e8051193633ec032857708ae101c23c844b190e168403a87470eea048c1e3858903b50146833825b0fce0fac1dd85750b82014403284570896320401980750362050c09f88b310822dea028c4090b820fac64a84c108f20b742b18767052a325a01ed06704b6011c071879922521f9c06483eb224e33d4649845718fe00cc03a82530362050c0b68cb91dae0924193403b8f32053c3f3809301920fac7c68051007600f46e180fb10d631ba07dcf8d0f32053c833825b0fce08ac46489151ad631bc047823d037a08ca01ec03b07d60eec204803d00ca15ec07d84c108f22d642258d690e8e171c3c18faf113e06ac1f88bde83573e341158915011e0fc420c40fb8f323e340a780f701f5058e7b98c6681f7319c7b98bda81ef3e3411589151ac2319c0ea808e807b3e343cc814f07d636f4260847901ee2e8448a803c81ef3dcc60e403d936e0ebc7c6906704d2011c07191290fce00a41f5822b01ee23240a28c1d011e06e414b8293025e348421580d107b209bc877888b068e370201dc7e71d8a00a46da806507761f9c1309127136e0be43cc8f8d029e419c12d83eb047e15ec75e8a7b18be35645ec848101b206f404e84030eca1d1c36886ff078a0f1c01e803b0226184421882b080a31e640b18f8d20ce096c02380e322521f9c04980c907d60eec10f805103560964032857701f601d412982751dae0d0c2dd844b0d3a22ca07dc25908ae03ec6b181ef181909666df8ba3183e07be0968a17134d06ae115891501b6062422b8d63080e07ba0c4cd871a26040e097836280a3087c4db8f8d20ce096c02380e322521f9c1f583bb0aea170412c8051029209d40a3806508ae112c497810320b1051e1dd814705ba112c3b480630e92268a0a3cb9d03123062028d12920ce011c0718f8d136e087c12c85c10aea10243f3802907d60eec0d5807521960144032844b11660924302882f1ef231ac0a38c6480a301d409185c10aea3e3419f88b300a2304219fc657127e18c20d5c5c10aea1024833825b07d60eec0d5806508ae0a1c22581958c92065460341ab8b820cfc4598b970356304219fc3eb0a3218c41c68b8484b300a42e083af07d6232448a823d052e0a4c137891e843f3e343cc814f20ce096c3f383eb0776449c10f8ebf1b6e3184032857708ae12046ad84030eca01d413a86ff0e3e048c4c08e44843f3e34833826904b6011c071912907d60eec2ba85c1043e052413a82b708ae355460282590a2628ec1d242b78aea0eec6d88d0f182e03644d0421fa252011c071906704d23e344db83af056e15d43f391270f32058c0a7825b0776087c019807504a63b5c091830300ca0c9c12488b318661e545db43278b8215d401483eb077620bc39584ed03d206ec81889930e3a1c5c3b787ab083e0c9c39885130946269475d43039b62))) (q (q (ReplayFast.packedGroup 6 0x41b346f380022872377c00113c9084600082108dcb00044f746e18002443a36cc00113e51b4600088348d730004500425f8002097a35ac00113a11a76000890283f300040fc46978002221a348c001210d1a160008f388ce300047c9466d800229c2332c0011d6919260008eb08c7f0004532463980022632318c00114d518960008a5e80e70004039462180022982308c00114a5182e0008cea8be300044bc45ed800229b22f4c0011369176600089b88baf00045e745d3800229da2e7c00114e5172e0008a628b9300044dd45c78002257a26ac00109a917060008eae8b6300046a745af80023a122d2c0011b5516760008ea88b37000475b4593800233a22c1c00117a115fe0008dd68afb00046fc456d800237c22b1c0011d41155e0008a5a8aab000474f454b80023a922a1c0011d3914f60008eac8a6700046724519800228fa284c001148513a60008e6689cb000472a44e180023982269c0011cc513360008e6a898f000473244c18002331a258c001165112960008bbe89470004520449980022912247c001173112260008bcc88d300045e9444b80022f2a222c00117a910ce000897a886300045bb442d80022e9a211c0011cd1107e0008eaa883b0004751441b80023ae220cc0011be5102e0008ca4881300046294407800233b2202c00119c50fe600089f087ef000461f43f580022d8a1f7c00118290fae0008aac87d3000462a43e78002315a1f2c00118050f7e0008c5087af000462743d5800231621e3c00118950f0e0008c22874f00046fa439b80023a9a1c7c00119cd0e0e0008eb286d700045334363800235ba1b0c0011b490d560008d9a868f00046c6433f8002369a194c0011b510c9e0008dae86470004648430380022bca180c0011b590be60008e8685e3000474042dd80022f1a16dc0011a890b5e0008e828593000473f42c58002379215bc00114a90ace0008e888563000469b42958002352a149c0011a350a0e0008d5284df000463e42618002343212cc0011a9108fe0008b8a846700046a8421f800227720f7c0011525076e0008b40839b000456341cb80022cea0e1c001167906ce0008ade835f000459c41ad800225720d5c001166d069e0008b3e832b00045a1418f80022c1a0c4c02505e1013e1da804e82ef0954706400f8902003a0b3c4791491058e1278435026e22720a3c435031d0426124887882071c442c84071863e09242bb87170df601c411b40958aae106c2b64001812a000207bc555134903d6778804b002a006c4428dcb02820ca4433869081bf178474a40db883613fc2b640c98dc21cc205ecb590eea4542059c24f1a39028e2bb85a11e05024e1278b94809f38a44ef8b1905520f9c0da400f82ae02ca000c001001e013c03d8322811700c409f80bd00d9013e027800107d1013e000800f07d60eec049808b00f6013c4c580df0b0611e416e87691a222bb2049c001001e0fac045807b13161364049897710ea028c4c480c9151a3ebc3a387530de6110c5c882db154d032626c8001001e00a41f58031028a3e1c07f882300da06e4553816b08fe03244748361099a193c068842b217503260b584d90002003c1f586d50a760ecc82c80f516021ae42ef8657025e0fcc43440a380520fac2ba80a3151a3ebc2138747154e1d4c37984431721028e2e08575077600c40a28f8700da2a9c11e806308fe468c70d879f0e8e285424783c48127136403d83eb089e024c884898f1dd213d43a7874b06be1dac0d7853b11d1024e045807b13962a9c23f806307d61b544c4853d0aea17042138671151a263c028c9131421013e205840701bd00f618f824907ed00ee107824502ed000600783eb0daa013c04980c90076028c7c68001007a014406d80f70206130423c81090f8e3c6c4e3801507e6435c0478f0d0e0a2da44ea831f10a6069c47b4109898231bc1f587c517c1040e7c68ec70f8e2f6c0a7816281ef036c7c683eb0456232448a8145047a040c07b8c6f1816271c0de853718d903de047802907d60c7c09785510e8e1d9c3ba83c705ba38542dd8109138e0e0c07b41099e423b2c1aa8ec8820708ac04781451f1a3b1c63387c7138e0c7c0978f0d01ef0fcc42940db9f1a00a41f58dc30f8e3c6c13989fb183a36f40a7801b002a1a1423f84c10e5a435c5d0808f028a0b4409789fc80a3024c0518f8d00520fac1dd859908120144032857b01b603dc23c8b59089641a46b487470b7617242e3871d0eaa0f141e38faf0866040c047810904a62f8c7cb8bde821310240848b5b0b3a2d82084c40903aa0f545c484e11ba5040e04980a321ae2f8c5ef8015120d03de633857b084e2f6a06dc0510af6019420485991f1a0fac1dd822b1192245407b808f047a112c2dd85c90b8e10641aa8e9b11be31c2028cf8d183a0fac6de805109821f145d040519f1a08ac0a28da1183a023c031812f01fe072c4ef8e151b8900f604980a31f1a00a41f583bb007a0144032857701b6040c20384c108f2112c2b185a10e8e1dd41e38faf1dc216240ed812300ea11244e38b928207036c2bb8f8d007a00a41f581031e3609cc4e3801521ae22cc12482bb0d6a112453f816682071774634842717b9036e2bb8f8d007a00a41f583bb0456232448a823d0d6a040c20384790b421d1c1e38ee1175a19244e3918b01b5) (ReplayFast.packedGroup 6 0xb5c368430b907a0f1216bc339009e13ec16b844f107e140426c89cb0cfe0c2c2ab80890a760f0c23f812d1ee61a9c0a7864f072623a229dc585134e136429d83d48aaf3ebc3a68ee5086a102423f812d1ee612740a7864f07260e0a185c9cb09b2113c1ee83ed110a3bc431f84091f4e3fdc23f812d08e211d443687590c760c2c1c18ff90c9e2eb44724501889e216c0438557071d0b5e027833909f614fc2c384d90a020b5c04482c509e60f1c2c289a689e7058409d835309e612e447983a90cf20cba280cfaf0e8e1d4c604844301122e4428083431f5e1d1c3a98585134e17441ea458589ea3ebc3a7835f0c9e17342c78597123a1614039812d04ea177a280cfaf0e9a3b9421a8409074e11fc28045879f5e1d1c3a98087099e0e3c60484430aaf3ebc3a7835f09ea47c4203858f0aee0c8a27dc02909de155c2aa80891dd213d41f6856d0e9e1c3c1b087a104b2094c13a80730352211a277c08708090db60b7836c818b13ec27780c486730ce402786e52212136437b834301120b12290c64f05650dfe2bb8243100e1ee21a1c3bb08220f8c7d787470ea630242218b9101120f0c23f85a106c50ce619c804f06860a040eb890f086a44245b884d91e460a9c29083c705660b6c23f812d0c9e0dfa290c28107c63ebc3a785df08fb17bc0ef83a900e50d0e8848859086a17841f180871f5e1d1c3a687490ea63b946048443064615dc8f884070c9e0d0c3e2826e86870f8c03a87cf024612fc24f43398502075c02783bb0072189488482c908220f8c04384050a420f5c15382590a5e0d82153c4d90bc2094c10e807522460a9c1a1836d1c0d031624f849d09aa11f423d80c4809f0eec02784890896105423c83390bae3ba43a385a1091d0ce6027848908960ce4256c08908590ce60438431082a00e408683f502ae0ce424783bb0a5e181439c823e867311e42f8843307ba0f8c16e8fd1102621ac22184450f06130c256410d8be224ac40089c505ba01cc11f83e30576123a027c7bd009e150c086876b07363ba427a83ed0e9e0d7c387833907be1b8409689a70c9e1a9a19cc9c5052a1efc19f410d8a861dac21a810d13a63ebc3a68ee506720f7c3708501825a3e0c4d3433990022714039813d82c60a52086c6211255013e04487bd03ae1404027856d074e20ec1b1404f882a0eec0868ee909ea0fb43a787470e9a0d7c3878ee5067210d423c838d0fa220942d08073027a0f540a4804e827b04f4193804f84aa178c26e804e8673003c4e282590f7e0d82086c4150776155423c83390812027409681572366161c0864339877627145d68f7b06720ca2280c7bd03ae10541dd80610a0215b4440843508f223a432784c31f3e15dc1b14501882a0eec28087d3001e11e47d787470b420fbc3e8c1571ee5003e1eb8361001e1f4439c47d38a420e3440080728a43271440087d300e514062f083dd07c6213429088850a01003e20a83d706c2003c12c484d882a0eec1648853109a0f1a429c9c51002214c16d47bd90d202243de887110b521d629088850bc21402438c1d70f7a0f8c42c892b010e102a3dec4150776021c20284791f5e1ef43a3486b88661d2477489110bad21a6043853290b70fb4043838e90b3021c267485787ea123c297823e90ab13448f2485382c601ca426c12d02ae46cc2c38fda906b195c3028835138a0fda41ac83505611fa627687e89093095c462484786c2152c3d7c5770f5d21062bb82490f011c461cd855519860e3a0a8c1510e2120f63bd9028907715dc1dd84f51ef61d3c3a3835f0d523bb420c481b883a11a4039816304651966044857c8a0b141432c47c190360f922efc3c307ca1f041f742778bbe19cc7ae82771e9d20e60b1848e906b129426387df02fd20b62dd85d50011206e1eb840907de195c39948079e8246e2402c6510cae152a400c13b0502089c2f082550752286415690d3210608623fac08906c51f7e5d687de8fc32eb426387df89ee0ac23ecc4d3068e0fdc20a86048fa713841b082bb04b117e62fc8c248fa30c7c2408249082a02740958789218a1c040088b6c8f9f10443978fa305bd1f161238a788f87104430247c189fe1c3c1af8457048e20e415d859104b6081403985bb07520aaa2c7c64f0b9a163a3dfc02f0576115c1238591196e01cc12d85bb040a40823dec5a106451ece2e6840684ef22fc13b47b181aa0b4487a47af849219443c047a789ee1e861238b248f2b3c4c814437d83ea0fda0aac25500e505460a8815480ab0a9c156837d00a91e2e0438592845308a412490e50ef91dbe27f874487931dec1e4476d828601ca3b5c08908311da613283468ecf02244c54765930a262a3afc4ff207e093c1444741811215fa39ec14f08411ce613a807282bb057411b46eb8d5e195c375473389ee009c107890c8e63175c22481630b81170e2db88fe8a5f091c2974421882e10820bec5c302f9157e127889c856b11fc15a4121a2120482174c2e305d10636775818c8a5f018c297415982b2157a395c3bb082e01842ba872a86af1b0c1ab86c48e5f1b743aa87be83b315d4013841700c213dc2de820f0b2a0764820472ba1aa40fa388c9470a650cee4068807067620120aac15507bd1c160c286f28df708146bb46f7811215b2126c5c304990cd613782bb06450006000833486cf)) (q (ReplayFast.packedGroup 6 0x3c8c0038451096e12e4503804d027623cc1c38741015b0ed41a9404d89ca0ef4221803905c613a42ba841700c201bc1fb847f0c3e259415c875b0eaa1e7c381874107a6446428983dd104612940568025013a3cfc36581bb08e20bb41ce804d036a019c010447189d2128c10c847108c615c42b785e509da1d142664471836e0ea40fc445189461364791814f02d605841fb818109ca113c1f880ef14b9060623f82e303020d1a21cc0b900a20e9a1c9d04f0c7a1a4a179c4ff0b25060613284eb057905060a08e11135621cc0c082f309910e0621a8d671ef50dfe2bb830086fb16fc51743358c4e18a41e9861085c7001c211416589b20bdc7d3816508a211d423881b7097618d422086030701079627685eb03c90b3e332809b0b5d08be33285a507d216c423f831f045e13f212ec37d068d071e305809b099d0556299841f013e0bc201ec13300790446302830081fb1ba438b902f016d029e2bb85a11779028e2bb85a120a5010611f848f0e66175a01ec12907e9001e01e800701461d040378765014e01cc0208f8701fa1bdc32b869d0fea0e4c2bb847f025e0c7c08887511dd202241d340fd9f0e03fc21c805100e61bdc04480b187860b143e18362814f1d04037876504ea01040a284d9014e08442868223175a228441886f7092602241d382930e660d8a053c0ff08723e1c028803901120eec1e182c5052602e41b184110a5d028e0208007014e00f426c8f8701fe0a041138031028a232486b89df104603f40dc8f231e1a19840b2816b1c0e0a7c80382f70b6a16cc2e184b30a4e14a430683f3087e11c2003c03d01461d0403781c7000e1d9403986f70cae02c41ef8419067e20b418f837e816310540448154800f01bc3b28041038e051401880ff04ea02c421580cf01321bdc3fa86e1077600e401486ef09fe12a40038415105a10620e3c06f0eca071c1dd8073008203fc4b8842b0dee1fd43b582398aee195c030841508f21aa47cf879f0986153c28541c7808203fc4b8842b0f261d9c058c0b10dde1fd481f8747077615dc12e86a9083102c62b6825904ba0d82051c041007a03fc05184e909a62454018814511920ac486b89df047a0d1c2708073099a20142bb81bd08f21f6426189711c2e10ac18d8497146608e2051c041007a03fc03789150062051446490d713be08f403986610162028c2ce856307d216942cd8157025e0c7c329882b1e1a2172051c80502721b840e384ff01460f7c256833e814713fc1dd841501460fbc193812f09861ffc02d8b12838f0a5420a842882730f5c12c836109fe12b2058c03121ae03fc0a289df0cc201cc464823d122a0a0411380a512e2229c09c8e171356434c7f582bf1fd20b8c07e832f08ca180452b81c71e22013449580b10b6217041f68956816320145d688ab00ba249201ec03d016103563ec8072807b00f43724093863e1692027c2cf01a900f6027878b0126010419a8087040610141c78ee90e9e1d1c38e8ed1045601cc35a8323007a18121c9c02908120fbc27a83ed10810cd68848087040610142678411045601cc16fc605064505be06a82d10f621dcc43e40938f16010419a851b202605bc0ba814f014a04fc018828103ae021c2e48405071e3ba41f687470db61d4c16f84cf089e20fc8f880f905ee101c06688670b9a193c1658073012609ba16fc41121160b7c12d85130456231a19ac78b2212404c0b780a5027e0a040eb80870b92133c1c983e300e601d419a44ad863e1a92214c3e50c0a09821c9c5e10062219c70385c286731be43bd8ee8809f021c19c804f04060eec29985930646120420a80730d6a431219cc04104561b9216bc3bb1f3105561e1860506c5013e0278040821b08ac039404f80de022a020c04f09d2013c252804f068e013c08680b1011215fc270815509b213cc1fb804105ae1392020c411008220d439c82b085af128c24c84d9089e19fc41f8fa709e60fdc2708a0723e2053c0b284cd1fb60bdc4a08701075e0d7c0dc850b029201ca0aac4d909e60fdc251849922120a9c27282b100820d1a086c04f094a013c269804f0e82105408682d7009e00e403784e106720fdc348812d1fb61bfc76886df0eea01e45dc825b099a178c1da82a90fb2055219cc479009e131c20a89c5056214343ef8347048e2c942bb88350e1610a403982550fc50b5e02784a5021a013c270874109a611e420a84a30932178419c877505ae133440984dd076a13942d38fb9077a19d41588347037a091c2bb804113260fdc12d813b144a037a19cc4d300c2128c24c891109ca479c1a342d7977228d4096807310020fda086c04f0163021c260405f87da0f8c74b404f809e160c02f810d0b820fb4043859309b2158c044898b09e602c2086c5830ece44244e7899b010e164c4878563016311f41f4405f809e160c2ce878b021a17043b383ed00520eec01c80610ac63ebc3e8874f0e8e1d441f4870f0cb627142d885a509f2083c0de80b100bd043602785830f1616743b3899b0c62178408686950b5d04362b183e30fa20fa440089c500e616c42d281bd048a27aa027c2d7009e00a419c810d0bae022477484f507da10b43a7870f072608fc3d0848e872717c412982750352123c03987af0889043688482dd082200e4256910905ba0f8c2f8843307760a9c08688568673) (q (ReplayFast.packedGroup 6 0x15fc4c583bb0c0a08e43ab83c281d7061437240b18dca0224058807300de1d940458575082e0184216804d083211e42bf83bb0193405c1a740c58e3e0b5a05ac243106d02c6044808b085a02c405a814302920f0c205847f013a228c381898b05720eec2bf40b5a2ea0a4a058c42d1316022c1b189c30e321d2c06b857e8117001c33280070602001c062841f08f2105405882330aee06f412380c90116095421183bb09fe021c4c980a70c16096c2dd8d2c811715dc00380c5016208cc07583e700de01cc05a8657011603fc211897108561d7a058c0070cb2001c07583e7138a02c2075c0070cca001c0758469013a04b4062841f0f121c0c20a806106fe0b5c17140eb800e031420f84150062199407580c921ae0442075c0070161035e27f8f7a818b001c02680b0816b001c40d82e2813318dc2f2878e800b021c20b8265000a1b7405a804d013210c205ad013029e02ae01c807881330134260804d0bb217a405b84a1086a0224205808d04de01d4091814300e6195c1248099015315d43a7874d06be3b9465880c50b29023681f87151385001613280b70aea013438b8749231e0234002826f0862130404ccfaf1ef613b427a838f006617244cf83e3099e3bc4090801d009205d40f3808903d2094c205408d8062146c09f831b02b9001605b82650e2e463c3a48575000a129411f8033011a08f4124824300e610b40a18ee90bae087404c84ed03d2035c0dd9197023d02663a48ee90bae00a478580e50e8a3c3c2158445050a0b72046c265016e1c5c8c78005047e00cc21985f11e1612942ba9031196208dc2d681bb088a0c6c2eb84d70c6e0234039814304ae047c08e80a9015605d40f381fd01ae1414248408d8aea195c046850b0b2a10b42dd84ed043a15ca002c0b71e16099438b918f0dd215d420b813301d601cc32b808d049216548188237205a13b4002800d002206ec0df81c106420c74688847b01fa00cc05a82bf03da094c04c84350afd02d609980bb016a10d421b80ed01e6142414640fd8266099407e40eb826602dc1328717231e15d4075823d118a03f61588435013103ae0a180b704ca1c5c8c787490aea08dc18d811f002e006c778917305623f2c16d4099804a03c404c40b7809a1e2a04cc7170dd2000c05b80fd0132003411d831b067a1db408f40b9809a1b92058c0870c1501de1e486be809b022403b804d09b2262c05883c31f0e272c2168343058902c60b0808900ee262c2ba8417009a0eec26c806108fe187c15c875b0d921eac381874b0eea02c42168435025a3dec2138fdb093a0f7405c814f0b123b32058c08900ee262c026806102c215d41dd841708fe1d6c3a58ee9074e041c07581d700a209d4058807281d705840448077131615d40268039082e075c1dd8061052603ac1e1847f0e561d6c21a874b085a3ba421c8ee081d70a4c1dd8f87133a10b404c802b06c501de0b0804d09b2001c056807701d603fc48a814504560f944ef83e90fca43a41f740eb80ee001c26c80ad07d2013404481d702c201dc00384d9015a0fd421a81a500e618e42ba865702c60f941298033077203ac1d7839d076a0bdc1ea82150b7e1fa2075c4d9000e02b403b804d0112075c0b083f5086a0694039816307ca0ee403a803304a615d434b802d0c7201bc1f782650492068c0db8a0701d60f1c07e83e30e5d068e0b581a31dae0a8c156827f0b7608542768f16834b001c26c80ad04ea0fa41f2903f0e9e1c744e183ee80ef058426c847f00ee06940398149075209d411581b50b0608fc0a78421091d069603b84d902c2105c0d2858b0b06181424741b9849e1f2a0d2c12f0666001c26c80ad02c2105c026808903ae01841d783b5037210ac0d280ff122a0514464882301a20d940a781e3092a08bc27f8428834b04bc03b847f02c2013404481d7076a1114219839d075e13640e782dd089e07441db83f10a26175c2e28791047e01d40d28a06839f0eec247841704ca15ec15e8fcf063e0ffa0dcc3b5025e11fc1dd81cf05da06e40ec42ed873a0ebc0e883dd03b300a41e241cf8e8e1d343648ee50aea1274329859a80ef11fc0b08417009a02240eb84d900c210d4016812d030201cc2f783dd00ee0ebc1ce83b5039e07464428a5c839f10d41dd81b99af2194c24e87750d9215d44e74077809a136421a802d030201cc2f7812d013a11fc0b083bb00ee06dc07580b70de20ae450389ce80ef013426c8435005a060403985ef025a027423f8161082e0eec0c284a100c2053c3968fdb00ee1bf437f8ed10e063dd42018775057202ec2bc849d0c1e0b0432984d50f1a1cfc1f68502830304b404e8149075206d40dc814f01d607420b0c04d01121364003857d03020be420881cf08d20f8c056847d07cd02b60b0813b015a23cc1c384b8839f3e1c11583e70cca044608880728303001c044857d009a075c4e581cf08d2245402888c90456192411e8665030201ca0e7c9cb07ce073c32483ed08f9073e4e583e7025a027421a80af08fe00a43ae801521ae01cc33286571036239447e825311b5060632b818104661ccc18041818a6a1f0423f8657082e076421440c9800e1962026c2e309d215d426c8039009a131c2de81cf029e05841fb818109ca113c25a86670ed2105c0648078839f12e45038667039e1392026c4d90772) (ReplayFast.packedGroup 6 0xf614086d5000e00e401e848f091200a43c2902b0eea0f741f183ed16b20b742eb887508d100f60c2803d07be1bb41ee805313a500f601686e1098a26fc81588dd08120fbc08683dd07c60f9c86683c68073134c25289bf07ed00ae00281ef086a12c2005c3ab04aa05dc154820504b609c401584e909a612941fb8347084600942628647082615dc04f90470dfa456c27284430dae002c3fb90a68057061421a848f0b0611a46bb809f047e0b74004c0330361001e01e83d7024a112a002c089000e001420e808700560024003800511b215b42a180730c4a101426c80ad00721554028825900ea245409184e100e20b243ae844f07e2281c02580ef02d60592038c00507ae01cc0048543016e0f8c1b0826500e21cba028c0050ada00ac03984050072155405b824f00a20b242708027016e15d400284ff07c62cc43c089090a95014600288d90ada00ac03984050072155405b80090a8601442708095017100e600280b70aea16f401c8259049e3c7c2704039816e16f400280070012150c26c80ad07ae15d403a89150246112c270808b013a22dc7748f1f068a0b243a38bab140d00ae0438009016e001c002856d0a86101412a84d904ea02b4464825909c20f5c2258039077602740158360801f13fc144903e801302240078031094202dc0038005083a15b42ba807907ae138406289710856032400489c521ae152c12c80730ca21d7a064c00509dd0316002800f01fe13ba03cc00509c212040ab8007000a107401c8415018a1b8c03c826506c1031605b83bb057102ee8e887b50789003e002800f09dd025627f809506c1005e2ba8300801f001427080b9002e001400780b6802f005c05d80c5094227140648005138a09642a5813b016e001c325880500e609541d4837103060d8417e82470d1903260028259016e001c20e90e906c1031600284e08177001427084a10012005e00286f68013137409d8009016e001c0028281138a0ed40eb8a251c8e107431282590aea005c2aa8f1f048e0d8200bc3b5002e179474a40098d1604ec05b8007000a16ec00483b5083a16f426e85551c8e282a05cc005089502de0028562816315d432b80ec81571c343a588a8811b018432a408b91d602e2024c2e505de012422c406f8f9a1ac2030c7ef0f6e1fb2026c47f202e1be2017c57506f9005e26e86370bca0ed41ab4005815601bc046802f009a00140588583016e10d42ce80bb002e0fa40c084bf1289005e00280b10176052486b8017009a02dc2ce808d00de022c20b8061023e169418d82650af606f4062823a8177013405b859d08f2023403783bb011601cc1bc85a4815702341dd806f009a02c4045822b016e01cc2d285390b39023602684e880df013400280b1011a01bc274408d922a16c2037c3bb01620014026806f00e6022c04689c50b0602dc34b83e90b3a02744b085a4811b01342d8406f84ea16c2026c0b1000a0a0436a808b00c215d403780ab0176032403982550456052486b83a9004601340468295047e087c87c84350e8e1dd41e28f7b104a0f7427687e10506226426e885f1bcd023602680b1019201cc11580bb0116035423c8489086a023419f40d5817602c40648073045601bc04582b90e561c7c21a89c3091d013602680048193001402680bb0156022c2ba841700c2032406a8657091208fc23c80ec81ab195c05d80ab00de022c2ba80b1000a105c03088c9028a03fc11e89df01aa11e487c80ed0f3e32c414140d5867e43a414a40bb815601bc0588005011602ec11582b100e60d1c026837908f2134a05dc0ab00de0014058808b01aa01cc0a490d70562129400b804d09a611e415c80bb0e06283c1fb40d5815601bc002808b05620d1c026837908f203ca055c0b1000a09d44e28073015601343ec40ab8116105c05880050aea09d448a89c500e6195c34b806f00c202ac23f86050d92123c3ba8eda81570014058827500e6271448a808b082e01841fa80a9009a0f7a037c0b1000a0eec026806f04ea271406a406f8776022c0588005009a0ff403782b10156052486b801701760fdc3488421068d02ee08d873d068d02ae045800507760ac402683fd00e602ac1a387d90e7a404a055c00507760ac40398657009a12941608137015604ec3ec40ab8fba18743eb4005810e130404580ab010e02dc2ba80fd000a080c04e812d08fe02c420b8061077600b421a82b90d921cac378874704de02ec7bd8253057e13b427a828b071d026626b8098815703ac05586d0821b0f7c05e83f68157021c04586d904ca00140a8841704063f6c37f86df015503f607586d0800b021c00240f389a604f424440c982c602a414a4005898203cc03980eb0862022c20b8061000a14cc2c980a988f20eec2ba80c8800b03ac21880f300e617a42ec8323016e195c2508435026e022c124800501520f747d740f381d602c40458143010e10c42608323086a03cc29980b7011a01d413740f381160eec07584310162403c3a38f7b00ea0bcc13740eb81620434058808b082e021c2c9865701d60b7c10140ed877641040dc40eb827e164c191807504de43a426040b989ea2eba058c0890162022c20b806f06c6097c2bd80b91e6a262c14982470afe06f404683bb21d2122c4c940b981d602e420c40eb80e60d8c058808b082e1284075840b01fe))))) (q (q (q (ReplayFast.packedGroup 6 0x55a04ad1bb20ce167414a833f04b635dc02e845680330f7400c9148805b03cc2ce4021800200840768001086a00b4099809502360fb4661830b023a238c075409581fa24ac379403d87ba032201cc435013a3f1423f8fbf0dda0ad47ba83e32292274c268877905f235e48eb849c800f001c0ae83f507ce00b421a83e900f600e41e383e319860c2c1ef805107a900e60ae80218fce01ea00cc11b20ea0e6a005c3e30dda054404d80948003130405f80190562002c01084e10846000421584c10932128c0b081250456026c0c4803d09ca0ba4109907523a640241a890aa8043002c2708019056200cc2118001085605842608073135a15fc03a809b068e062427282e909d2030402390670042071480f825b0376134c26282288017045c00c82b1000210ac2608499094605840058257017e1f1c11587fb04e600e43ac85a28017045c00c82b1001604960a18074822f13a41a380190562130424c84a302c201cc12480bf020f01cc12984870fce1fec2f1853f07e6201433088ca818f178c1388f1b0106214402181710c250066001800b817e1302001c00300160fda001c027000210ac2608003094a03c47fa86e71da2062442584e0800708ac001400b8006002c11584a48017000c260816101e202bc12a81930286062426981a309c2131409981aa8007000421584c100e626b42bf84e1026a002c16080f100061b9c7ba8ed10ef206240a78fdb07ee064c3c284d28017130403984e1026a26b42bf84a5068e06242748245037a053c00586f50e361bfc7728f8521820fdc0c984d280170c6c28d81f88003130405f800b00e60d1c00c816109820d1c0c4800b00e60494252800109a6031c12984e905621a7c1fb817102da1384160857700ca1264251865722de1ccc0bf866b09ca131c276839507e208640c640c7898206240a78161068e0494252800b00e604c4078800109a61264251810707ee05c40b684e1098a069408b80c705623b5c274857721823c543bf85bb0e12406415640c780e6072416080c71006187416983050675031e6e680c706260c3c45a82ad066e1adc26f41a580e6129403a87f305620a746154107898206240a78347024a129400580730262041c18f814d1015002e2608125094a03c400084d302c226b42bf818904aa0d1c0a784e1098a04cc00581a503560fdc32381a709d106ae0a1816d10861fcc082846b06261aea0d3c577037a1c04768870f0e3a1dd43d382351772131c12d8de709990696252857f09c204cc26984c508f20d1c12a833301e20ac403a814309d20fdc01c85770c8e027421b87010dfa3b4438e8f750e0e1dd44aa81a109362ee415f82fb055e0e44325872906d21d0c18d8399046d002e2608125094a26b42bf84e10266000426984c508f206240a78161068e095419980f10a1214640d1814307ee00e4323809d086e10bc38086fd1da23dd4383877512aa068417d839109d2091c5dc82b1055e126c26687970e4e1634326800b098e1b4c2f183bf0a2a108a0d1c34700ea0ac412384e8824b130405f84c1006200042698499094605841158189068e01cc27484e100ca15dc8b784c509ca0974023813f014a05b41688e2e800313040b080011e760fdc270812908fe26b42bf822b031201cc0a781f91f0a0d1c27482490cae0f02000c4a5098203c40b08499094602442bf82e9068e064c1fb8125013a06240a790090346011c3f390670846096c2bd80011aae07e42708fdb0a9241d438083db06a21c746b88771056100061a3800100e6006612484e880031304048857f02c203c40d187e70846011c251849905d20624804814f03260fdc04e8125003213847ed85490eba41d438086fd07b6131c00083dd06a21b3c7ba851308e635c44aa84cd0562074c2e283a08347058426080910afe06240bc8193068e0ba400c84990946139404d842304e224b439280010a7e0fcc1988809101e08b4408418982c21f1c3cc8188832705840b991bb0f8e0626272809b084500662608161047a062400c84a48313058479d83f7047a1304048857f09c2095409484e900e607e41a3865704ba18140c9819f1f010066048857f04aa094c2748073068e0ac40988189090a0fda000c0190982000405fc0910afd00060b0849909460ba400084e50136108c138808320120c4c18782a28003058417484990946011c8e987e72376412c071852d0a220c241878601017e0cc40004019898e058426084a5135a15fc1a3904905d204141848313061e0a8c156825b04e216ec211809b09ca41d48e9879923760f742898351029e0fdc00c8125013a0ac4270820f21861c0437e871d0d9e3dd43b8855303a625520cac5770a1611fc3d4418f8baa13a20c6c8990999001600286b8830700140c64175800a15820b5c0050e41059600285c682c30014258415d800a0faa0abc0050605054600281ee827b00140ed4121800a073208ec0050395046e00281c2822300140d9410d800a06ba07ec005035903be00281aa81db00140d340eb800a065206ac005031d032683a841e818b164c262859c8173117c25c40b7800a15dc18140ad800a06bc32b84ad0d4a0fac18d851a813f0f9c04d83c6812b024421640898a9221da043c4bf030101e620980a880e301d409f85fa80a7006c00a80cc80a309c478c404b800a072c0f7871307d5) (ReplayFast.packedGroup 6 0x1e02055c16100aa03b4039802b01d603f40b2881301de0f8c0ab807505760442043c05501da01cc01580eb000a021c08880ab01aa220408d88f502c102ae076815702c202b40b18150810f00140ab808700ea0352043c05501da00ac07582811102054a01ac4e302c100ae015802902c100ae0ab80ed006a03542ea802b02ba02ac0908005023a130c32791b90f461e943868ee5104a2ee41ba842b025a01cc0a88377022245f40b04035805605740558121000a04742618157006a044403a8275122a058409180730a0e054201ac15701560484015815d01da05840568086805702ac090813b02c202ac0908005023a03b401a874d1dca20942158997005500d601480ab0242001408e805501da193c07e81651dd2046c05a8111006a00ac7e4882501de1df4488835f01aa17548dc8156806b00a4055812101fa059407f80351efa3e94215815b02be3f242a380ee816b01540768ee9023600a427f80d7207e3b84787815108560f7407780a501fe1e7400a80ce815703b432780b5019200c40a58161077600a409a811109fe055c0328577048e06f448687810b2a015c3cf87a301561b1a09ac0b51e6a0326268818500aa03b4327815102c2008406491e481e303b40b0802b080102d63828073072a04d43458661030a03b432780b502a203c406681371b9e0b040888253101a3c1c4604137826a03b439d877d005640a2066c0ed0492055a05ac073072a04d4268818501da193c3458031016a0574052813f10c60dec28d90a506ba033205ac0ed03ea055a026c0630099025e76b82ac80171dd424f40058016055c07e8137000a03b409e809702c202b405a815d20ae243c4e280eb023604443278732815b03b448a822b022201cc27f80ac816b04dc23f800b02c200a4002813d01da03f40b28151010e04b408882a704a609d408d81a900e605d43534097801603540ab816901d6002c0768577026e090c7b487a30e961c342ea8005027a058401484e322fa046c088910901de3f24215802b06ee3e1c0398097016905a600580d5000a04f4076815704ee054e0b084e3023504de086800b82a61154005867d02d1002e09b845502f2002a0bdc64f014505e60c2817911b20a041738169826e05a4022827882f306340b484db195205ec0c6816909b632a40bc818f09b611dc0b48ca90f5a06220c7c18d02d2136c6548463217106360b484db195242e40b484db097619dc6548189808a3e9a0bdc45b217105e623090b882a70a041138d4c826f3dac71d801b145201ec26684e90afe13840c7864f219e096c1a381ff048646e41fb879f0aa23bac039918f04ea0ac207ac6150cb9030e16580c30cbd038629085ae81b30fb437640c19f1e0e1c34c40bf82f244b2005c68302f2002a05ac60502b902a6032860507ea0f9c05483f68123055426281c680ab001409e404f863e0652012c329095e0d5200fd05d0d12002e1c58082800b03b4086804f0222002c00f811b043a001200fc01f00e6195c0458160800b013c088800500162454090801f00e604d41298075027e057401289e90cc61914321815704920c7c30288bd0b3e0652012c005009e0444005801f00e6195c48a8121026a01d409f815d02c20eec129815704920c7c84081f511be22ec08e84bf01de3fec7f3401f809e044479a800480171664002804f0222035437980ff0016095c1668ca7003e038413d81570e461a82005c0050de6035403986af0f3e002c097815d1f0e058408e8b5902ad002e03980050de6051406a86af0f3e166413d825f02ae1f54150900f02ba3e1c08e400582a2002c06a8161021a00ac012807300aa0524002405582a204340278111001603540b0802b004a01cc424815d025a095c06a859904f6097c05a8156804b1d8c09b83e30dd603bc23f847902ba04744e580048017043404880730cae054402781110016271409080f1026616641298025006603f40b281610056022c05f811b023a0874060875d01de0f8c185895923ca03ac15f84bf0bca16041b68054818300740f28f8a8123013c088812500170434027811104a600cc04890d7024205740a881610056051c00586ed009613b427a80ef07ba030408d409182a204340ae812d08fe0274027811104a60094039865702c200ac0c4808b11fa13b446b811a810f05440b084ff0056058c23f8147025a01cc09080871441013e027815102c213fc04880d5004e04340b180d700e61d3c12a835f0e1e1c740ab876f0b22408c8c780eb0b760814152404f82c2024406a80fd0062063403990d704aa052c0ab8ee307ba0f8c07780f502c20634039809101aa09540a58031021a435c0ab8ee307c603bc12381bd0a6e046c1ee812109fe07240ae8129108a03640a985a91de2147c00d804f0a1d054e0ae8121023a05ec0a9882881b305841dd81c90aea10ac21f903f0a1e1d1c28f80d90b5204720c6c1570aea0584086865703721e8c386824f001e10ac3cf84ff004e06f415081dd1f760572048c10d031a01cc35787a30e1a024409082090496058412691c70056051407f8324831b043404881210412092c0a48161049a471c6c4802b0f4603fc3868324831304b447241418c0e42ca07ac0f5028105fe31d83fa829b158c40281388263053403a41178f2a32c2079d129056d03261f180ee8183185c77840bf817a)) (q (ReplayFast.packedGroup 6 0x6426f801f04e243cc01a806f04da0a0436a8269010603e41f890a708c604542a58407064e1114046c0bd000101be01080190a7a055408a83f108c6429a01ac021003e09c400c90f304d209b412d80cb09be0a0436a8297053201bc04d80f301f202342a185330a7a055401a8488811b008404d80190196137c20980bb00720acc06480e106aa11e43348575005e019404640bb8042104c2dd801905021b5402389a507e2429c3cc80f708b2144c221814f061241c405d84791daa16ac3c186690e2e166c193918f050502ee2b1836104b2091c448406f8042007c2dd8271003243cc134826d0196137c14086d50b9e106c20e860b083e03e40518469006b269409985590bfe00d410b401f8042007c2dd85e101aa01bc20e90670147199430585dd05f20ef400c841b0c9e11e418080650aee028c8b7824700e60494119406f8042007c2f080d500de16ec00c80cb09be026c07980c7019e104c3348479019a156c05d80c901c2159c03082a306aa08f405140d58042419c0aa40cd8042026c06784130cd20332067c02120ce0b22066c02108860064065847909561e0c3c387770ec2419c01080190196071c06480e111a22ee205dc0210136178400c80cb09be156c23781550072032421586690c9e2094030843b06a901be010801f0bc216ec00c80cb09be0a0431586330ab215942318635018e26940aa80390192193c06680bb0fda1fac3348e3f00dd033618b866101ea0a4419580a50209007e041801e818f008400c82810daa031c20d8085810a1f1c0b880de818f008400c809b20ce0aca05dc021214e032c26f841d0c1619942f6866d083e106c32788e1121624cc48d82f9072e0dcc1e6844702d624dc0f88201114902d6010860d0a3a224a042c02105ca0bbc0b68084814b00840b69166811f0084241808480ab0c0404d83548073008420e809b059100761c7826f00560c8a00cc021003a178c2f285bb1f1a000402a8039024a01cc00c85930b0616942b18665019202f48dd859c803300642aa8361083a092450f40198052195c047838f0bae0ca43248435017a092400c80ba811f195c1f684f5011624742344039804200742f285e300aa3e3400085bb011e01cc0a183ab0071023e029806d1dd21d3c1af810906020d8432b808a80db1cc42aa40538b4a16c42e0824501f500e6010850d00aa3e34000882700a6419c14b80250b2616742c185a50ac602f43324025800200a43f08025071e182c191826f07da20bc7718286804b008483383cb00da1a1c01c82ff07da00942eb8555073602f4324406d80da21840cf819d10de11ac3fe406d8332066c0cb890508d6205a029c0210a1a014a02ac0211f1a00c409f806d00ea0a7c14b850d20ce014e0e380c907e614fc3f0803992020664432401d80423e3414086d5003a015404180530072023c7798097016a031c17b822b020204fc05289710c760e1423389db0a35025e01082532276025a063c021000212fc26b80b701060a0436a8ef3016a14343f082f70c76031c51d906705fe180434486bd0c96010406683ed0116182c8f2841c819b0e3c2aa81670735031e00083f30a7e14c416187110bad014e0108f8d0106015400e84d7097e0a0436a8f1b0fce09cc13887c7018e2144186848305560954189830700e6014c1f9853f0199014e09f8052819b143400080b70fc223b4480836706960d241c08040816f164c2ce85830ac6170423c813311b9020e01080f30136226c2e7405580420a0436a8039011e020c13887c70b6e05c402a408380423e34041809981e6026c2e740838042023c01c8637003a135c14086d51de63ee400f826d04320bdc0bb80830ae6186452b8faa8107135c235846512e2123200fc02100720a0436a82ab043205c4041401d80420a0436a8099003a18dc01c808f1de61b0c3628643016e007c01082710cea037a064c2cf004102d6010826d073e28da00ec02101320a0436a80b50072023c00e8ef304da0aac15482531ded023e1748020803b008414086d51de60bdc31d817f0d86190c05b808f1e361f9c13880c7002a00741558d3d01d102de0108f8f0d82082a05ac02105021b541f9804723761f9c174803901c6023a057c88d1bdd017614c805c815b232c02d880c80bb1fe402d805d0fe102ae1f684f5124902662f985fd16320f842a6408f85ee3bcc31d8f66810f3e3401040559de6037a025c6530c9e023a01cc021008605b403f403582861982015c4f702061e9a010c10d010e00ac075805501da00841d68149006a178c12a807505520ab40b0811102ae096c37d403582ae0084002802b01d60154440811b01aa00d40764021810e00840a8822b0de500860b08121015e10d4010815d0072012a010c1610242021c02a80ed028600840ab80ef07c61bcc03a82551dc6044201cc13300aa166406c80392212046a043c16100e600ac075805501da02640908005010e035444088f50235021e04c8121000a047423c8087024603b40398657005603ac1da80cd028a054407886a702223ee408d4099805203b40398657019a02b402a80730e0a03b41dd802b01d603f40b2881301de026408e8479218210343ba85a102ad026601580eb00aa03f43398099051e135c78c83b104d62062043c0870de60584014807301da195c06680ab015b046c1f684f5016e) (ReplayFast.packedGroup 6 0x2005c02101060a0436a8019209202fc17482f70016007c0398251045609541d182ad04420c1c18983150a1a014402387990a92407c2fb860102820cc4239868e80a3008400081c7004a00e48a481f707e61bb416185d6803f008400582e901060a0436a80bf20920bdc00c8333003e094c09880331dae025c16586b5000244d42c083b11f12129c27684e70856407c07280c9004a00e43a688050ad5007e010800b0032003c00f826f04c208cc1f282490136049c16d879920ce053c12d8e930c0a096200fc021003e015401bc021004a093c2bb81bd063e1bd4775879f00a2026c01b841c80a30b2401bc65700d900960108019013d007e010824f0032419c12d801f07ce0c043058127004a1904324870b0f4d007e00f802500a20e3a00fc01900a2007c0128037081101461278a1f000100de010812720ce096c3cc814f049e009474986410c0a1c2c3d38554804b440c010401f8042011c3ae8328801f008400c80c907d2164c3cc8127029e08bc2b1400b80420ba404182810daa02fc82482f7003209c43e38f1b0fce121c028814f0036005401b801f00e600943fd80df047a429412080410d0a003c1f485a50b2616bc2d883bd0d9a160c06985630856194c26885510015003e010801905d2020c14086d5017e412417b8271090e007c039868500a21f1c0a780250ff608f402080df0722003c1f7826106c20c8c26886f90ef21dfc3a587090342016c7708000801f0084174808305021b5405f904905ee09c4243801f00e6006402887c7029e3c6c01287fb047a010432880150d0a037c12090a50722006c2bb8059063e0f94037835b05820fd4069842b001e0002037c5770ca23ccc3d2806d8372000202cc3590e6e3b4477586f5130206f41f24041880e166c338832705060f5409381bd0dea1c6c37f8f850a95009601082e901060a0436a80bf20920bdc1388487003e01cc02887e70032000428683f30a7e053433080530cae1f84492401f81ba0954186401d85ca400200cc0210082094c7c6802500e6007c00c80010a1a01643f08661100a007479d84df019624d202cc04104a60094039801f00a501060108f8d004a007c00c800100b204fc02085930b82166c2b1858307da012c42a40418042016409f81231f1a0004014802500321984039801f100a01b41f684f500821d64423806f088a1ebc247406f89ea24743d9843500ee233c124832680db008400c801f004a01cc7c6866100b204fc00e812300020a0436a836b070615541c783290bae10d41248117020e1922020c80511aa09241b083270646123c2688380803b008400088050a1a01b400e804101560fb413383f3012a0e3412c405980423e34000802500321984039801f00ea209c286805309be032c40287e11269009601080251e36050c12a90ec804b0084043801f00320a0436a803500b2011c037817302da050c1158255024a38bc0658001016e14341d1802480df00843cc805880c31e6401040598042021c00f801900b2179c03083f30a7e1b040108059038e00640aa84cb09be2462035c44509122ee4225401d880e0e3c2e6801c80c3270433285c50b81007e0108f8d003d00be17c82b305e20d542d782db005e14ac8c740598042006402c841a808b419c010401f8042007c0b987c70042007c0b98f252206006414086d50072032479d86c1017e41247c790dd104e011406080010cc201cc3f28219065e0e1c00d8015024601ac17b84bf0c0202e425e81fb0c7a11742b780ad09da09241c0848e806b0264010401f8042006414086d5003e09c42f08f1b0ff6006c2da832d00d6047a00fc021003e006426f82810daa10f401a808300c2011c4d283f1214e114c3cc82e9119a38bc28f8393061e0c440ac8a5708ee01c441940618042006406584df02aa17740e38039019211e4030806f08360be418083bd00ca15dc2d0916f0eea01cc5dc822b026611a2037c0210032026c2df82b280c300840aa8019127a028c334805981360aca01ac0210722006406585bb0536035483380390146000404d83bb05660d54070900f0cd21f34359401f8042006406584df003e00d42dd85e100b200e40aa81c7004203242ee801908f2028c04d857505660d54070866900ca018446190810246061a02cc02105021b540239129134a0fc48538453089a38bc2ae855908ee0c6431184410062030a01ac0210106007c00c84df05021b5401a89a507e2429c229851f0a4a016410c82f7015e18f40ac85f505021b5404b88d280b3008414086d505c209b41e840358042020c00c82810daa00d4159809b083609c404240358106007c00c80cb09be0a0436a8035022a145c3db85f920c6190c05a82ef0c361cd201ac0210032020c14086d50c6a00d419680590d020b5405a81710c110166010801912860cb431e808309be02943e48059038e00e406488b10c9e064202cc02105021b54449867b0a46023a01ac01909be007c065803500de1aac2b48059112d01be00c84df0196007c02d8035903a205434d8820803f008400c84df05021b5400f827104da09a48798035010603e4037808d08361074305830108d20454032813308c611b43328bb9214e15dc3ba90ff05f10236010801909be007c13890f3006a01bc13682810daa09a404180f9013602ec0e3803906aa023416e40bb8042))) (q (q (ReplayFast.packedGroup 6 0x11141a68468801b04bc0064009800a002c2dd83bd001215dc123801b081e13c400e801f804e3f0a00ec5bb0032134c26383f709c212042f2817b0999006e0058009048e15dc00285bb0036107c2f084d31e3e0e6a00dc00b0012001c2dd801b09fe008414086d5003a1f8200dc40d037a019401f83bd0796009c00c828100360f8c2c8879f0f461d4c363870d066a408c103820d030602841fb401b8b221e7c4a4840d007e0ef41e5802705021e7c3d187530e1a0cd485e83cf204607cc223820d0305002601080050b7600641f7833f00120c042f185e11e360c9c194801509ee435c1b0807309860782004c005067e103400c83ef0902018c1de80270aea0d1c27f83e321c1001e00580210b76006403a8123003e00041dd8029003608ac0048007059200e42b1836108960f5c01f85e10f8e01942bb809d0aaa053c7748f1f0e8e3b4436382310215001e01085bb003e006c004822b000200640118025078e080c04d8006804b00840198009045600040188035038e024415a8024806b00841dd85e30f8e032c0a7872d091210c424782dd088a10342bb804c80670084317862d006a09c42dc4031804202fc824822b00020ba412982810daa3b5c17b90ab058e13b47c48f1b038e051c012c46901360b72004c02105d200cc14086d5008e44a43f390670012412c14c875d058e07ac8e940238042000400c83e90b26160c37682b507ba273c83a80c4803700842dd801f00020ba403a812300660a0436a801900e604c400d8023004a0fa404980310192011c83380090a92412c14c875d07b60b2c0f54031804201cc00c85e30bc21f1c3f386610b36017c1f98f0d0ca623ea012c073000216ec00c8657004a0c8c1f7802d0602178c2f0832706720ca2016c0210032026c045835501120ca2012c02100e6000403a812305021b5400c85770492003478f8107004a102488180088047008400c85bb00ea048c039801b003e000414086d50ac60d842bb82491e3e041c2aa80390a92156a00fc02105d201d4091825305021b5400c800504ea2454039801b0fb600b400f854306c2112c27083d700461072016c00500320fa42d2859d09d2160c332802387761ab200fc01f07de0f7c1f384130151007e031800d067e123c1a380790601006e31c862507f218c4006c249009d002e01082810daa002c002800d00ea094c13a89150246006c00f80f30ba610cc2e5849907c6285c312401f80420ba4129913b11120b941d7809680370084174913b076a254c714821b11110036010800b000a0a0436a8019001a435c039801700360fbc1ef83e507ae019423c87c1138e0f9c20980b107ed006e005800d21ae01cc00b80050036007c1dd80230a860d8412c887f0895008e039802310720982011c02100e6195c002802d0aee0a1c2a8879f0eea06e41a7823e803f138426982b1068e129412782ea80370084005800d21ae01cc00b800505021b5400d84e109a60ac41a386570e6618142638413003b271c211401b8016003486b8073002e006400d836104b204e40a685770c9600ec17a85548037008400588c9047a051400690d700e6005c0978657003a098427f855f01fe10ac4ef816f01a21984193801b21de150478d807f1172151200ec0210cae04bc18f85510e6e1dd41ac8375072212fc2c540178042001414086d500320fa42d2859d0b62158c2748053138e199420981d4801b0084005800505021b5400c8015006200341d4814904aa0aa4156807f029e007431883e90b0613a400b8562803b081412d8011003a0f946bb83f6803b081412d8013043e08fc12c82b1002f217c25f872c8027463c6bb871b09c2062c252401187de09842478347109e0d82006c021002a3c6c018801900e6004c00685dd00220cfc1f7826106aa0d1c1f180171341004601080151e3600342ee807300620a1c00f801d00220a5402884d2803b00641f283c7003a0fda008c31f090200448ee401f847e129416e801d87c60aea008c57700ca1c0437f871d0dea004420140138cca0fa42d2859d0b6240ec2c1400d80421e640a78073002a3c6c0188019001a0c0419f83ef091e0d1c2ba841302560eec8d9400d8042419c12d8799029e01cc0188023003215dc143801d001a0f941fa83f701b6463a006c577063e120411b87190e361c3437f810f022604ac006823f094a46ac27f8012803b0f7c244812b04f9002e010801f0032002c004811900621e6400e82e905021b5402380e3209e17ec76787e70092089429685f70c020b64198806900ce010c03986b51ea20d02021c1770cba0dba004c0210fce0064004401f8042007c005808305021b540218075090e00e409180010bba03240e3802508f2024400b82b50e8e1dd4774881f00e608ac03590db0bad010e010800b01060a0436a801900aa010c0644055803e002c02d85dd000200840368025038e00641dd80170e8e3b841f182f90d4601547e6807304560b7200bc3bb090244542d0801680db0084119809b05b5016e010800b01060a0436a801900871f1c78d8273003a010c1c482f680ab133c1aa83c70d3e0b6a00fc0210016020c14086d50032167419f801f02aa1f1c78d848704e60074021829505ee44ec12a8073000201464e982ba803f008400c87e7001200843cc80470bf6039c85383dd20ce096c19f829508ae) (ReplayFast.packedGroup 4 0x17843e38805029e01043e0800d063e005420240038b76000c010801b045601cc1b0865700320fbc19184ff0f3607841f184c506aa00b43f3803c8037006400084ff00360c8c1f78361028e123a00dc02109fe0eec013801900ca15dc0de82470b22007c337879f0f463bac3868fd72046096c02b90670d8e0f1c04e82dc802f16ec00c826f04c20f9412c800d00e608ac11f800101b20ad422484d10bca0a0a00ac39500b100462bb85bb04b6463c77580010f3e02ca007c0210b6216940de859300320fa42b1812908fe00441158073001e091418f85e31c6e166c39b804b1e010046011856280130084003801900120fa42d88563002e009c039822b21ae13a42c18015086a01fc3dd818080130084003800b0b760a0436a80190012098410f83e504b20034039822b0752052486b823f002a0ac40ef812d00fa0ba404083dd1f4e0172004c021000e002c00c800900360d543cc9067029e0a5c46480108037008400285bb0032091c00d854307ae13841648481077613fc3f380a70826107200dc021048e00142dd80190dc2006c1fb83c707be0eec27f87e7014e104c1f3401b8042091c07980050b760a0436a800d00e608ac12a814921ae005478d807d05d202044448fa704b60a641d983a5231e00bc21283d90e2e04b428987ab0912)) (q (ReplayFast.packedGroup 3 0xd1a00ac073002200042708009098e006c04385db07ee00341a340078032001c002801109c2134c206808704ea006c1fb80730c0a0d1a003c3cb002e0fcc29f8007002a004415884c71332006a00bc017003b00440044017802e006e00884e8802f03fc00283bd00220ac427084d3049605140438479081a0fdc031801b002e41642118c7500e5006e00884e1000a134c23c8003099a05ec1a3401980220002001c0031059005e0018880802b000c10840118042000c03d400f934a0082005d10700410026001857e800f088c001c0210032002c2dd80070012003c00b801b045601cc35a824f0006004483380370bc6) (q (ReplayFast.packedGroup 2 0xd1c00e82b104120024272804500c2096c0a7800680130024000808707ee001426983bd007e103413184e0800f001c009400380060072004c4a5000f0024003801109c9002600c80150016004400a800f0a26001400d800909a6108c270847902fa0d1a00ac0150022000400484c7003609d42ed82b10056) (ReplayFast.packedGroup 1 0x22006c0008347000a021c00183f7000e09d4039800d09c1001e000808707ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31858 : (runProg 6 (evenMask 217) (s31858,get4 s31858 0) p31858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 49] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h70 h85 h102 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u38 := (R u102 Z1905 102)
  have u104 := (R u102 (R u101 (R u70 Z1935 70) 101) 102)
  have u98 := (R u102 (R u101 (R u70 Z1938 70) 101) 102)
  have u110 := (R u102 (R u101 (R u70 Z1940 70) 101) 102)
  have u118 := (R u102 (R u101 (R u70 Z1941 70) 101) 102)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4951,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z6454 u98 98),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1885 37),(R Z7310 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2939 121),(R (R Z7675 u110 110) u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z5188,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1201,Z6694,Z1201,Z1201⟩,⟨(R u37 Z2291 37),Z7406,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3258,(R Z7771 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u108 Z607 108),Z5711,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1399 27),Z7107,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2561,Z7484,Z2561,Z2561⟩,Z3447⟩,⟨⟨Z775,(R Z6224 u118 118),Z775,Z775⟩,⟨(R u91 Z1586 91),Z7200,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2755,(R Z7583 u85 85),Z2755,Z2755⟩,Z3750⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5041,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1033,(R Z6494 u98 98),Z1033,Z1033⟩,⟨(R u57 Z2067 57),(R Z7333 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2981 121),(R Z7693 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u1 Z417 1),Z5397,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1245,Z7053,Z1245,Z1245⟩,⟨Z2382,(R Z7424 u98 98),Z2382,Z2382⟩,⟨Z3276,(R (R (R Z7805 u104 104) u110 110) u118 118),Z3276,Z3276⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5775,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1456,(R Z7125 u118 118),Z1456,Z1456⟩,⟨Z2626,Z7508,Z2626,Z2626⟩,Z3539⟩,⟨⟨Z800,Z6304,Z800,Z800⟩,⟨Z1642,(R (R Z7224 u85 85) u118 118),Z1642,Z1642⟩,⟨Z2816,(R (R Z7602 u85 85) u118 118),Z2816,Z2816⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5093,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1097,(R (R Z6538 u98 98) u104 104),Z1097,Z1097⟩,⟨(R (R Z2168 u98 98) u110 110),(R (R Z7356 u98 98) u110 110),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u57 Z3118 57),(R Z7718 u110 110),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z492,Z5462,Z492,Z492⟩,⟨Z1324,Z7071,Z1324,Z1324⟩,⟨Z2437,Z7442,Z2437,Z2437⟩,⟨Z3314,(R Z7836 u110 110),Z3314,Z3314⟩⟩,⟨⟨Z703,Z5851,Z703,Z703⟩,⟨Z1507,(R Z7150 u104 104),Z1507,Z1507⟩,⟨Z2655,(R Z7529 u98 98),Z2655,Z2655⟩,Z3614⟩,⟨⟨(R u1 Z849 1),(R Z6338 u118 118),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1726,(R (R Z7251 u98 98) u110 110),Z1726,Z1726⟩,⟨Z2862,(R (R Z7627 u85 85) u118 118),Z2862,Z2862⟩,Z3861⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5142,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1158,(R Z6610 u104 104),Z1158,Z1158⟩,⟨(R u108 Z2258 108),(R Z7386 u110 110),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R (R Z7742 u98 98) u104 104) u110 110),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u91 Z550 91),Z5570,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R Z7089 u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2490 57),Z7460,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3388⟩,⟨⟨Z754,Z6154,Z754,Z754⟩,⟨Z1537,Z7179,Z1537,Z1537⟩,⟨Z2685,(R Z7558 u118 118),Z2685,Z2685⟩,Z3666⟩,⟨⟨Z914,(R Z6390 u118 118),Z914,Z914⟩,⟨Z1821,(R Z7290 u118 118),Z1821,Z1821⟩,⟨Z2892,(R Z7650 u98 98),Z2892,Z2892⟩,Z4323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4956,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z1001 4),(R Z6462 u104 104),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u37 Z1961 37),Z7316,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2943 121),(R Z7679 u118 118),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 (R u4 Z359 4) 8),Z5220,(R u8 (R u4 Z359 4) 8),(R u8 (R u4 Z359 4) 8)⟩,⟨(R u8 Z1211 8),Z7039,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2332,(R Z7411 u85 85),Z2332,Z2332⟩,⟨Z3263,(R Z7775 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z637,Z5735,Z637,Z637⟩,⟨(R u91 Z1423 91),(R Z7112 u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2588 u98 98) u118 118),(R Z7490 u85 85),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3475⟩,⟨⟨Z780,Z6246,Z780,Z780⟩,⟨(R u91 Z1596 91),Z7206,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2764,(R Z7587 u85 85),Z2764,Z2764⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5058,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1041 u68 68),(R Z6503 u104 104),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z7340 u118 118),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7697 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u65 Z443 65),Z5404,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1251 u72 72),Z7057,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2401,Z7429,Z2401,Z2401⟩,⟨Z3281,(R (R Z7809 u104 104) u118 118),Z3281,Z3281⟩⟩,⟨⟨Z675,Z5779,Z675,Z675⟩,⟨Z1476,(R (R Z7129 u98 98) u104 104),Z1476,Z1476⟩,⟨Z2639,(R Z7516 u110 110),Z2639,Z2639⟩,Z3564⟩,⟨⟨Z810,Z6308,Z810,Z810⟩,⟨Z1646,(R Z7232 u110 110),Z1646,Z1646⟩,⟨Z2830,(R (R Z7608 u85 85) u104 104),Z2830,Z2830⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5100,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1104,(R Z6554 u98 98),Z1104,Z1104⟩,⟨(R Z2193 u44 44),(R Z7360 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R Z3155 u109 109) u117 117),Z7723,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z501,Z5468,Z501,Z501⟩,⟨Z1345,(R Z7076 u110 110),Z1345,Z1345⟩,⟨Z2444,(R (R Z7447 u98 98) u110 110),Z2444,Z2444⟩,⟨Z3319,(R Z7849 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u70 Z711 70),Z5857,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1512,(R Z7161 u110 110),Z1512,Z1512⟩,⟨Z2661,(R (R Z7540 u104 104) u110 110),Z2661,Z2661⟩,Z3633⟩,⟨⟨Z883,Z6343,Z883,Z883⟩,⟨(R Z1737 u38 38),(R Z7259 u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2867,Z7634,Z2867,Z2867⟩,Z3881⟩⟩,⟨⟨⟨(R u102 (R u70 Z292 70) 102),Z5155,(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨Z1180,(R (R Z6618 u104 104) u118 118),Z1180,Z1180⟩,⟨(R u108 Z2266 108),Z7390,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3219,(R (R Z7746 u98 98) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z558 91),Z5596,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),Z7093,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2529 121),(R (R Z7465 u104 104) u118 118),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3413⟩,⟨⟨Z759,(R Z6160 u118 118),Z759,Z759⟩,⟨Z1548,(R Z7185 u118 118),Z1548,Z1548⟩,⟨Z2693,Z7562,Z2693,Z2693⟩,Z3690⟩,⟨⟨Z932,(R Z6404 u85 85),Z932,Z932⟩,⟨Z1830,Z7295,Z1830,Z1830⟩,⟨(R (R Z2908 u104 104) u118 118),Z7655,(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩,Z4659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4992,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z1008 4),(R Z6472 u110 110),(R u4 Z1008 4),(R u4 Z1008 4)⟩,⟨(R u37 Z1971 37),(R Z7321 u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2954 57),Z7683,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u8 (R u4 Z370 4) 8),Z5320,(R u8 (R u4 Z370 4) 8),(R u8 (R u4 Z370 4) 8)⟩,⟨Z1223,(R Z7043 u98 98),Z1223,Z1223⟩,⟨Z2342,(R (R Z7415 u85 85) u104 104),Z2342,Z2342⟩,⟨Z3268,(R Z7785 u110 110),Z3268,Z3268⟩⟩,⟨⟨Z643,Z5748,Z643,Z643⟩,⟨(R u91 Z1427 91),Z7116,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2593 u98 98) u118 118),(R Z7497 u85 85),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3496⟩,⟨⟨(R u8 Z785 8),(R Z6272 u110 110),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1606,Z7211,Z1606,Z1606⟩,⟨(R Z2776 u38 38),(R (R Z7592 u85 85) u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z5082,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1047,Z6514,Z1047,Z1047⟩,⟨Z2126,(R Z7345 u104 104),Z2126,Z2126⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7703,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z462,Z5432,Z462,Z462⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7063,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2418,Z7433,Z2418,Z2418⟩,⟨Z3285,(R Z7813 u104 104),Z3285,Z3285⟩⟩,⟨⟨Z683,Z5805,Z683,Z683⟩,⟨(R Z1499 u85 85),(R (R Z7134 u98 98) u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2645,Z7520,Z2645,Z2645⟩,Z3574⟩,⟨⟨(R Z825 u72 72),(R Z6312 u98 98),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1650,Z7237,Z1650,Z1650⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7618 u85 85) u110 110),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩,Z3824⟩⟩,⟨⟨⟨(R u8 (R u4 Z147 4) 8),Z5127,(R u8 (R u4 Z147 4) 8),(R u8 (R u4 Z147 4) 8)⟩,⟨Z1132,(R Z6570 u104 104),Z1132,Z1132⟩,⟨(R u108 Z2203 108),(R Z7372 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3173,(R Z7730 u118 118),Z3173,Z3173⟩⟩,⟨⟨Z508,Z5488,Z508,Z508⟩,⟨Z1353,Z7080,Z1353,Z1353⟩,⟨Z2451,(R Z7451 u98 98),Z2451,Z2451⟩,Z3327⟩,⟨⟨Z726,Z6112,Z726,Z726⟩,⟨Z1517,(R Z7167 u118 118),Z1517,Z1517⟩,⟨Z2668,(R Z7544 u104 104),Z2668,Z2668⟩,Z3641⟩,⟨⟨Z898,Z6358,Z898,Z898⟩,⟨Z1788,(R (R Z7269 u104 104) u118 118),Z1788,Z1788⟩,⟨Z2872,(R Z7640 u118 118),Z2872,Z2872⟩,Z4107⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5174,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1184,(R Z6623 u104 104),Z1184,Z1184⟩,⟨(R u108 Z2271 108),(R Z7396 u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3241,(R (R (R Z7756 u98 98) u110 110) u118 118),Z3241,Z3241⟩⟩,⟨⟨(R u4 Z576 4),Z5639,(R u4 Z576 4),(R u4 Z576 4)⟩,⟨(R u91 Z1389 91),(R Z7098 u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2548,(R Z7475 u110 110),Z2548,Z2548⟩,Z3420⟩,⟨⟨Z764,(R Z6182 u85 85),Z764,Z764⟩,⟨Z1552,Z7191,Z1552,Z1552⟩,⟨Z2698,(R (R Z7572 u85 85) u110 110),Z2698,Z2698⟩,Z3713⟩,⟨⟨(R u27 Z941 27),(R (R Z6420 u85 85) u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1852 108),(R Z7299 u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u57 Z2929 57),(R (R Z7661 u104 104) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5015,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1022,(R Z6482 u118 118),Z1022,Z1022⟩,⟨(R u8 Z2020 8),(R Z7327 u85 85),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u121 Z2977 121),(R Z7688 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z406,Z5367,Z406,Z406⟩,⟨Z1234,Z7049,Z1234,Z1234⟩,⟨(R Z2351 u38 38),(R (R Z7420 u85 85) u118 118),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3272,(R Z7794 u118 118),Z3272,Z3272⟩⟩,⟨⟨(R Z665 u69 69),Z5770,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1446,(R Z7120 u104 104),Z1446,Z1446⟩,⟨Z2613,Z7503,Z2613,Z2613⟩,Z3521⟩,⟨⟨(R u8 Z791 8),Z6296,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1628,(R (R Z7219 u85 85) u104 104),Z1628,Z1628⟩,⟨Z2806,(R (R Z7596 u85 85) u98 98),Z2806,Z2806⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5089,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1067,Z6526,Z1067,Z1067⟩,⟨Z2137,Z7351,Z2137,Z2137⟩,⟨Z3096,(R Z7708 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z482,Z5443,Z482,Z482⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7067,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7438 u110 110),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3305,(R Z7817 u104 104),Z3305,Z3305⟩⟩,⟨⟨Z698,Z5847,Z698,Z698⟩,⟨Z1503,(R (R Z7146 u104 104) u110 110),Z1503,Z1503⟩,⟨Z2649,(R (R Z7525 u98 98) u110 110),Z2649,Z2649⟩,Z3602⟩,⟨⟨(R Z829 u72 72),(R Z6319 u104 104),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1655,Z7243,Z1655,Z1655⟩,⟨(R (R Z2858 u103 103) u117 117),(R (R Z7622 u85 85) u110 110),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z5134,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R Z6605 u104 104) u110 110),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u108 Z2251 108),(R Z7376 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3188,(R Z7736 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u27 Z518 27),Z5506,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1357,Z7084,Z1357,Z1357⟩,⟨(R u108 Z2468 108),Z7456,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3359⟩,⟨⟨Z749,(R Z6130 u98 98),Z749,Z749⟩,⟨Z1524,Z7173,Z1524,Z1524⟩,⟨Z2678,(R (R Z7554 u110 110) u118 118),Z2678,Z2678⟩,Z3649⟩,⟨⟨Z906,Z6366,Z906,Z906⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7280 u110 110) u118 118),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2876,(R (R Z7646 u98 98) u110 110),Z2876,Z2876⟩,Z4153⟩⟩,⟨⟨⟨Z326,Z5179,Z326,Z326⟩,⟨(R Z1196 u85 85),(R (R Z6662 u110 110) u118 118),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2278 37),(R Z7401 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3251,(R (R Z7763 u98 98) u118 118),Z3251,Z3251⟩⟩,⟨⟨(R u108 Z595 108),Z5666,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1394,(R Z7103 u85 85),Z1394,Z1394⟩,⟨Z2557,(R Z7480 u118 118),Z2557,Z2557⟩,Z3441⟩,⟨⟨Z770,(R Z6202 u104 104),Z770,Z770⟩,⟨(R u27 Z1566 27),(R Z7196 u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2712 37),(R Z7577 u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3745⟩,⟨⟨(R u91 Z973 91),(R (R Z6438 u85 85) u118 118),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),(R Z7304 u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2933 121),(R Z7665 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4953,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z985,(R Z6456 u98 98),Z985,Z985⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7312 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7676 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5190,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1206,Z6710,Z1206,Z1206⟩,⟨(R u37 Z2294 37),Z7407,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3259,(R Z7772 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u108 Z610 108),Z5715,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1404 27),(R Z7108 u98 98),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2563,(R Z7486 u118 118),Z2563,Z2563⟩,Z3449⟩,⟨⟨Z776,Z6234,Z776,Z776⟩,⟨(R u91 Z1590 91),Z7201,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2758,(R Z7584 u85 85),Z2758,Z2758⟩,Z3752⟩⟩,⟨⟨⟨Z35,Z5052,Z35,Z35⟩,⟨(R Z1038 u68 68),(R Z6496 u98 98),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u121 Z2093 121),(R Z7335 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),(R (R Z7694 u98 98) u118 118),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z429,Z5399,Z429,Z429⟩,⟨(R Z1248 u72 72),Z7054,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2385,Z7425,Z2385,Z2385⟩,⟨Z3277,(R (R Z7806 u104 104) u110 110),Z3277,Z3277⟩⟩,⟨⟨Z671,Z5776,Z671,Z671⟩,⟨Z1461,Z7126,Z1461,Z1461⟩,⟨Z2627,Z7510,Z2627,Z2627⟩,Z3540⟩,⟨⟨Z804,Z6305,Z804,Z804⟩,⟨Z1643,(R Z7225 u85 85),Z1643,Z1643⟩,⟨Z2824,(R Z7603 u85 85),Z2824,Z2824⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5095,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1099,(R (R Z6539 u98 98) u104 104),Z1099,Z1099⟩,⟨Z2170,(R Z7357 u98 98),Z2170,Z2170⟩,⟨(R u121 Z3132 121),(R (R Z7720 u110 110) u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z495,Z5463,Z495,Z495⟩,⟨Z1329,(R Z7072 u98 98),Z1329,Z1329⟩,⟨Z2438,Z7443,Z2438,Z2438⟩,⟨Z3315,(R (R Z7837 u110 110) u118 118),Z3315,Z3315⟩⟩,⟨⟨(R u70 Z705 70),Z5852,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1508,(R Z7151 u104 104),Z1508,Z1508⟩,⟨Z2658,(R Z7530 u98 98),Z2658,Z2658⟩,Z3615⟩,⟨⟨(R u65 Z859 65),(R Z6339 u118 118),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1733 u38 38),(R (R Z7254 u98 98) u118 118),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2863,(R (R Z7630 u85 85) u118 118),Z2863,Z2863⟩,Z3866⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5146,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1163,(R Z6612 u104 104),Z1163,Z1163⟩,⟨(R u108 Z2259 108),(R Z7387 u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3209 u110 110) u118 118),(R (R Z7743 u98 98) u104 104),(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨(R u91 Z554 91),Z5587,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),Z7090,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2511,(R (R Z7462 u104 104) u110 110),Z2511,Z2511⟩,Z3390⟩,⟨⟨Z755,(R Z6157 u118 118),Z755,Z755⟩,⟨Z1539,(R Z7180 u104 104),Z1539,Z1539⟩,⟨Z2686,Z7559,Z2686,Z2686⟩,Z3668⟩,⟨⟨Z927,Z6394,Z927,Z927⟩,⟨(R u4 Z1822 4),(R Z7291 u118 118),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2894,(R Z7651 u98 98),Z2894,Z2894⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4960,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1002,(R Z6463 u104 104),Z1002,Z1002⟩,⟨(R u37 Z1962 37),(R Z7317 u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2944 121),Z7680,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 (R u4 Z360 4) 8),Z5233,(R u8 (R u4 Z360 4) 8),(R u8 (R u4 Z360 4) 8)⟩,⟨(R u8 Z1218 8),(R Z7040 u85 85),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2335,(R Z7412 u85 85),Z2335,Z2335⟩,⟨Z3264,(R Z7782 u110 110),Z3264,Z3264⟩⟩,⟨⟨Z639,Z5736,Z639,Z639⟩,⟨(R u91 Z1424 91),Z7113,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2589 u118 118),(R (R Z7491 u85 85) u98 98),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3488⟩,⟨⟨Z781,(R Z6262 u104 104),Z781,Z781⟩,⟨(R u91 Z1597 91),(R Z7207 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2766,(R (R Z7588 u85 85) u98 98),Z2766,Z2766⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5071,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1043,(R Z6504 u104 104),Z1043,Z1043⟩,⟨Z2117,Z7341,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7699 u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z450 65),Z5406,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1252 u72 72),(R Z7058 u98 98),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2403,Z7430,Z2403,Z2403⟩,⟨Z3282,(R Z7810 u104 104),Z3282,Z3282⟩⟩,⟨⟨Z677,Z5780,Z677,Z677⟩,⟨Z1483,(R (R Z7131 u98 98) u110 110),Z1483,Z1483⟩,⟨Z2641,Z7517,Z2641,Z2641⟩,Z3566⟩,⟨⟨Z816,(R Z6309 u98 98),Z816,Z816⟩,⟨Z1647,Z7233,Z1647,Z1647⟩,⟨Z2831,(R (R (R Z7609 u85 85) u104 104) u118 118),Z2831,Z2831⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5115,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,(R (R Z6558 u98 98) u118 118),Z1108,Z1108⟩,⟨(R u108 Z2197 108),(R Z7362 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3158,(R Z7724 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z504,Z5471,Z504,Z504⟩,⟨Z1347,Z7077,Z1347,Z1347⟩,⟨Z2445,(R Z7448 u98 98),Z2445,Z2445⟩,⟨Z3321,(R Z7852 u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u70 Z714 70),Z5858,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1513,(R Z7162 u110 110),Z1513,Z1513⟩,⟨Z2662,(R Z7541 u104 104),Z2662,Z2662⟩,Z3635⟩,⟨⟨Z885,Z6346,Z885,Z885⟩,⟨Z1765,(R (R Z7266 u104 104) u110 110),Z1765,Z1765⟩,⟨Z2868,(R Z7635 u104 104),Z2868,Z2868⟩,Z3882⟩⟩,⟨⟨⟨(R u102 (R u70 Z293 70) 102),Z5159,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨Z1181,(R (R Z6620 u104 104) u118 118),Z1181,Z1181⟩,⟨(R u108 Z2267 108),Z7391,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3233,(R (R Z7747 u98 98) u104 104),Z3233,Z3233⟩⟩,⟨⟨Z565,Z5606,Z565,Z565⟩,⟨(R u91 Z1385 91),Z7094,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7466 u104 104),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3415⟩,⟨⟨Z760,Z6162,Z760,Z760⟩,⟨Z1549,Z7188,Z1549,Z1549⟩,⟨Z2694,(R Z7564 u118 118),Z2694,Z2694⟩,Z3691⟩,⟨⟨Z933,(R Z6406 u85 85),Z933,Z933⟩,⟨(R u4 Z1831 4),Z7296,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2909 u104 104) u118 118),(R Z7657 u118 118),(R (R Z2909 u104 104) u118 118),(R (R Z2909 u104 104) u118 118)⟩,Z4665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5000,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1011,Z6474,Z1011,Z1011⟩,⟨(R u37 Z1972 37),(R (R Z7322 u85 85) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2956 57),(R Z7685 u118 118),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u8 (R u4 Z371 4) 8),Z5340,(R u8 (R u4 Z371 4) 8),(R u8 (R u4 Z371 4) 8)⟩,⟨Z1228,(R Z7045 u104 104),Z1228,Z1228⟩,⟨Z2345,(R (R Z7417 u85 85) u110 110),Z2345,Z2345⟩,⟨Z3269,(R Z7788 u118 118),Z3269,Z3269⟩⟩,⟨⟨Z644,Z5749,Z644,Z644⟩,⟨(R u91 Z1428 91),Z7117,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2594,(R Z7499 u85 85),Z2594,Z2594⟩,Z3509⟩,⟨⟨(R u8 Z786 8),(R Z6282 u118 118),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1621,Z7213,Z1621,Z1621⟩,⟨(R Z2777 u38 38),(R (R Z7593 u85 85) u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3764⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z5084,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1063,Z6516,Z1063,Z1063⟩,⟨Z2134,(R Z7347 u110 110),Z2134,Z2134⟩,⟨Z3052,Z7704,Z3052,Z3052⟩⟩,⟨⟨Z478,Z5433,Z478,Z478⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7064,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2427,(R Z7434 u98 98),Z2427,Z2427⟩,⟨Z3288,(R Z7814 u104 104),Z3288,Z3288⟩⟩,⟨⟨Z684,Z5821,Z684,Z684⟩,⟨Z1500,(R Z7135 u98 98),Z1500,Z1500⟩,⟨Z2646,Z7521,Z2646,Z2646⟩,Z3575⟩,⟨⟨Z826,Z6316,Z826,Z826⟩,⟨Z1651,(R Z7238 u98 98),Z1651,Z1651⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7619 u85 85) u110 110),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩,Z3825⟩⟩,⟨⟨⟨(R u8 (R u4 Z148 4) 8),Z5128,(R u8 (R u4 Z148 4) 8),(R u8 (R u4 Z148 4) 8)⟩,⟨(R u70 Z1133 70),(R Z6571 u104 104),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u108 Z2205 108),(R Z7373 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3174,(R Z7731 u118 118),Z3174,Z3174⟩⟩,⟨⟨Z509,Z5492,Z509,Z509⟩,⟨Z1354,Z7081,Z1354,Z1354⟩,⟨Z2455,(R Z7452 u98 98),Z2455,Z2455⟩,Z3341⟩,⟨⟨Z728,Z6114,Z728,Z728⟩,⟨Z1518,Z7169,Z1518,Z1518⟩,⟨Z2670,(R Z7545 u104 104),Z2670,Z2670⟩,Z3642⟩,⟨⟨Z901,Z6360,Z901,Z901⟩,⟨Z1791,(R Z7270 u104 104),Z1791,Z1791⟩,⟨Z2873,Z7642,Z2873,Z2873⟩,Z4131⟩⟩,⟨⟨⟨(R u8 Z309 8),Z5175,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1193,(R Z6624 u104 104),Z1193,Z1193⟩,⟨(R u108 Z2272 108),(R Z7398 u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3245,(R (R Z7757 u98 98) u110 110),Z3245,Z3245⟩⟩,⟨⟨Z577,Z5648,Z577,Z577⟩,⟨(R u91 Z1390 91),(R (R Z7099 u85 85) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2551,(R (R Z7476 u110 110) u118 118),Z2551,Z2551⟩,Z3432⟩,⟨⟨Z765,Z6186,Z765,Z765⟩,⟨(R u27 Z1558 27),(R Z7192 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2699,(R Z7573 u85 85),Z2699,Z2699⟩,Z3716⟩,⟨⟨(R u27 Z954 27),(R (R Z6426 u85 85) u110 110),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),(R Z7301 u110 110),(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u121 Z2930 121),(R Z7662 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5019,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,(R Z6484 u118 118),Z1026,Z1026⟩,⟨(R u8 Z2021 8),(R Z7328 u85 85),(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R u121 Z2978 121),(R (R Z7689 u98 98) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u1 Z408 1),Z5376,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1236,(R Z7050 u118 118),Z1236,Z1236⟩,⟨(R Z2353 u38 38),(R Z7421 u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3273,(R Z7795 u118 118),Z3273,Z3273⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5772,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1447,(R Z7122 u110 110),Z1447,Z1447⟩,⟨Z2616,(R Z7504 u104 104),Z2616,Z2616⟩,Z3522⟩,⟨⟨(R u8 Z792 8),(R Z6298 u85 85),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1631,(R (R Z7221 u85 85) u110 110),Z1631,Z1631⟩,⟨Z2807,(R (R Z7597 u85 85) u104 104),Z2807,Z2807⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5090,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1068,(R Z6534 u98 98),Z1068,Z1068⟩,⟨(R Z2140 u44 44),Z7352,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u108 Z3097 108),(R (R Z7709 u104 104) u118 118),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z484,Z5452,Z484,Z484⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7068,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2433 u103 103),Z7439,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3311,(R Z7833 u110 110),Z3311,Z3311⟩⟩,⟨⟨(R u70 Z699 70),Z5848,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1504,(R Z7147 u104 104),Z1504,Z1504⟩,⟨Z2650,(R Z7526 u98 98),Z2650,Z2650⟩,Z3603⟩,⟨⟨Z830,(R Z6320 u104 104),Z830,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7246,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2859,(R Z7623 u85 85),Z2859,Z2859⟩,Z3840⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),Z5135,(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨Z1148,(R (R Z6606 u104 104) u110 110),Z1148,Z1148⟩,⟨(R u108 Z2253 108),(R Z7383 u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3197,(R Z7737 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u27 Z522 27),Z5507,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1358,(R Z7085 u98 98),Z1358,Z1358⟩,⟨Z2471,Z7457,Z2471,Z2471⟩,Z3382⟩,⟨⟨Z751,(R Z6132 u98 98),Z751,Z751⟩,⟨Z1526,Z7174,Z1526,Z1526⟩,⟨Z2679,(R Z7555 u110 110),Z2679,Z2679⟩,Z3661⟩,⟨⟨Z907,(R Z6370 u104 104),Z907,Z907⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7284 u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2878,(R Z7647 u98 98),Z2878,Z2878⟩,Z4161⟩⟩,⟨⟨⟨Z343,Z5180,Z343,Z343⟩,⟨(R Z1197 u85 85),(R (R Z6663 u110 110) u118 118),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2281 37),Z7402,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3252,(R (R Z7766 u98 98) u118 118),Z3252,Z3252⟩⟩,⟨⟨(R u108 Z598 108),Z5670,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1395 27),(R (R Z7104 u85 85) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2558,Z7481,Z2558,Z2558⟩,Z3443⟩,⟨⟨Z772,(R Z6204 u104 104),Z772,Z772⟩,⟨(R u91 Z1580 91),Z7197,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2716 37),(R (R Z7578 u85 85) u98 98),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3746⟩,⟨⟨(R u91 Z977 91),(R (R Z6440 u85 85) u118 118),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1881 37),Z7305,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2934 121),(R Z7666 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4954,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,Z6458,Z989,Z989⟩,⟨(R u37 Z1959 37),(R Z7314 u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2941 121),(R Z7677 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5191,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1208,Z7037,Z1208,Z1208⟩,⟨(R u37 Z2296 37),(R Z7408 u118 118),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3260,(R (R Z7773 u104 104) u118 118),Z3260,Z3260⟩⟩,⟨⟨(R Z612 u68 68),Z5732,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1421 91),Z7109,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2571,(R Z7487 u118 118),Z2571,Z2571⟩,Z3467⟩,⟨⟨Z777,Z6236,Z777,Z777⟩,⟨(R u91 Z1591 91),(R Z7202 u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2760,(R (R Z7585 u85 85) u118 118),Z2760,Z2760⟩,Z3754⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5054,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1039 u68 68),(R Z6501 u104 104),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u121 Z2100 121),(R Z7337 u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7695 u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z437 65),Z5401,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1249,(R Z7055 u85 85),Z1249,Z1249⟩,⟨Z2389,(R Z7426 u104 104),Z2389,Z2389⟩,⟨Z3278,(R (R Z7807 u104 104) u110 110),Z3278,Z3278⟩⟩,⟨⟨Z672,Z5777,Z672,Z672⟩,⟨Z1467,Z7127,Z1467,Z1467⟩,⟨Z2630,(R Z7512 u98 98),Z2630,Z2630⟩,Z3546⟩,⟨⟨Z806,Z6306,Z806,Z806⟩,⟨Z1644,(R Z7228 u98 98),Z1644,Z1644⟩,⟨Z2827,(R (R (R Z7606 u85 85) u104 104) u110 110),Z2827,Z2827⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5096,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1100,(R (R Z6540 u98 98) u104 104),Z1100,Z1100⟩,⟨Z2181,(R Z7358 u98 98),Z2181,Z2181⟩,⟨(R u121 Z3138 121),(R Z7721 u110 110),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z496,Z5464,Z496,Z496⟩,⟨Z1330,Z7073,Z1330,Z1330⟩,⟨Z2439,(R Z7444 u98 98),Z2439,Z2439⟩,⟨Z3316,(R (R Z7840 u110 110) u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u70 Z708 70),Z5853,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1509,(R Z7159 u110 110),Z1509,Z1509⟩,⟨Z2659,(R Z7531 u104 104),Z2659,Z2659⟩,Z3620⟩,⟨⟨(R u65 Z866 65),(R Z6340 u118 118),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1734 u38 38),(R Z7255 u98 98),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2864,(R (R Z7631 u85 85) u118 118),Z2864,Z2864⟩,Z3868⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5151,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1164,(R Z6614 u104 104),Z1164,Z1164⟩,⟨(R u108 Z2260 108),Z7388,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R (R Z3210 u110 110) u118 118),(R (R Z7744 u98 98) u104 104),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R u91 Z555 91),Z5592,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),Z7091,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2516 121),(R Z7463 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3410⟩,⟨⟨Z757,(R Z6158 u118 118),Z757,Z757⟩,⟨Z1541,(R Z7182 u110 110),Z1541,Z1541⟩,⟨Z2690,Z7560,Z2690,Z2690⟩,Z3670⟩,⟨⟨Z930,Z6398,Z930,Z930⟩,⟨(R u4 Z1825 4),Z7293,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2903,(R Z7652 u104 104),Z2903,Z2903⟩,Z4361⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4964,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z1003 4),(R Z6464 u104 104),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u37 Z1969 37),Z7318,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2945 121),Z7681,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z361 8),Z5266,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1220 8),Z7041,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2339,(R (R Z7413 u85 85) u98 98),Z2339,Z2339⟩,⟨Z3265,(R Z7783 u110 110),Z3265,Z3265⟩⟩,⟨⟨Z640,Z5737,Z640,Z640⟩,⟨(R u91 Z1425 91),Z7114,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2590 u98 98) u118 118),(R (R Z7493 u85 85) u104 104),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3491⟩,⟨⟨Z783,(R Z6264 u104 104),Z783,Z783⟩,⟨(R u91 Z1598 91),(R Z7209 u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2771,(R (R (R Z7589 u85 85) u98 98) u104 104),Z2771,Z2771⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5073,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z6510 u110 110),Z1044,Z1044⟩,⟨Z2122,Z7342,Z2122,Z2122⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7700,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z455,Z5427,Z455,Z455⟩,⟨(R Z1253 u72 72),(R Z7060 u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2404,(R Z7431 u118 118),Z2404,Z2404⟩,⟨Z3283,(R Z7811 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z678,Z5783,Z678,Z678⟩,⟨(R Z1494 u85 85),(R Z7132 u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2642,Z7518,Z2642,Z2642⟩,Z3568⟩,⟨⟨Z819,(R Z6310 u98 98),Z819,Z819⟩,⟨Z1648,(R Z7235 u118 118),Z1648,Z1648⟩,⟨Z2839,(R (R Z7610 u85 85) u104 104),Z2839,Z2839⟩,Z3822⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5116,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1110,(R (R Z6560 u98 98) u118 118),Z1110,Z1110⟩,⟨(R u108 Z2198 108),(R Z7364 u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3166,Z7725,Z3166,Z3166⟩⟩,⟨⟨Z506,Z5474,Z506,Z506⟩,⟨Z1350,Z7078,Z1350,Z1350⟩,⟨Z2449,(R Z7449 u98 98),Z2449,Z2449⟩,Z3325⟩,⟨⟨(R Z720 u110 110),Z5863,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1514,Z7163,Z1514,Z1514⟩,⟨Z2664,(R Z7542 u104 104),Z2664,Z2664⟩,Z3637⟩,⟨⟨Z888,(R Z6350 u85 85),Z888,Z888⟩,⟨Z1773,(R Z7267 u104 104),Z1773,Z1773⟩,⟨Z2870,(R Z7637 u110 110),Z2870,Z2870⟩,Z3887⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),Z5163,(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1182,(R Z6621 u104 104),Z1182,Z1182⟩,⟨(R u108 Z2269 108),(R Z7392 u118 118),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3239,(R (R Z7754 u98 98) u110 110),Z3239,Z3239⟩⟩,⟨⟨Z566,Z5611,Z566,Z566⟩,⟨(R u91 Z1387 91),(R Z7095 u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2541,(R Z7467 u104 104),Z2541,Z2541⟩,Z3417⟩,⟨⟨Z761,Z6176,Z761,Z761⟩,⟨Z1550,(R Z7189 u85 85),Z1550,Z1550⟩,⟨Z2695,(R (R Z7568 u85 85) u98 98),Z2695,Z2695⟩,Z3692⟩,⟨⟨Z934,(R (R Z6412 u85 85) u98 98),Z934,Z934⟩,⟨(R u4 Z1834 4),(R Z7297 u98 98),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2911 u104 104) u118 118),Z7658,(R (R Z2911 u104 104) u118 118),(R (R Z2911 u104 104) u118 118)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5005,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1016,Z6476,Z1016,Z1016⟩,⟨(R u37 Z1973 37),(R (R Z7324 u85 85) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2973 121),(R Z7686 u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u8 (R u4 Z372 4) 8),Z5361,(R u8 (R u4 Z372 4) 8),(R u8 (R u4 Z372 4) 8)⟩,⟨Z1229,(R Z7047 u110 110),Z1229,Z1229⟩,⟨Z2348,(R Z7418 u85 85),Z2348,Z2348⟩,⟨Z3270,Z7789,Z3270,Z3270⟩⟩,⟨⟨Z645,Z5751,Z645,Z645⟩,⟨(R u91 Z1429 91),(R Z7118 u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2595,(R Z7500 u85 85),Z2595,Z2595⟩,Z3517⟩,⟨⟨Z787,Z6286,Z787,Z787⟩,⟨Z1622,(R Z7215 u85 85),Z1622,Z1622⟩,⟨(R Z2778 u38 38),(R (R (R Z7594 u85 85) u98 98) u118 118),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5085,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,(R Z6522 u118 118),Z1065,Z1065⟩,⟨Z2135,Z7348,Z2135,Z2135⟩,⟨(R u108 Z3092 108),(R (R Z7706 u104 104) u110 110),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z480,Z5436,Z480,Z480⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7065 u118 118),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2429 u103 103) u109 109),Z7435,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3297,(R (R Z7815 u104 104) u118 118),Z3297,Z3297⟩⟩,⟨⟨Z687,Z5841,Z687,Z687⟩,⟨Z1501,(R Z7136 u98 98),Z1501,Z1501⟩,⟨Z2647,(R Z7522 u98 98),Z2647,Z2647⟩,Z3593⟩,⟨⟨(R Z827 u72 72),(R Z6317 u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1652,(R Z7240 u104 104),Z1652,Z1652⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R (R Z7620 u85 85) u110 110) u118 118),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z149 4),Z5130,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u70 Z1135 70),(R Z6572 u104 104),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2222,(R (R Z7374 u104 104) u118 118),Z2222,Z2222⟩,⟨Z3175,(R (R Z7733 u98 98) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z510,Z5497,Z510,Z510⟩,⟨Z1355,(R Z7082 u85 85),Z1355,Z1355⟩,⟨(R Z2460 u44 44),(R Z7453 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3351⟩,⟨⟨Z733,(R Z6118 u85 85),Z733,Z733⟩,⟨Z1519,(R Z7170 u118 118),Z1519,Z1519⟩,⟨Z2674,(R Z7552 u110 110),Z2674,Z2674⟩,Z3644⟩,⟨⟨Z904,(R Z6362 u98 98),Z904,Z904⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7271 u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2874,(R Z7643 u98 98),Z2874,Z2874⟩,Z4135⟩⟩,⟨⟨⟨(R u8 Z310 8),Z5176,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1194,(R Z6626 u104 104),Z1194,Z1194⟩,⟨(R u108 Z2274 108),Z7399,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3246,(R (R Z7760 u98 98) u118 118),Z3246,Z3246⟩⟩,⟨⟨(R Z588 u44 44),Z5661,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1391 91),(R (R Z7101 u85 85) u110 110),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2553,(R Z7477 u110 110),Z2553,Z2553⟩,Z3433⟩,⟨⟨Z766,Z6190,Z766,Z766⟩,⟨(R u27 Z1564 27),Z7193,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2703 37),(R (R Z7575 u85 85) u118 118),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3742⟩,⟨⟨(R u91 Z967 91),(R (R Z6428 u85 85) u110 110),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),Z7302,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 Z2931 121),(R Z7663 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5038,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1028,Z6486,Z1028,Z1028⟩,⟨(R u8 Z2031 8),(R (R Z7329 u85 85) u118 118),(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨(R u121 Z2979 121),(R (R Z7691 u98 98) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z411 1),Z5377,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1240,Z7051,Z1240,Z1240⟩,⟨(R Z2354 u38 38),(R Z7422 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3274,(R (R Z7803 u104 104) u110 110),Z3274,Z3274⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5773,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1449,Z7123,Z1449,Z1449⟩,⟨Z2621,(R Z7506 u110 110),Z2621,Z2621⟩,Z3524⟩,⟨⟨(R u8 Z794 8),(R Z6300 u85 85),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1640,(R Z7222 u85 85),Z1640,Z1640⟩,⟨Z2813,(R (R Z7599 u85 85) u110 110),Z2813,Z2813⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5091,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1095,(R Z6536 u98 98),Z1095,Z1095⟩,⟨(R u108 Z2147 108),(R Z7353 u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u108 Z3098 108),(R Z7710 u104 104),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨Z485,Z5453,Z485,Z485⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7069 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2434 u103 103) u109 109),Z7440,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3312,(R (R Z7834 u110 110) u118 118),Z3312,Z3312⟩⟩,⟨⟨Z700,Z5849,Z700,Z700⟩,⟨Z1505,(R Z7148 u104 104),Z1505,Z1505⟩,⟨Z2652,(R Z7527 u98 98),Z2652,Z2652⟩,Z3604⟩,⟨⟨(R u1 Z836 1),(R Z6328 u110 110),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7247,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2860,(R (R Z7624 u85 85) u118 118),Z2860,Z2860⟩,Z3841⟩⟩,⟨⟨⟨(R u8 (R u4 Z160 4) 8),Z5136,(R u8 (R u4 Z160 4) 8),(R u8 (R u4 Z160 4) 8)⟩,⟨Z1151,(R (R Z6607 u104 104) u110 110),Z1151,Z1151⟩,⟨(R u108 Z2254 108),(R Z7384 u110 110),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R Z7738 u98 98) u118 118),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u27 Z528 27),Z5508,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1377 27),Z7086,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2480 108),(R Z7458 u118 118),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3384⟩,⟨⟨Z752,(R Z6138 u104 104),Z752,Z752⟩,⟨Z1527,(R Z7175 u85 85),Z1527,Z1527⟩,⟨Z2680,(R Z7556 u110 110),Z2680,Z2680⟩,Z3663⟩,⟨⟨Z908,(R Z6372 u104 104),Z908,Z908⟩,⟨Z1818,Z7285,Z1818,Z1818⟩,⟨Z2879,(R Z7648 u98 98),Z2879,Z2879⟩,Z4183⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z5181,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1198 u85 85),(R (R Z6664 u110 110) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2284 37),(R Z7403 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3253,(R (R Z7767 u98 98) u118 118),Z3253,Z3253⟩⟩,⟨⟨Z603,Z5691,Z603,Z603⟩,⟨(R u27 Z1396 27),(R Z7105 u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2559,Z7482,Z2559,Z2559⟩,Z3445⟩,⟨⟨Z773,(R Z6210 u110 110),Z773,Z773⟩,⟨(R u91 Z1584 91),Z7198,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2719 37),(R (R Z7580 u85 85) u104 104),(R u37 Z2719 37),(R u37 Z2719 37)⟩,Z3747⟩,⟨⟨(R u91 Z979 91),(R Z6442 u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1882 37),Z7306,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u121 Z2935 121),(R Z7673 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4955,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z992 4),(R Z6461 u104 104),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u37 Z1960 37),Z7315,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2942 121),Z7678,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 (R u4 Z358 4) 8),Z5192,(R u8 (R u4 Z358 4) 8),(R u8 (R u4 Z358 4) 8)⟩,⟨Z1210,Z7038,Z1210,Z1210⟩,⟨Z2330,Z7409,Z2330,Z2330⟩,⟨Z3262,(R Z7774 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z618,Z5734,Z618,Z618⟩,⟨(R u91 Z1422 91),(R Z7110 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2582,(R Z7489 u85 85),Z2582,Z2582⟩,Z3469⟩,⟨⟨Z778,Z6238,Z778,Z778⟩,⟨(R u91 Z1592 91),(R Z7205 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2762,(R Z7586 u85 85),Z2762,Z2762⟩,Z3755⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z5056,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1040 u68 68),(R Z6502 u104 104),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u121 Z2106 121),Z7338,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7696 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u65 Z441 65),Z5402,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1250 u72 72),Z7056,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2391,(R Z7428 u110 110),Z2391,Z2391⟩,⟨Z3279,(R Z7808 u104 104),Z3279,Z3279⟩⟩,⟨⟨Z674,Z5778,Z674,Z674⟩,⟨Z1470,(R Z7128 u98 98),Z1470,Z1470⟩,⟨Z2633,(R Z7514 u104 104),Z2633,Z2633⟩,Z3563⟩,⟨⟨Z807,Z6307,Z807,Z807⟩,⟨Z1645,(R Z7230 u104 104),Z1645,Z1645⟩,⟨Z2829,(R (R Z7607 u85 85) u104 104),Z2829,Z2829⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5098,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,(R (R Z6546 u98 98) u110 110),Z1102,Z1102⟩,⟨Z2188,(R (R Z7359 u98 98) u118 118),Z2188,Z2188⟩,⟨(R u121 Z3144 121),(R Z7722 u110 110),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z497,Z5467,Z497,Z497⟩,⟨Z1344,(R Z7074 u104 104),Z1344,Z1344⟩,⟨Z2443,(R (R Z7445 u98 98) u104 104),Z2443,Z2443⟩,⟨Z3317,(R Z7846 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z709,Z5854,Z709,Z709⟩,⟨Z1511,(R (R Z7160 u110 110) u118 118),Z1511,Z1511⟩,⟨Z2660,(R Z7533 u110 110),Z2660,Z2660⟩,Z3632⟩,⟨⟨(R Z878 u85 85),Z6341,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1735 u38 38),(R Z7257 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2865,(R Z7633 u98 98),Z2865,Z2865⟩,Z3875⟩⟩,⟨⟨⟨(R u102 (R u70 Z291 70) 102),Z5153,(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1173,(R Z6616 u104 104),Z1173,Z1173⟩,⟨(R u108 Z2261 108),(R Z7389 u118 118),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3211,(R (R (R Z7745 u98 98) u104 104) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z557 91),Z5594,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),(R Z7092 u118 118),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2523 121),(R Z7464 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3412⟩,⟨⟨Z758,(R Z6159 u118 118),Z758,Z758⟩,⟨Z1547,Z7183,Z1547,Z1547⟩,⟨Z2692,(R Z7561 u118 118),Z2692,Z2692⟩,Z3689⟩,⟨⟨Z931,(R Z6402 u85 85),Z931,Z931⟩,⟨(R u4 Z1828 4),(R Z7294 u85 85),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7654 u110 110),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4969,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z1005 4),(R Z6470 u110 110),(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u37 Z1970 37),(R Z7320 u85 85),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2953 57),(R Z7682 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u8 Z363 8),Z5296,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1221 8),Z7042,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2341,(R Z7414 u85 85),Z2341,Z2341⟩,⟨Z3267,(R (R Z7784 u110 110) u118 118),Z3267,Z3267⟩⟩,⟨⟨Z642,Z5747,Z642,Z642⟩,⟨(R u91 Z1426 91),(R Z7115 u118 118),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7495 u85 85) u110 110),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3495⟩,⟨⟨Z784,(R Z6270 u110 110),Z784,Z784⟩,⟨Z1603,Z7210,Z1603,Z1603⟩,⟨(R Z2774 u38 38),(R (R (R Z7591 u85 85) u98 98) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5078,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R Z6512 u110 110),Z1046,Z1046⟩,⟨Z2124,(R Z7343 u98 98),Z2124,Z2124⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7702 u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z459,Z5431,Z459,Z459⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7062 u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2406,Z7432,Z2406,Z2406⟩,⟨Z3284,(R (R Z7812 u104 104) u118 118),Z3284,Z3284⟩⟩,⟨⟨Z681,Z5796,Z681,Z681⟩,⟨(R Z1495 u85 85),(R Z7133 u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2644,(R Z7519 u118 118),Z2644,Z2644⟩,Z3572⟩,⟨⟨(R Z824 u72 72),(R Z6311 u98 98),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1649,Z7236,Z1649,Z1649⟩,⟨Z2841,(R (R Z7611 u85 85) u104 104),Z2841,Z2841⟩,Z3823⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z5125,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,⟨Z1113,(R Z6566 u98 98),Z1113,Z1113⟩,⟨(R u108 Z2201 108),(R (R Z7371 u104 104) u110 110),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨Z3172,(R Z7727 u118 118),Z3172,Z3172⟩⟩,⟨⟨Z507,Z5479,Z507,Z507⟩,⟨Z1352,(R Z7079 u118 118),Z1352,Z1352⟩,⟨Z2450,(R (R Z7450 u98 98) u118 118),Z2450,Z2450⟩,Z3326⟩,⟨⟨Z724,Z5870,Z724,Z724⟩,⟨Z1515,(R Z7164 u118 118),Z1515,Z1515⟩,⟨Z2665,(R (R Z7543 u104 104) u118 118),Z2665,Z2665⟩,Z3639⟩,⟨⟨Z894,Z6354,Z894,Z894⟩,⟨Z1787,(R Z7268 u104 104),Z1787,Z1787⟩,⟨Z2871,Z7638,Z2871,Z2871⟩,Z3891⟩⟩,⟨⟨⟨Z300,Z5172,Z300,Z300⟩,⟨Z1183,(R Z6622 u104 104),Z1183,Z1183⟩,⟨(R u108 Z2270 108),(R Z7395 u118 118),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3240,(R (R Z7755 u98 98) u110 110),Z3240,Z3240⟩⟩,⟨⟨(R u4 Z570 4),Z5636,(R u4 Z570 4),(R u4 Z570 4)⟩,⟨(R u91 Z1388 91),(R (R Z7097 u85 85) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2547,(R Z7474 u110 110),Z2547,Z2547⟩,Z3418⟩,⟨⟨Z763,Z6178,Z763,Z763⟩,⟨Z1551,Z7190,Z1551,Z1551⟩,⟨Z2697,(R (R Z7570 u85 85) u104 104),Z2697,Z2697⟩,Z3694⟩,⟨⟨Z935,(R (R Z6418 u85 85) u104 104),Z935,Z935⟩,⟨(R u4 Z1837 4),Z7298,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2917 57),Z7659,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5006,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z6478,Z1019,Z1019⟩,⟨(R u37 Z1974 37),(R (R Z7326 u85 85) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2976 121),Z7687,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u8 Z373 8),Z5366,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1231,Z7048,Z1231,Z1231⟩,⟨(R Z2350 u38 38),(R Z7419 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3271,(R Z7791 u118 118),Z3271,Z3271⟩⟩,⟨⟨Z647,Z5768,Z647,Z647⟩,⟨(R u91 Z1430 91),Z7119,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2600,(R Z7502 u98 98),Z2600,Z2600⟩,Z3519⟩,⟨⟨(R u8 Z788 8),Z6294,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1625,(R Z7216 u85 85),Z1625,Z1625⟩,⟨(R Z2779 u38 38),(R (R Z7595 u85 85) u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3776⟩⟩,⟨⟨⟨Z88,Z5088,Z88,Z88⟩,⟨Z1066,(R Z6524 u118 118),Z1066,Z1066⟩,⟨Z2136,(R Z7350 u118 118),Z2136,Z2136⟩,⟨(R u108 Z3095 108),(R Z7707 u104 104),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z481,Z5441,Z481,Z481⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7066,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7436 u104 104),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3304,(R (R Z7816 u104 104) u118 118),Z3304,Z3304⟩⟩,⟨⟨Z690,Z5845,Z690,Z690⟩,⟨Z1502,(R Z7137 u104 104),Z1502,Z1502⟩,⟨Z2648,(R (R Z7523 u98 98) u104 104),Z2648,Z2648⟩,Z3598⟩,⟨⟨(R Z828 u72 72),(R Z6318 u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1654,(R Z7242 u110 110),Z1654,Z1654⟩,⟨(R Z2857 u103 103),(R (R Z7621 u85 85) u110 110),(R Z2857 u103 103),(R Z2857 u103 103)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z151 4),Z5131,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u70 Z1138 70),(R Z6590 u118 118),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u108 Z2250 108),(R Z7375 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3178,(R (R Z7735 u98 98) u110 110),Z3178,Z3178⟩⟩,⟨⟨Z511,Z5504,Z511,Z511⟩,⟨Z1356,Z7083,Z1356,Z1356⟩,⟨(R u108 Z2467 108),(R Z7455 u110 110),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3353⟩,⟨⟨Z739,Z6122,Z739,Z739⟩,⟨Z1520,(R Z7171 u118 118),Z1520,Z1520⟩,⟨Z2676,(R Z7553 u110 110),Z2676,Z2676⟩,Z3645⟩,⟨⟨Z905,(R Z6364 u98 98),Z905,Z905⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z7278 u110 110),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2875,(R (R Z7644 u98 98) u104 104),Z2875,Z2875⟩,Z4139⟩⟩,⟨⟨⟨Z319,Z5177,Z319,Z319⟩,⟨(R Z1195 u85 85),(R Z6628 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2275 108),Z7400,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3247,(R Z7761 u98 98),Z3247,Z3247⟩⟩,⟨⟨Z592,Z5665,Z592,Z592⟩,⟨(R u91 Z1393 91),(R Z7102 u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2554,(R Z7478 u110 110),Z2554,Z2554⟩,Z3439⟩,⟨⟨Z768,(R Z6194 u98 98),Z768,Z768⟩,⟨(R u27 Z1565 27),(R Z7194 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2710 37),(R Z7576 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3743⟩,⟨⟨(R u91 Z971 91),(R Z6432 u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z7303,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2932 121),(R (R Z7664 u104 104) u118 118),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5040,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1030,Z6490,Z1030,Z1030⟩,⟨(R Z2032 u38 38),(R Z7330 u85 85),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2980 121),(R Z7692 u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u1 Z415 1),Z5380,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1242,Z7052,Z1242,Z1242⟩,⟨(R Z2355 u38 38),Z7423,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3275,(R (R Z7804 u104 104) u110 110),Z3275,Z3275⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5774,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1455,Z7124,Z1455,Z1455⟩,⟨Z2623,Z7507,Z2623,Z2623⟩,Z3525⟩,⟨⟨(R u8 Z797 8),Z6302,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1641,(R Z7223 u85 85),Z1641,Z1641⟩,⟨Z2814,(R Z7600 u85 85),Z2814,Z2814⟩,Z3810⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5092,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1096,(R (R Z6537 u98 98) u104 104),Z1096,Z1096⟩,⟨(R u108 Z2159 108),(R (R Z7354 u98 98) u104 104),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3100,(R Z7711 u104 104),Z3100,Z3100⟩⟩,⟨⟨Z486,Z5461,Z486,Z486⟩,⟨Z1307,Z7070,Z1307,Z1307⟩,⟨Z2435,(R Z7441 u118 118),Z2435,Z2435⟩,⟨Z3313,(R Z7835 u110 110),Z3313,Z3313⟩⟩,⟨⟨(R u70 Z702 70),Z5850,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1506,(R (R Z7149 u104 104) u118 118),Z1506,Z1506⟩,⟨Z2653,(R (R Z7528 u98 98) u118 118),Z2653,Z2653⟩,Z3613⟩,⟨⟨(R u1 Z842 1),(R Z6337 u118 118),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7249 u98 98) u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2861,(R Z7625 u85 85),Z2861,Z2861⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z165 4),Z5141,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1152,(R (R Z6608 u104 104) u110 110),Z1152,Z1152⟩,⟨(R u108 Z2256 108),(R (R Z7385 u110 110) u118 118),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R Z3206 u118 118),(R Z7739 u98 98),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u91 Z544 91),Z5545,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),(R Z7087 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2485 u104 104) u110 110),Z7459,(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3386⟩,⟨⟨Z753,(R Z6140 u104 104),Z753,Z753⟩,⟨Z1531,Z7176,Z1531,Z1531⟩,⟨Z2682,Z7557,Z2682,Z2682⟩,Z3665⟩,⟨⟨Z909,(R Z6378 u110 110),Z909,Z909⟩,⟨Z1819,(R Z7287 u118 118),Z1819,Z1819⟩,⟨Z2890,(R (R Z7649 u98 98) u118 118),Z2890,Z2890⟩,Z4299⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5187,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1200 u85 85),Z6676,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2285 37),(R Z7405 u110 110),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3257,(R (R Z7770 u104 104) u110 110),Z3257,Z3257⟩⟩,⟨⟨(R u108 Z604 108),Z5710,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1397 27),(R Z7106 u85 85),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2560,(R Z7483 u118 118),Z2560,Z2560⟩,Z3446⟩,⟨⟨Z774,(R Z6222 u118 118),Z774,Z774⟩,⟨(R u91 Z1585 91),(R Z7199 u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2720 37),(R (R Z7582 u85 85) u110 110),(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3749⟩,⟨⟨(R u91 Z980 91),(R Z6446 u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1883 37),Z7308,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2938 121),(R Z7674 u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4919⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31858 ok31858)
