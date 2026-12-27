import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s35427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 57349) (lf 57349)) (node (lf 97318121824421) (lf 8264925057125391384604) (lf 97318121824421) (lf 97318121824421)) (node (lf 876635) (lf 127553281785876) (lf 876635) (lf 876635)) (node (lf 57731273269289) (lf 8781641058972081029152) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5301985295) (lf 3293535) (lf 5301985295) (lf 5301985295)) (node (lf 3288719401) (lf 1035926877858742324) (lf 3288719401) (lf 3288719401)) (node (lf 12544308434414017740820) (lf 129755660517446) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 69826572574767) (lf 9445777908613570691140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 8043492070650799079562) (lf 1144021518205829148) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362543145) (lf 13289021510) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 6493947546356924235790) (lf 68725718605909) (lf 68725718605909)) (lf 2089207)) (node (node (lf 35736342749213) (lf 1008913531800387648) (lf 35736342749213) (lf 35736342749213)) (node (lf 11806208975238511067168) (lf 135802974158890) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15101304993) (lf 7231916391796985692180) (lf 15101304993) (lf 15101304993)) (lf 70927023841377))) (node (node (node (lf 1335431) (lf 3375413) (lf 1335431) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 8486285987109820284958) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7315497029) (lf 90170691190816) (lf 7315497029) (lf 7315497029)) (node (lf 136904835915977) (lf 8117450188125295378468) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403094675) (lf 3260783) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783081) (lf 9150611991234194735176) (lf 106114751783081) (lf 106114751783081)) (node (lf 9003002017000365523092) (lf 140753327095916) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 62129856913457)) (node (node (lf 88521223397517) (lf 878307491728326696) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325083) (lf 806225706555179020) (lf 12819325083) (lf 12819325083)) (node (lf 123709890928845) (lf 8560027918612425900046) (lf 123709890928845) (lf 123709890928845)) (lf 8389615675)) (node (node (lf 123708011454621) (lf 116561319690324) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197630113) (lf 1044956071842349148) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139264581) (lf 9445777882225291624468) (lf 57731139264581) (lf 57731139264581)) (lf 70926620958785))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 8412616109902717845544) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 122056797306916) (lf 6375989319) (lf 6375989319)) (node (lf 16040960235) (lf 1062957271447273514) (lf 16040960235) (lf 16040960235))) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568007182266614972436) (lf 9150621013826612281444) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868569) (lf 6493974566855176880140) (lf 16711868569) (lf 16711868569)) (lf 2023603)) (node (node (lf 121506572181645) (lf 107213927350316) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980123821) (lf 135799215833102) (lf 16980123821) (lf 16980123821)) (node (lf 52232909938719) (lf 8560172033800502018062) (lf 52232909938719) (lf 52232909938719)) (lf 68727329366109)) (node (node (lf 55528894308389) (lf 125357412712548) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 96766418878476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134706081079461) (lf 8560172040397571784730) (lf 134706081079461) (lf 134706081079461)) (lf 3195139))) (node (node (node (lf 221195) (lf 3293515) (lf 221195) (lf 221195)) (node (lf 91277957943850287122137102) (lf 1134999473396514856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101173961) (lf 120958090969136) (lf 15101173961) (lf 15101173961)) (node (lf 110016824881924623630434348) (lf 8707746005082144538672) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 88520954929301) (lf 1144021517937393688) (lf 88520954929301) (lf 88520954929301)) (node (lf 2023609) (lf 12013699092) (lf 2023609) (lf 2023609)) (node (lf 1794139) (lf 8707655913298387664908) (lf 1794139) (lf 1794139)) (lf 7852564533)) (node (node (lf 122608365609119) (lf 954870335466537012) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 98417028448288) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 8191075026037589147668) (lf 1843297) (lf 1843297)) (lf 9445872513900345131228)) (node (node (lf 6912598055) (lf 1144052852273938499) (lf 6912598055) (lf 6912598055)) (node (lf 8486430125394151096454) (lf 108861181181966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 1153009474127347744) (lf 131407143526599) (lf 131407143526599)) (lf 3293455)))) (node (node (node (node (lf 155655) (lf 3408169) (lf 155655) (lf 155655)) (node (lf 128104984289445) (lf 9371954881531346681884) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794253) (lf 87971265249306) (lf 1794253) (lf 1794253)) (node (lf 66527500738633) (lf 8707908125872637149216) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 927828394254614662) (lf 3424615) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7583703087) (lf 9298167925027583557696) (lf 7583703087) (lf 7583703087)) (node (lf 121510330785989) (lf 127558113624156) (lf 121510330785989) (lf 121510330785989)) (node (lf 110621361578709332567638062) (lf 8781650099156684619868) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1286173) (lf 878307491057238046) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 14764925020) (lf 12953526453) (lf 12953526453)) (node (lf 68725987057741) (lf 6051252710184853962766) (lf 68725987057741) (lf 68725987057741)) (lf 113643749955258445950943288)) (node (node (lf 6509830175) (lf 1116999922857476160) (lf 6509830175) (lf 6509830175)) (node (lf 12953575601) (lf 130853897093162) (lf 12953575601) (lf 12953575601)) (node (lf 2105569) (lf 7305793440084505690132) (lf 2105569) (lf 2105569)) (lf 70927023808577))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 1008893185466564638) (lf 26941055131685) (lf 26941055131685)) (node (lf 7315496973) (lf 108862389141536) (lf 7315496973) (lf 7315496973)) (node (lf 136904835899561) (lf 8707854084876131860516) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 105564995961004) (lf 8412724220483030745172) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967038163) (lf 8707502790911056789516) (lf 14967038163) (lf 14967038163)) (lf 70926084186161)) (node (node (lf 10537361557) (lf 1035935127954047016) (lf 10537361557) (lf 10537361557)) (node (lf 12953542829) (lf 806232303625043980) (lf 12953542829) (lf 12953542829)) (node (lf 139103322218653) (lf 882783596853936142) (lf 139103322218653) (lf 139103322218653)) (lf 16980599003)) (node (node (lf 8265006124671624773784) (lf 1026938375871692886) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 581699) (lf 1071984266676387944) (lf 581699) (lf 581699)) (node (lf 59930162274341) (lf 738675004102967322) (lf 59930162274341) (lf 59930162274341)) (lf 141304359002337))) (node (node (node (lf 1105927) (lf 3260741) (lf 1105927) (lf 1105927)) (node (lf 11611185293) (lf 963862686750916648) (lf 11611185293) (lf 11611185293)) (node (lf 6375989263) (lf 140748495257636) (lf 6375989263) (lf 6375989263)) (node (lf 16846282987) (lf 1044943972181000234) (lf 16846282987) (lf 16846282987))) (node (node (lf 5838725143) (lf 3359103) (lf 5838725143) (lf 5838725143)) (node (lf 12148056213) (lf 1117019159479058534) (lf 12148056213) (lf 12148056213)) (node (lf 16711852233) (lf 8560009903114404757516) (lf 16711852233) (lf 16711852233)) (lf 1859795)) (node (node (lf 1302559) (lf 878304193596047406) (lf 1302559) (lf 1302559)) (node (lf 16980025501) (lf 1062947927880466446) (lf 16980025501) (lf 16980025501)) (node (lf 105784551419033653416149022) (lf 8560280120191559106574) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067180253)) (node (node (lf 125905424130211) (lf 1144039662764933220) (lf 125905424130211) (lf 125905424130211)) (node (lf 7822338331541218279556) (lf 122055186694156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041039229092) (lf 9445804907121590779930) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3416479))) (node (node (node (lf 1269899) (lf 3359063) (lf 1269899) (lf 1269899)) (node (lf 131404458762415) (lf 9371846803936382615596) (lf 131404458762415) (lf 131404458762415)) (node (lf 15034073292) (lf 130853695766576) (lf 15034073292) (lf 15034073292)) (node (lf 139104127590605) (lf 8781541988576371720240) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10805780629) (lf 878297595318222876) (lf 10805780629) (lf 10805780629)) (node (lf 1564839) (lf 10737836064) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 8707745985290935238668) (lf 14967087323) (lf 14967087323)) (lf 16712114389)) (node (node (lf 122608365592731) (lf 107214464221236) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575611) (lf 891811143248035872) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313249) (lf 738671705568083988) (lf 70925010313249) (lf 70925010313249)) (lf 141304358985951)) (node (node (lf 15503515811) (lf 1035911484695953432) (lf 15503515811) (lf 15503515811)) (node (lf 180324806475844) (lf 129751902421006) (lf 180324806475844) (lf 180324806475844)) (node (lf 9076843046387410583718) (lf 8781442900588476366880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3227925)))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 1144000075715706908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925327) (lf 107762474844186) (lf 1925327) (lf 1925327)) (node (lf 66528037642281) (lf 990882084149346340) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214715405) (lf 3195245) (lf 2214715405) (lf 2214715405)) (node (lf 62126769446957) (lf 1116998268758130752) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443482325) (lf 127558247841886) (lf 16443482325) (lf 16443482325)) (node (lf 1144045712696983726) (lf 8781713156148537688168) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944730714125) (lf 1116999920575774750) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526441) (lf 15570722920) (lf 12953526441) (lf 12953526441)) (node (lf 105180088500219139439820828) (lf 8191075022739054264334) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16712114361)) (node (node (lf 6509830169) (lf 1008916274136809539) (lf 6509830169) (lf 6509830169)) (node (lf 12953526449) (lf 891820490371940420) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 8781532965983954173972) (lf 6913040483) (lf 6913040483)) (lf 70926889590897))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 8486276985408123666472) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679501) (lf 129753110380576) (lf 1679501) (lf 1679501)) (node (lf 1117020816129425576) (lf 9445777891021384646692) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980732527781374738436) (lf 3539315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 483379) (lf 1026943867859796064) (lf 483379) (lf 483379)) (node (lf 14430036119) (lf 6493920523659648335884) (lf 14430036119) (lf 14430036119)) (lf 111830139851395718072385586)) (node (node (lf 14832345243) (lf 1135014319756378152) (lf 14832345243) (lf 14832345243)) (node (lf 16980074677) (lf 990890333708189708) (lf 16980074677) (lf 16980074677)) (node (lf 9298167940976811344028) (lf 1044913185855193102) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17114816699)) (node (node (lf 1335331) (lf 1135024766928781398) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 1153052358504087662) (lf 1630403) (lf 1630403)) (node (lf 130307497681061) (lf 990876586591207450) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751809))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 1062946280693858444) (lf 9298167911833444024360) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958095) (lf 14764703786) (lf 1958095) (lf 1958095)) (node (lf 68726792478765) (lf 1153042459476590634) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14429642899) (lf 878294296514854936) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 1144052852273938544) (lf 516153) (lf 516153)) (node (lf 15101141145) (lf 6493992581253686394892) (lf 15101141145) (lf 15101141145)) (lf 2007157)) (node (node (lf 52228882915343) (lf 1026927929101942830) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671697354908) (lf 1112479277846396948) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 123710025162911) (lf 5903651739295679725588) (lf 123710025162911) (lf 123710025162911)) (lf 17249050869)) (node (node (lf 8412526040113757855906) (lf 1144040762276560998) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 140746884644876) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 8117306070738196004896) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195149))) (node (node (node (lf 774704907278172292) (lf 3195229) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855780697969049742) (lf 9371954890327439704108) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14430150867) (lf 122058944790596) (lf 14430150867) (lf 14430150867)) (node (lf 1067481769849749676) (lf 8560181070686570725444) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 2023591) (lf 12013830180) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 5682263785514463297550) (lf 14967070931) (lf 14967070931)) (lf 16980549813)) (node (node (lf 8191075032088930599054) (lf 954870335869190202) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 1071955128343183392) (lf 12819325103) (lf 12819325103)) (node (lf 1843423) (lf 8781388850795878055956) (lf 1843423) (lf 1843423)) (lf 9445881521099734106334)) (node (node (lf 1384489) (lf 8264898035527627112476) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 87970862596116) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 8560172043696106668064) (lf 62129454243941) (lf 62129454243941)) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 1044936280432255140) (lf 756691606333358110) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1925339) (lf 127553684439066) (lf 1925339) (lf 1925339)) (node (lf 108807751488355205353373736) (lf 1153011673150603300) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 149536802865166) (lf 3342701) (lf 149536802865166) (lf 149536802865166)) (node (lf 7583703081) (lf 9372062987713613070400) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206597) (lf 129757942218856) (lf 134705007206597) (lf 134705007206597)) (lf 62129856946281)) (node (node (lf 51129505521685) (lf 783718698635870248) (lf 51129505521685) (lf 51129505521685)) (node (lf 16711622825) (lf 15973376110) (lf 16711622825) (lf 16711622825)) (node (lf 105181121531399715324264476) (lf 6493992582353198022670) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 16712016057)) (node (node (lf 123705863954589) (lf 1144024269602144328) (lf 123705863954589) (lf 123705863954589)) (node (lf 17248559265) (lf 1062957276212330564) (lf 17248559265) (lf 17248559265)) (node (lf 15772475619) (lf 8560289130689348747284) (lf 15772475619) (lf 15772475619)) (lf 70926889525313))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 783718701655769128) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611405) (lf 96768029491236) (lf 15906611405) (lf 15906611405)) (node (lf 1925227) (lf 990888681219162154) (lf 1925227) (lf 1925227))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 1144037459111051360) (lf 1466515) (lf 1466515)) (node (lf 15101255881) (lf 5903651734897633214476) (lf 15101255881) (lf 15101255881)) (lf 2007251)) (node (node (lf 10805813389) (lf 900827139401121836) (lf 10805813389) (lf 10805813389)) (node (lf 12953493677) (lf 1112519959240359948) (lf 12953493677) (lf 12953493677)) (node (lf 1826911) (lf 8191147080333092323342) (lf 1826911) (lf 1826911)) (lf 2072701)) (node (node (lf 1017911383462019235) (lf 1117015865977405536) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042054213) (lf 84671790792716) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307766132901) (lf 7231916395095520575514) (lf 130307766132901) (lf 130307766132901)) (lf 1157564759124213952))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060943) (lf 9150611973642008690728) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893165199) (lf 15972810794) (lf 13893165199) (lf 13893165199)) (node (lf 68726792429613) (lf 1153052355081388074) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253401) (lf 1008913529116033048) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 9396215820) (lf 1515699) (lf 1515699)) (node (lf 1008923978503880856) (lf 882782497342308364) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 8121131061)) (node (node (lf 88521357582479) (lf 1116999921649516590) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 1071955127537877012) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161194654) (lf 6493974571253223391252) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104664527069)) (node (node (lf 8412526040113757855876) (lf 139646433361987) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 90169483231246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118569510) (lf 8781388857392947822624) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3326221))) (node (node (node (lf 7527046286980775231620) (lf 3342685) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176664227982) (lf 8486511175887282241582) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 140750642741316) (lf 64327672045637) (lf 64327672045637)) (node (lf 1957999) (lf 8781650085962545086532) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 85769423708188) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 12013928496) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 6493920524759159963662) (lf 16846119067) (lf 16846119067)) (lf 1040503)) (node (node (lf 8191210140077751713934) (lf 1144021520219095098) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 1112496871106445348) (lf 17114325167) (lf 17114325167)) (node (lf 15101321377) (lf 999880487445282836) (lf 15101321377) (lf 15101321377)) (lf 9408965512754617893054)) (node (node (lf 10920940892388331929636) (lf 6420241642551826022428) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 745549) (lf 107762072190996) (lf 745549) (lf 745549)) (node (lf 66528037642343) (lf 8117459193125526880288) (lf 66528037642343) (lf 66528037642343)) (lf 3277083))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 8265006121918684200988) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291233317385855844362) (lf 129752305074196) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 66528037642341) (lf 9445723845626832846880) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044522893318) (lf 3318163) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62125695688745) (lf 1135006070466281524) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804051) (lf 130855172161606) (lf 14832804051) (lf 14832804051)) (node (lf 69826438291503) (lf 8781713136357328388164) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 8043618172539944263818) (lf 878294296917508126) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543129) (lf 16577511494) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 8191048001141289992206) (lf 68725718605853) (lf 68725718605853)) (lf 2023655)) (node (node (lf 2214846489) (lf 1026927930309902400) (lf 2214846489) (lf 2214846489)) (node (lf 11806492703664705568816) (lf 122057803939882) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248821469) (lf 7305703368091958116372) (lf 17248821469) (lf 17248821469)) (lf 70927023841345))) (node (node (node (lf 1597575) (lf 3391797) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 783713204097630238) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5167947789) (lf 10737762336) (lf 5167947789) (lf 5167947789)) (node (lf 136904835915945) (lf 8191237164420267802660) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766697) (lf 1035937872975020104) (lf 106114751766697) (lf 106114751766697)) (node (lf 1761367) (lf 140753461313646) (lf 1761367) (lf 1761367)) (lf 70926084202545)) (node (node (lf 10805813403) (lf 954870334661230632) (lf 10805813403) (lf 10805813403)) (node (lf 16845856923) (lf 1112470481216372748) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218709) (lf 8707601871202370748430) (lf 139103322218709) (lf 139103322218709)) (lf 8523833403)) (node (node (lf 123708011454617) (lf 1117009268907638868) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 1071977669606621276) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930430971973) (lf 9445804903823055896596) (lf 59930430971973) (lf 59930430971973)) (lf 70926084087873))) (node (node (node (lf 11074183301) (lf 3178821) (lf 11074183301) (lf 11074183301)) (node (lf 11879686285) (lf 8486403086197690269736) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 127554355527716) (lf 7449731143) (lf 7449731143)) (node (lf 15906726115) (lf 1071964470836232234) (lf 15906726115) (lf 15906726115))) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622757) (lf 1117018059967430756) (lf 12416622757) (lf 12416622757)) (node (lf 15101239497) (lf 7231844329804901122060) (lf 15101239497) (lf 15101239497)) (lf 2056419)) (node (node (lf 14832345237) (lf 1116999921515298860) (lf 14832345237) (lf 14832345237)) (node (lf 16980123805) (lf 882803942785318926) (lf 16980123805) (lf 16980123805)) (node (lf 69825364451359) (lf 8707745986390446866446) (lf 69825364451359) (lf 69825364451359)) (lf 14020102025499227619436)) (node (node (lf 55528894341157) (lf 1117018065000661092) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 107761535320076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497435301) (lf 8560289133987883630618) (lf 130307497435301) (lf 130307497435301)) (lf 3293443))) (node (node (node (lf 352267) (lf 3342667) (lf 352267) (lf 352267)) (node (lf 97318524477583) (lf 1144006672785473576) (lf 97318524477583) (lf 97318524477583)) (node (lf 123159128408264) (lf 122057602613296) (lf 123159128408264) (lf 123159128408264)) (node (lf 110016824868412175078228012) (lf 8781532981377116962864) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893333) (lf 878294296783290396) (lf 10268893333) (lf 10268893333)) (node (lf 1564851) (lf 16577101844) (lf 1564851) (lf 1564851)) (node (lf 6376104027) (lf 8781442889593360089100) (lf 6376104027) (lf 6376104027)) (lf 7852433461)) (node (node (lf 87421577519247) (lf 963877534721294388) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 135800423792672) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 8560009907512451268628) (lf 70925010329693) (lf 70925010329693)) (lf 2089087)) (node (node (lf 11745435815) (lf 1144052856904466556) (lf 11745435815) (lf 11745435815)) (node (lf 8486466157489704943750) (lf 120955809267726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 7231916398394055458848) (lf 131407143297191) (lf 131407143297191)) (lf 3326223)))) (node (node (node (node (lf 286727) (lf 3424553) (lf 286727) (lf 286727)) (node (lf 128105521160357) (lf 1026906484464451612) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925325) (lf 90170288537626) (lf 1925325) (lf 1925325)) (node (lf 66527500738601) (lf 9445804910420125663264) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927837190347636870) (lf 3457383) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 35737416605737) (lf 9371954901322555981888) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330785941) (lf 129757136912476) (lf 121510330785941) (lf 121510330785941)) (node (lf 110621361574202983892762670) (lf 8781695135152958406748) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 18143888236565) (lf 954870333990141982) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 16577691740) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 720654008523685902) (lf 68725987057693) (lf 68725987057693)) (lf 13872496543863466164280)) (node (node (lf 35736342732825) (lf 1135014321366990912) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575585) (lf 135805658841130) (lf 12953575585) (lf 12953575585)) (node (lf 1843361) (lf 8117450179329202356244) (lf 1843361) (lf 1843361)) (lf 70927023743073))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 9371954882630858309662) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679557) (lf 120957017227296) (lf 1679557) (lf 1679557)) (node (lf 128108474212521) (lf 8781641061171104284708) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995961000) (lf 1008922872280514644) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430134471) (lf 5682263784414951669772) (lf 14430134471) (lf 14430134471)) (lf 70926084153393)) (node (node (lf 121506572230805) (lf 92366493474856) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953542813) (lf 882803942651101196) (lf 12953542813) (lf 12953542813)) (node (lf 139103053717661) (lf 891790796242894862) (lf 139103053717661) (lf 139103053717661)) (lf 16980598971)) (node (node (lf 1008911880453079196) (lf 1035945575126450262) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 680003) (lf 1112519965414375528) (lf 680003) (lf 680003)) (node (lf 130307766132963) (lf 6493992588950267789338) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002305))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 15906218149) (lf 8486511172588747358248) (lf 15906218149) (lf 15906218149)) (node (lf 7449731087) (lf 11811553322) (lf 7449731087) (lf 7449731087)) (node (lf 1941613) (lf 999920069864292394) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 3383707) (lf 10671562903) (lf 10671562903)) (node (lf 16443154597) (lf 1144040757645934694) (lf 16443154597) (lf 16443154597)) (node (lf 14295834777) (lf 8781370831999322030092) (lf 14295834777) (lf 14295834777)) (lf 1859763)) (node (node (lf 18144022454287) (lf 878307492130979886) (lf 18144022454287) (lf 18144022454287)) (node (lf 16979959965) (lf 1071955127135223822) (lf 16979959965) (lf 16979959965)) (node (lf 105785658228184424664121374) (lf 8560289127390813863950) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980599021)) (node (node (lf 125905692598437) (lf 126456924340326) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 127552744914956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8707908163813707907236) (lf 738678302637850656) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3547567))) (node (node (node (lf 1155085) (lf 3473751) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 8265105209906579554348) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034073288) (lf 140749300564016) (lf 15034073288) (lf 15034073288)) (node (lf 139104127590573) (lf 8707854091473201627184) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393365) (lf 878300893853155356) (lf 12416393365) (lf 12416393365)) (node (lf 1564823) (lf 12013797408) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 8781641047976964751372) (lf 14832853203) (lf 14832853203)) (lf 16712114357)) (node (node (lf 122606218043535) (lf 1116999922052169780) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575599) (lf 990890335050367008) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 6493992585651732906004) (lf 15101321437) (lf 15101321437)) (lf 141304358887647)) (node (node (lf 11745419399) (lf 1143997876692451352) (lf 11745419399) (lf 11745419399)) (node (lf 13490512069) (lf 130851414065166) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 7305793446681575456800) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277077)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957412) (lf 9298275991627431346204) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695883) (lf 108861986488346) (lf 1695883) (lf 1695883)) (node (lf 62129453998121) (lf 999889283538305060) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3288457229) (lf 3244397) (lf 3288457229) (lf 3288457229)) (node (lf 7583703085) (lf 1135012667536048192) (lf 7583703085) (lf 7583703085)) (node (lf 14832803989) (lf 129757271130206) (lf 14832803989) (lf 14832803989)) (lf 1076488969238724782)) (node (node (lf 51129237069845) (lf 1135014319085289502) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526425) (lf 16577790056) (lf 12953526425) (lf 12953526425)) (node (lf 105181121531399715726983196) (lf 8781370833098833657870) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 17249018089)) (node (node (lf 6510092321) (lf 109964249923656) (lf 6510092321) (lf 6510092321)) (node (lf 12953526433) (lf 1112497972765573188) (lf 12953526433) (lf 12953526433)) (node (lf 15504023779) (lf 8781541973183208931348) (lf 15504023779) (lf 15504023779)) (lf 70926889590881))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 774711502401011752) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832738501) (lf 130852622024736) (lf 14832738501) (lf 14832738501)) (node (lf 1049465172316979368) (lf 9445795905419894161444) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1482931) (lf 1035951067114553440) (lf 1482931) (lf 1482931)) (node (lf 9076798001593970114710) (lf 7231790286609372577804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023669)) (node (node (lf 88521223348365) (lf 1144021519011135528) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550774941) (lf 999897532962947084) (lf 12550774941) (lf 12550774941)) (node (lf 9298167940976811278492) (lf 1071934784022069262) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 16846250171)) (node (node (lf 2885984291) (lf 1026943873429831776) (lf 2885984291) (lf 2885984291)) (node (lf 1728707) (lf 1153057310265835630) (lf 1728707) (lf 1728707)) (node (lf 125909316706469) (lf 1044919782924959770) (lf 125909316706469) (lf 125909316706469)) (lf 141304224555201))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9371954888128416448552) (lf 1433647) (lf 1433647)) (node (lf 1695887) (lf 14898937898) (lf 1695887) (lf 1695887)) (node (lf 68727060930661) (lf 1044957166320730154) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429708439) (lf 878300893584719896) (lf 14429708439) (lf 14429708439)) (node (lf 466983) (lf 9372081032898448162936) (lf 466983) (lf 466983)) (node (lf 16711950489) (lf 7231862344203410636812) (lf 16711950489) (lf 16711950489)) (lf 8389599349)) (node (node (lf 88521357615247) (lf 1035935128356700206) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135012671697289372) (lf 882803943187972116) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 140202833862815) (lf 7231817312605183361044) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653533)) (node (node (lf 8412490009117514285188) (lf 136352529055856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 81373390077966) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 8191093047033168429088) (lf 1892455) (lf 1892455)) (lf 3244301))) (node (node (node (lf 918820095354028164) (lf 3244381) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1071961176731410598) (lf 1035922479812231212) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698586323) (lf 127556503011396) (lf 14698586323) (lf 14698586323)) (node (lf 1135037413930401964) (lf 8781541999571487998020) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 32437673631771) (lf 1008892084880957468) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023575) (lf 16577232932) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 5903624714399380570126) (lf 16846151899) (lf 16846151899)) (lf 16443547861)) (node (node (lf 8191210140627843104918) (lf 107214866874426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 1153019921635999776) (lf 12819325087) (lf 12819325087)) (node (lf 17248821471) (lf 9445471637450629873684) (lf 17248821471) (lf 17248821471)) (lf 9445881521099734106302)) (node (node (lf 57727649128485) (lf 8412471988117571960860) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646789) (lf 90169885884436) (lf 1646789) (lf 1646789)) (node (lf 66527500755045) (lf 8707745996286051516448) (lf 66527500755045) (lf 66527500755045)) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 7895981169550786134046) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226382986) (lf 129752707727386) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 136904835916005) (lf 7231916400593078714404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (node (lf 7583834161) (lf 9372081002112122585152) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 130857453863016) (lf 121510330671253) (lf 121510330671253)) (lf 70926084202605)) (node (node (lf 51129505521677) (lf 878297596123529256) (lf 51129505521677) (lf 51129505521677)) (node (lf 1531963) (lf 16577839214) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 7231862345302922264590) (lf 123709890978005) (lf 123709890978005)) (lf 9445854497302812360888)) (node (node (lf 106113677910169) (lf 963886881576763476) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288670369) (lf 1071964475467087940) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 8781650059574266019860) (lf 15504007331) (lf 15504007331)) (lf 70926889394241))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 9297942731852075089960) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 107763145932836) (lf 14832738445) (lf 14832738445)) (node (lf 7449976939) (lf 1062946276330831914) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 9298276029010826690656) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 6493947545257412608012) (lf 16711950551) (lf 16711950551)) (lf 2007219)) (node (node (lf 121506840682637) (lf 954870334929666092) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953493661) (lf 1153019920293822476) (lf 12953493661) (lf 12953493661)) (node (lf 69825498701911) (lf 8781442890692871716878) (lf 69825498701911) (lf 69825498701911)) (lf 70926889607261)) (node (node (lf 1351717) (lf 1135030264486920288) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 87970325725196) (lf 46734143692805) (lf 46734143692805)) (node (lf 134705812644005) (lf 7305703371390492999706) (lf 134705812644005) (lf 134705812644005)) (lf 1157564758855778496))) (node (node (node (lf 891803995751956615) (lf 3195211) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 61026049810447) (lf 1035920280788975656) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040845519) (lf 17180917802) (lf 16040845519) (lf 16040845519)) (node (lf 110016824881924623630630988) (lf 7305793455477668479024) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10330428900450345598996) (lf 107212585173016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564857) (lf 16577036300) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227672) (lf 1044912086343565324) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8389566565)) (node (node (lf 122606352326807) (lf 1135014320159031342) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592315) (lf 882803943590625306) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161129118) (lf 7231844334202947633172) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16980549869)) (node (node (lf 1368103) (lf 139651063988336) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 9529802766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 9445471644047699640352) (lf 131407277777123) (lf 131407277777123)) (lf 3162383))) (node (node (node (lf 1171471) (lf 3162463) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1008901981559586862) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 120959567364166) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856929895) (lf 9445732872617296904260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 85232590957988797898440714) (lf 107212853608476) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825639465) (lf 16577331248) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 8559955861018387841038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 974951)) (node (node (lf 1318945) (lf 900827140743299136) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 107764152565802) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490593) (lf 1044916484390076436) (lf 141302345490593) (lf 141302345490593)) (lf 2105473)) (node (node (lf 10920940896786378440740) (lf 7379472334386467536924) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 876621) (lf 108861583835156) (lf 876621) (lf 876621)) (node (lf 62129454243913) (lf 9445624766435030515744) (lf 62129454243913) (lf 62129454243913)) (lf 3293467))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 286725) (lf 286725)) (node (lf 128104984289447) (lf 1008892085954936860) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695949) (lf 130851816718356) (lf 1695949) (lf 1695949)) (node (lf 62129454227529) (lf 8707863089876363362336) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 96217938911367) (lf 3342687) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362477615) (lf 1008911877164236864) (lf 4362477615) (lf 4362477615)) (node (lf 14295916741) (lf 140750776959046) (lf 14295916741) (lf 14295916741)) (node (lf 110621361578709332567834702) (lf 9445795923012080205892) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 8043618171440365453450) (lf 878300893987373086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825541145) (lf 14764703795) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 8559982882616152113166) (lf 68725987057749) (lf 68725987057749)) (lf 2023639)) (node (node (lf 53328528793625) (lf 1035935129564659776) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806492703664705503264) (lf 127555362160682) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15101304993) (lf 8117360107336654782484) (lf 15101304993) (lf 15101304993)) (lf 70927023808625))) (node (node (node (lf 1597579) (lf 3473717) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 9371729702649489375262) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315628109) (lf 96767761055776) (lf 7315628109) (lf 7315628109)) (node (lf 128108608430249) (lf 8707745998485074772004) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161240211) (lf 3309935) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544936) (lf 1117002666804641864) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12618104422856248672278) (lf 5682236762817187397644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926084186217)) (node (node (lf 121506840682651) (lf 1008913530189774888) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 806229005090111500) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890928797) (lf 9445471634152094990350) (lf 123709890928797) (lf 123709890928797)) (lf 17114833147)) (node (node (lf 864779649745649816) (lf 1135023667417153620) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1597507) (lf 1112516666208354398) (lf 1597507) (lf 1597507)) (node (lf 59930430971941) (lf 720660605593452570) (lf 59930430971941) (lf 59930430971941)) (lf 116061638510497148122693696))) (node (node (node (lf 13221666949) (lf 3195205) (lf 13221666949) (lf 13221666949)) (node (lf 15906250925) (lf 900812291967615016) (lf 15906250925) (lf 15906250925)) (node (lf 5302181903) (lf 129753378816036) (lf 5302181903) (lf 5302181903)) (node (lf 16846266603) (lf 990900775847247914) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (node (lf 12416622741) (lf 1135032458745348196) (lf 12416622741) (lf 12416622741)) (node (lf 16711950549) (lf 7305631306099873546252) (lf 16711950549) (lf 16711950549)) (lf 2056403)) (node (node (lf 14832345229) (lf 1135014320024813612) (lf 14832345229) (lf 14832345229)) (node (lf 12148121757) (lf 1112496869630050318) (lf 12148121757) (lf 12148121757)) (node (lf 69825364418591) (lf 8781532962685419290638) (lf 69825364418591) (lf 69825364418591)) (lf 14020102025499227619420)) (node (node (lf 88255274378863047984037892) (lf 1135032463510175844) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 108861046964236) (lf 125908377215173) (lf 125908377215173)) (node (lf 134705543946405) (lf 8781650062872800903194) (lf 134705543946405) (lf 134705543946405)) (lf 3318163))) (node (node (node (lf 1155211) (lf 3490133) (lf 1155211) (lf 1155211)) (node (lf 131403519221927) (lf 864785693971841068) (lf 131403519221927) (lf 131403519221927)) (node (lf 123159128408264) (lf 127555160834096) (lf 123159128408264) (lf 123159128408264)) (node (lf 110016824881924623227781164) (lf 9445615768031868780592) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10805780631) (lf 774704902311346204) (lf 10805780631) (lf 10805780631)) (node (lf 1466535) (lf 12013748250) (lf 1466535) (lf 1466535)) (node (lf 6241869851) (lf 8117450174931155845132) (lf 6241869851) (lf 6241869851)) (lf 16980582645)) (node (node (lf 105014032031887) (lf 1008913530995081268) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 1112485875721568288) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 8781370836397368541204) (lf 53332690051105) (lf 53332690051105)) (lf 70927023726687)) (node (node (lf 15503532199) (lf 9371954879332323426328) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 122055320911886) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 8117360113933724549152) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440913)))) (node (node (node (node (lf 286739) (lf 3457321) (lf 286739) (lf 286739)) (node (lf 128105521225897) (lf 9150611967044938924060) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695939) (lf 10335109146) (lf 1695939) (lf 1695939)) (node (lf 57731139051561) (lf 792723697592254500) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 927837191354310794) (lf 3309929) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3288703017) (lf 1026926275673751616) (lf 3288703017) (lf 3288703017)) (node (lf 117112149942421) (lf 130856648556636) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773452463) (lf 9445777921807710224476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143888236557) (lf 1026927928028200990) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 14899634270) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 6493974567954688507918) (lf 68725718556701) (lf 68725718556701)) (lf 13872528070710259417144)) (node (node (lf 4362346525) (lf 1144021520621748288) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744817) (lf 882803945067020336) (lf 141300197744817) (lf 141300197744817)) (node (lf 17248821409) (lf 8560172037099036901396) (lf 17248821409) (lf 17248821409)) (lf 70927023743041))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 1026907583976079390) (lf 59926672416811) (lf 59926672416811)) (node (lf 1810637) (lf 122056528871456) (lf 1810637) (lf 1810637)) (node (lf 136904835670185) (lf 9445723847825856102436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995944616) (lf 1035944470044786772) (lf 105564995944616) (lf 105564995944616)) (node (lf 14967038151) (lf 5903624713299868942348) (lf 14967038151) (lf 14967038151)) (lf 111225898279995991999184944)) (node (node (lf 10537361549) (lf 107213658914856) (lf 10537361549) (lf 10537361549)) (node (lf 16980123835) (lf 1112496869495832588) (lf 16980123835) (lf 16980123835)) (node (lf 9298167940976811344076) (lf 990869989521440782) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816747)) (node (node (lf 1008911880453079192) (lf 117660831318102) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 811075) (lf 1153049059969204328) (lf 811075) (lf 811075)) (node (lf 128108474425509) (lf 8781388854094412939290) (lf 128108474425509) (lf 128108474425509)) (lf 141304358969537))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 1008898683024703528) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695943) (lf 13153894442) (lf 1695943) (lf 1695943)) (node (lf 68727060930667) (lf 1044956066809085994) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14429659287) (lf 3211649) (lf 14429659287) (lf 14429659287)) (node (lf 16443154581) (lf 1135043453861691504) (lf 16443154581) (lf 16443154581)) (node (lf 16711852185) (lf 9445453618654073847820) (lf 16711852185) (lf 16711852185)) (lf 1728691)) (node (node (lf 52229017165851) (lf 900827139535339566) (lf 52229017165851) (lf 52229017165851)) (node (lf 864793395117523100) (lf 1153019920428040206) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 123710025195679) (lf 8707908115977032499214) (lf 123710025195679) (lf 123710025195679)) (lf 16980599005)) (node (node (lf 125905424130181) (lf 1117019164512288870) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412670170696942895236) (lf 129751768203276) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003056068993060733092) (lf 6493992592248802672672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3383707))) (node (node (node (lf 3020136461) (lf 3490135) (lf 3020136461) (lf 3020136461)) (node (lf 131403384938639) (lf 9371909854331165917228) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034056904) (lf 108864805060676) (lf 15034056904) (lf 15034056904)) (node (lf 1135037413930598604) (lf 8560289146082511536176) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 12416458905) (lf 878304192388087836) (lf 12416458905) (lf 12416458905)) (node (lf 2023615) (lf 10738393120) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 8781695091172493295628) (lf 16846135515) (lf 16846135515)) (lf 16980549861)) (node (node (lf 122608365592719) (lf 1135014320561684532) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575583) (lf 999897534305124384) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 7231862348601457147924) (lf 15101321437) (lf 15101321437)) (lf 141304358887615)) (node (node (lf 15503581351) (lf 6198817663272125448220) (lf 15503581351) (lf 15503581351)) (node (lf 1646791) (lf 140747018862606) (lf 1646791) (lf 1646791)) (node (lf 9076870067985174806694) (lf 8117450185926272122912) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375385)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 9372062967922403770396) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794243) (lf 120956614574106) (lf 1794243) (lf 1794243)) (node (lf 66527500509225) (lf 1044925280483098660) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288604687) (lf 3260781) (lf 3288604687) (lf 3288604687)) (node (lf 4362477609) (lf 1144019866925006912) (lf 4362477609) (lf 4362477609)) (node (lf 14295802005) (lf 130856782774366) (lf 14295802005) (lf 14295802005)) (lf 1144045712696787118)) (node (node (lf 51129237069837) (lf 1144021518340046878) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 15839158380) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726917660) (lf 9445453619753585475598) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141303956185273)) (node (node (lf 88521357631641) (lf 1117002671837872200) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953460897) (lf 1044942877702815812) (lf 12953460897) (lf 12953460897)) (node (lf 15772459235) (lf 8560280123490093989908) (lf 15772459235) (lf 15772459235)) (lf 70926889590849))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 9371720700947792756776) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 140748226822176) (lf 15906480325) (lf 15906480325)) (node (lf 1117020816129196200) (lf 9445804912619148918820) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 83418980840616371656237060) (lf 3375481) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1532083) (lf 1117015860944175200) (lf 1532083) (lf 1532083)) (node (lf 15101255893) (lf 8117234002149041668108) (lf 15101255893) (lf 15101255893)) (lf 2056437)) (node (node (lf 10805813397) (lf 878300894926897196) (lf 10805813397) (lf 10805813397)) (node (lf 16980074669) (lf 1062947927746248716) (lf 16980074669) (lf 16980074669)) (node (lf 9298154428528259072156) (lf 7231916388498450808846) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16846119099)) (node (node (lf 11208532131) (lf 1035951072684589152) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 78074720927756) (lf 1859779) (lf 1859779)) (node (lf 134706081112293) (lf 1071941381091835930) (lf 134706081112293) (lf 134706081112293)) (lf 1157564759124410592))) (node (node (node (lf 13355835527) (lf 3293511) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 8486529186987256873000) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966972615) (lf 15570108458) (lf 14966972615) (lf 14966972615)) (node (lf 62129722662957) (lf 1071984262045827114) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 14429642887) (lf 878307490654584856) (lf 14429642887) (lf 14429642887)) (node (lf 516135) (lf 9395658764) (lf 516135) (lf 516135)) (node (lf 16711753881) (lf 8707601870102859120652) (lf 16711753881) (lf 16711753881)) (lf 8121131109)) (node (node (lf 105014166282395) (lf 95665028358190) (lf 105014166282395) (lf 105014166282395)) (node (lf 1135009372759752860) (lf 1112496870032703508) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 9371954918371161194702) (lf 8117261028144852451348) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 17249050861)) (node (node (lf 8412526037914533249156) (lf 138551552344176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848834) (lf 84671925010446) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 61029942616135) (lf 8560027928508030550048) (lf 61029942616135) (lf 61029942616135)) (lf 3260685))) (node (node (node (lf 918828891447050372) (lf 3277149) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071953480082833550) (lf 1116987273641852972) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8043744303020015894674) (lf 129755526299716) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298226494919463764140) (lf 8560280149878373056580) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 32437539397651) (lf 1008913529384468508) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653869361316282518) (lf 1466410) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 6051198666989325418510) (lf 14967070875) (lf 14967070875)) (lf 16443547829)) (node (node (lf 8191210140627843104910) (lf 1116999922454822970) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 1153057305031344160) (lf 17114325179) (lf 17114325179)) (node (lf 15101321377) (lf 792714901499232276) (lf 15101321377) (lf 15101321377)) (lf 9445881521099733975230)) (node (node (lf 57728185999397) (lf 756690506821730332) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012101) (lf 9932455956) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 8781532972581023940640) (lf 57731273498697) (lf 57731273498697)) (lf 3162395)))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 1138823) (lf 1138823)) (node (lf 58827831861283) (lf 8264916051025648255006) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 130852219371546) (lf 1679437) (lf 1679437)) (node (lf 128108608659657) (lf 8117360116132747804708) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 8486529204579442917448) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007206549) (lf 140753058660456) (lf 134705007206549) (lf 134705007206549)) (lf 62129856946225)) (node (node (lf 51129237020685) (lf 878300894658461736) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104751532957909034) (lf 17181335680) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 139103322218715) (lf 8117306060842591354894) (lf 139103322218715) (lf 139103322218715)) (lf 2056315)) (node (node (lf 123705863954585) (lf 1008922877850550356) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695665) (lf 1112519962998456388) (lf 141300197695665) (lf 141300197695665)) (node (lf 8634112179769926238370) (lf 9445732846229017837588) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926621089889))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 11879686309) (lf 837761897184313384) (lf 11879686309) (lf 11879686309)) (node (lf 15906480269) (lf 108862657576996) (lf 15906480269) (lf 15906480269)) (node (lf 7315742763) (lf 1071953475719790634) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230220957885309074) (lf 3473785) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11363716797751741530148) (lf 9372063005305799114848) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101255833) (lf 7231817308207136849932) (lf 15101255833) (lf 15101255833)) (lf 2056439)) (node (node (lf 14832378013) (lf 1008913530458210348) (lf 14832378013) (lf 14832378013)) (node (lf 16980123829) (lf 806232303759261710) (lf 16980123829) (lf 16980123829)) (node (lf 53332690001951) (lf 7305793436785970806798) (lf 53332690001951) (lf 53332690001951)) (lf 68727732019293)) (node (node (lf 29140078370853) (lf 1144037463741677664) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 90169349013516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108474179749) (lf 8707655920994969059354) (lf 128108474179749) (lf 128108474179749)) (lf 1157563659344150720))) (node (node (node (lf 106507) (lf 3244363) (lf 106507) (lf 106507)) (node (lf 91276186993368266130636814) (lf 9150620980841263448104) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14966972559) (lf 107763951239216) (lf 14966972559) (lf 14966972559)) (node (lf 110016824881924623630630956) (lf 8117450194722365145136) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1261038683667218452) (lf 1116999920173121560) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1515687) (lf 12013649934) (lf 1515687) (lf 1515687)) (node (lf 1117015867253129368) (lf 1062926485121482764) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8389566549)) (node (node (lf 105014166282383) (lf 1144021519413788718) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592303) (lf 1112496870435356698) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918370892693662) (lf 7305631310497920057364) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16980549853)) (node (node (lf 3154452519) (lf 1135043458626453624) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489772093634) (lf 96766553096206) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 131407277777095) (lf 999887084515049504) (lf 131407277777095) (lf 131407277777095)) (lf 3211535))) (node (node (node (lf 3154239495) (lf 3211615) (lf 3154239495) (lf 3154239495)) (node (lf 26941189365801) (lf 9371954891426951331886) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879364) (lf 122059079008326) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826572574823) (lf 8707908145663846449220) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 102815008792731) (lf 1116999920441557020) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 13154803780) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 6051225688587089690638) (lf 1810525) (lf 1810525)) (lf 974935)) (node (node (lf 18144022470681) (lf 954870336271843392) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 135802839924778) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 1071938082556952596) (lf 1843421) (lf 1843421)) (lf 70927023841401)) (node (node (lf 10920940896786848227366) (lf 774704905331245084) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 745539) (lf 120956211920916) (lf 745539) (lf 745539)) (node (lf 62129454243881) (lf 8191345248612301635616) (lf 62129454243881) (lf 62129454243881)) (lf 3326235))))) (node (node (node (node (node (lf 548869) (lf 3375401) (lf 548869) (lf 548869)) (node (lf 101716705222821) (lf 9298167905236374257692) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 140747421515796) (lf 1679555) (lf 1679555)) (node (lf 62129454227497) (lf 9445732852826087604256) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 783713206178758790) (lf 3514795) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 62126769446959) (lf 9150593972437638709312) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 122060555403356) (lf 14295916693) (lf 14295916693)) (node (lf 110620845065368920025317422) (lf 9445777909713082318918) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8043618172539877081226) (lf 878304192522305566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 14765416540) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 9445426598155821203470) (lf 53332555767837) (lf 53332555767837)) (lf 2039929)) (node (node (lf 4362346527) (lf 107215269527616) (lf 4362346527) (lf 4362346527)) (node (lf 11806492703664302850080) (lf 135805256138794) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 141302345474209) (lf 8707655917696434176020) (lf 141302345474209) (lf 141302345474209)) (lf 70927023808609))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8486511167091189219358) (lf 1417261) (lf 1417261)) (node (lf 6241755149) (lf 107762877497376) (lf 6241755149) (lf 6241755149)) (node (lf 136904835899593) (lf 8781532974780047196196) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3342703) (lf 1220629) (lf 1220629)) (node (lf 97318457409704) (lf 1135017065582559304) (lf 97318457409704) (lf 97318457409704)) (node (lf 12618104419007622332438) (lf 6493893502061884063756) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 62129722695729)) (node (node (lf 86322065875085) (lf 1026927928699289640) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953542837) (lf 1112473779751305228) (lf 12953542837) (lf 12953542837)) (node (lf 139103322218701) (lf 792711602964348942) (lf 139103322218701) (lf 139103322218701)) (lf 16980599019)) (node (node (lf 1008894837821505688) (lf 1144030866671910996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 565315) (lf 1062977067421630568) (lf 565315) (lf 565315)) (node (lf 57731139018789) (lf 8117288053041151606810) (lf 57731139018789) (lf 57731139018789)) (lf 141304359002361))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 9150485872852442087464) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 130852890460196) (lf 7449862223) (lf 7449862223)) (node (lf 16040943843) (lf 999907975236206634) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 101716973625493) (lf 1144039658134306916) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239449) (lf 8117288045344570212364) (lf 15101239449) (lf 15101239449)) (lf 2056371)) (node (node (lf 8117288054694580748428) (lf 1144021519279570988) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980025517) (lf 999897533097164814) (lf 16980025517) (lf 16980025517)) (node (lf 105785658228184424664186958) (lf 8560181040999756775438) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17249050875)) (node (node (lf 88255274414894044026257412) (lf 1144039658134208579) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 120955675049996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9003074085041039229124) (lf 9445732849527552720922) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3326211))) (node (node (node (lf 1171595) (lf 3539285) (lf 1171595) (lf 1171595)) (node (lf 105015240155279) (lf 900814490990870572) (lf 105015240155279) (lf 105015240155279)) (node (lf 13826097352) (lf 129754184122416) (lf 13826097352) (lf 13826097352)) (node (lf 139104127639781) (lf 8117459201921619902512) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101715631349909) (lf 878296495806578716) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466519) (lf 16577151002) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 8560172032700990390284) (lf 6376087579) (lf 6376087579)) (lf 16712114405)) (node (node (lf 122606218076303) (lf 1026927929504596020) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 882803943993278496) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329633) (lf 9445453623052120358932) (lf 70925010329633) (lf 70925010329633)) (lf 115457138711704186634747966)) (node (node (lf 11745419427) (lf 1026904285441196056) (lf 11745419427) (lf 11745419427)) (node (lf 57729259987013) (lf 127552879132686) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 8707655924293503942688) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3522857) (lf 548883) (lf 548883)) (node (lf 828759099802173604) (lf 1116978477548830748) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794255) (lf 96767358402586) (lf 1794255) (lf 1794255)) (node (lf 66528037642313) (lf 882795691481841700) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842271574514024582) (lf 3178861) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4362477613) (lf 1035933474928508992) (lf 4362477613) (lf 4362477613)) (node (lf 14832804037) (lf 140752253354076) (lf 14832804037) (lf 14832804037)) (node (lf 1144045712696983758) (lf 9445777922907221852254) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 51129505521691) (lf 107212987826206) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622837) (lf 16577708126) (lf 16711622837) (lf 16711622837)) (node (lf 105181121531399715726983244) (lf 7231844330904412749838) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 16712114409)) (node (node (lf 4362346521) (lf 954873085252239432) (lf 4362346521) (lf 4362346521)) (node (lf 141300197744801) (lf 1112496871911751728) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248821409) (lf 8707745989688981749780) (lf 17248821409) (lf 17248821409)) (lf 70927023611969))) (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 1144001175227334686) (lf 24741897609229) (lf 24741897609229)) (node (lf 1941709) (lf 127554087092256) (lf 1941709) (lf 1941709)) (node (lf 1117020816129425608) (lf 8781695104366632828964) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (node (lf 434227) (lf 1144031961552912470) (lf 434227) (lf 434227)) (node (lf 14967038103) (lf 666609713483513868) (lf 14967038103) (lf 14967038103)) (lf 13577380161132323209264)) (node (node (lf 121506572230797) (lf 1116999921246863400) (lf 121506572230797) (lf 121506572230797)) (node (lf 12550840493) (lf 891811141905858572) (lf 12550840493) (lf 12550840493)) (node (lf 8265136760400524181660) (lf 999877188910399502) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17114816731)) (node (node (lf 1008911880453062808) (lf 1117010368419266646) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1614019) (lf 1153057309863182440) (lf 1614019) (lf 1614019)) (node (lf 130307497681093) (lf 891797393312661530) (lf 130307497681093) (lf 130307497681093)) (lf 141304358772929))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 15906218125) (lf 9150593959243499175976) (lf 15906218125) (lf 15906218125)) (node (lf 1827023) (lf 13288128554) (lf 1827023) (lf 1827023)) (node (lf 59930565189677) (lf 1071977664975962154) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671546515) (lf 878287699444989976) (lf 10671546515) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 1144050653250650224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950537) (lf 738667307521572876) (lf 16711950537) (lf 16711950537)) (lf 9224480056518695862450)) (node (node (lf 52229017165839) (lf 954870335063883822) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671697354924) (lf 806234503185203220) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 140202833862871) (lf 8781695092272004923406) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719085)) (node (node (lf 6641602578041397330052) (lf 1135033563021803622) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172895966150788) (lf 130851279847436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 7231862355198526914592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178765))) (node (node (node (lf 81000834017453136196747268) (lf 3178845) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131404458745999) (lf 1008900882047959084) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 120959433146436) (lf 5839167571) (lf 5839167571)) (node (lf 1135037413930598572) (lf 8781695110963702595632) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 828750302635278484) (lf 878307490923020316) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1368215) (lf 16577200160) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 8781713105571002810380) (lf 14832853147) (lf 14832853147)) (lf 16980549845)) (node (node (lf 7010483411371519295630) (lf 1144021519816441908) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 1062947929088426016) (lf 17114341567) (lf 17114341567)) (node (lf 123710025212065) (lf 8707601874500905631764) (lf 123710025212065) (lf 123710025212065)) (lf 140203773386943)) (node (node (lf 8486285992611741450374) (lf 8264852999531353325596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 84672327663636) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 8191237162221244547104) (lf 1908841) (lf 1908841)) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 1044936280432255142) (lf 9372080982320913285148) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1925315) (lf 122056126218266) (lf 1925315) (lf 1925315)) (node (lf 108807456308923179341512744) (lf 1062939679261016100) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288604685) (lf 3309933) (lf 3288604685) (lf 3288604685)) (node (lf 62126769446953) (lf 9298276011418640646208) (lf 62126769446953) (lf 62126769446953)) (node (lf 16443416725) (lf 140752387571806) (lf 16443416725) (lf 16443416725)) (lf 1144045712428351662)) (node (node (lf 18143888187405) (lf 878296496611885096) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416524441) (lf 16577822828) (lf 12416524441) (lf 12416524441)) (node (lf 105181121517887267174711324) (lf 738668407033200654) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 17249018041)) (node (node (lf 106113677910173) (lf 1135017070347386952) (lf 106113677910173) (lf 106113677910173)) (node (lf 17248559281) (lf 1112516664463523908) (lf 17248559281) (lf 17248559281)) (node (lf 15369789603) (lf 8707854076080038838292) (lf 15369789603) (lf 15369789603)) (lf 70926889525345))) (node (node (node (lf 2483200005) (lf 3440955) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 8264925063722461151272) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758931085) (lf 11006197796) (lf 13758931085) (lf 13758931085)) (node (lf 1117020815994978472) (lf 882802288551657514) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466531) (lf 1135030259722092640) (lf 1466531) (lf 1466531)) (node (lf 16711868629) (lf 8707529812508821061644) (lf 16711868629) (lf 16711868629)) (lf 2007267)) (node (node (lf 121506840682645) (lf 878307491996762156) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980074653) (lf 1071955127001006092) (lf 16980074653) (lf 16980074653)) (node (lf 9298167940976408625308) (lf 8117360104038119899150) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9372081034554964132026)) (node (node (lf 15235063971) (lf 123158389456992) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 81373255860236) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 1153006175592464410) (lf 130307766132933) (lf 130307766132933)) (lf 1157564759124410560))) (node (node (node (lf 13355901063) (lf 3408201) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060971) (lf 1026913081534218280) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040714439) (lf 15838576682) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930605) (lf 1153049056546455594) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7895918115861830975622) (lf 954870333587488792) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123072213014) (lf 12013633548) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117015867253227720) (lf 792710503452721164) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 8121131093)) (node (node (lf 122606352326811) (lf 107214061568046) (lf 122606352326811) (lf 122606352326811)) (node (lf 1135012671294636188) (lf 1044933529773604884) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 8265145767599913156766) (lf 6051252713483388846100) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 17249050845)) (node (node (lf 8412526040113556504708) (lf 139646433361931) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 87970459942926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 8707601881097975398432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293453))) (node (node (node (lf 918828892453707914) (lf 3293533) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1071961176731410574) (lf 1144008871808729132) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1744981) (lf 130855037943876) (lf 1744981) (lf 1744981)) (node (lf 1135037413527748780) (lf 8560289157077627813956) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 50031738724379) (lf 1035935127148740636) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 2023466) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 666610812995141646) (lf 14698569883) (lf 14698569883)) (lf 991351)) (node (node (lf 8191210140627843072142) (lf 1135014320964337722) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 882803944261713956) (lf 12819226783) (lf 12819226783)) (node (lf 17248821471) (lf 882786895388819476) (lf 17248821471) (lf 17248821471)) (lf 9445881518900173848766)) (node (node (lf 89464347826477860678582308) (lf 9150341751067296202780) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1908937) (lf 96766955749396) (lf 1908937) (lf 1908937)) (node (lf 57731273498665) (lf 9445615759235775758368) (lf 57731273498665) (lf 57731273498665)) (lf 3195163)))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 9371720695450234617886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6241755205) (lf 140747824168986) (lf 6241755205) (lf 6241755205)) (node (lf 128108608659625) (lf 8707655926492527198244) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10134659219) (lf 3244399) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 1026930673720262728) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 130857722298476) (lf 134704470204565) (lf 134704470204565)) (lf 70926084202601)) (node (node (lf 88521223397525) (lf 878304193193394216) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957909018) (lf 17181892736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 121510733455517) (lf 8191093037137563779086) (lf 121510733455517) (lf 121510733455517)) (lf 8523849851)) (node (node (lf 123708011454623) (lf 1035944475614822484) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 1112516664597741638) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876069) (lf 8781695095570539806740) (lf 1876069) (lf 1876069)) (lf 70926621089857))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 8265006128515753967656) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 120957285662756) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 1044942872669356074) (lf 7449960491) (lf 7449960491))) (node (node (lf 7822230218758660702340) (lf 3539321) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716797751741530132) (lf 1035953266137808996) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711868617) (lf 8117261023746805940236) (lf 16711868617) (lf 16711868617)) (lf 2023651)) (node (node (lf 10537312397) (lf 1026927928967725100) (lf 10537312397) (lf 10537312397)) (node (lf 12953428125) (lf 98415820488718) (lf 12953428125) (lf 12953428125)) (node (lf 69825498701855) (lf 8191237152325639897102) (lf 69825498701855) (lf 69825498701855)) (lf 70926889492573)) (node (node (lf 55528357437477) (lf 1035953271707844708) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 9395585036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134706081079493) (lf 8191237158922709663770) (lf 134706081079493) (lf 134706081079493)) (lf 3162371))) (node (node (node (lf 122891) (lf 3260747) (lf 122891) (lf 122891)) (node (lf 91277957943850287122169894) (lf 1116985074618597416) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040714383) (lf 108863462883376) (lf 16040714383) (lf 16040714383)) (node (lf 110016382146554406048989228) (lf 8560172052492199690288) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1261038684137005078) (lf 1135014318682636312) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1515671) (lf 16577052686) (lf 1515671) (lf 1515671)) (node (lf 1117015867118911640) (lf 7231916387398939181068) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8389566517)) (node (node (lf 122606352326799) (lf 878307492533633076) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 1112516661644951578) (lf 4362592287) (lf 4362592287)) (node (lf 9371950412022486253726) (lf 8117288049742616723476) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 16980484317)) (node (node (lf 6912548903) (lf 1144050657881211000) (lf 6912548903) (lf 6912548903)) (node (lf 7896134315035445444742) (lf 107761669537806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777063) (lf 1071944679626719264) (lf 131407277777063) (lf 131407277777063)) (lf 3244303))) (node (node (node (lf 3154370575) (lf 3277151) (lf 3154370575) (lf 3154370575)) (node (lf 3288719405) (lf 1144009971320356910) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509879316) (lf 127556637229126) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856897071) (lf 8781695121958818873412) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 6862900449933387776138) (lf 1135014318951071772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 16577495108) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057755) (lf 693632410759413774) (lf 68725987057755) (lf 68725987057755)) (lf 2040055)) (node (node (lf 2214846493) (lf 963877535526600768) (lf 2214846493) (lf 2214846493)) (node (lf 70922862469153) (lf 108863664209962) (lf 70922862469153) (lf 70922862469153)) (node (lf 17248821469) (lf 1153002877057581076) (lf 17248821469) (lf 17248821469)) (lf 70927023841393)) (node (node (lf 10920940896786848227364) (lf 9297933718055750565916) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 876611) (lf 122055723565076) (lf 876611) (lf 876611)) (node (lf 66527500754985) (lf 8560280130087163756576) (lf 66527500754985) (lf 66527500754985)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p35427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22a7eec309062602e2239c47309f53f6e0b182f49fb313ac3674fd78e26137a3fbc8c30fed3f5601380be9fa718dc31a85930bd93f461d7842b07913ed603384f502ce3ed23e8c8c30fa13f3e1d9841a9f9b0dfc39f8a929f970ebc02383ca9f0b01a47c24fc9930226343c3898890eb21d445188489f8f13a42974fb59f6a04027e2c72f0ee93ea61fb846a9f4f16147d448119f4e20423a8c75108123e3a7e1c5791f513f063b6826f0d293efe04b8bc89f7b10c42344fbb8ad214527dcc097179d222645d88889f1715ac7c548af915e1ac27dbc02103a53ed600f80889dbb019476e4fb3808a0ebc21583ce9f5f10cc7d74fb1885611a27d7c3af0a5a12642448fa29f5b0f9423247e991661fa27d5c56d1f5310b423447f58fea3e9e46088429f4b1c4c3da456f89d215ba7d1c41b1f43192432386ce8ea3057c3a8408d80ce02327cfc42d0b0a11927cec02908351d462bd87509f371dac34a4f99876a1b3a7cbc09517c13e562b185149f270b1c05f4f919da6223a7c7c57708d11f6641c87d89f1b123c2974f8b892614ba438c8c310e13e2638987ba9f0f01a40508ef29f0b028427a81009f0704ec0394f818e0a1c042af4f7f8e0a1c042aa4f7d85ca1b2c2f34f7b881610142ee86928c2f185c1e04f79827a06ba3fcc8a30ff11d463b5855a8e8f1d1c3a886ce9eef1c5c26e42a5847a0a927bac7130f793dce3308f718aba21da1c7c38f073e0bd27b7c2b9056e00b27b6ce9b0cc1225e44188970cc13dae022843309360f227b4c15902ba0bd27b3c429006201bc74d865e8abb220c44b43cd808e0f322acc55d081e15627b2c4110832155a415c70106ea20aa3bac7010ee93d8e07481ae9ec30b7c16d81788adf15bc299486390c6100a7afc58f08d1224646188909ebb19b4128431f856203cc18f4f5b85620c7a465c2df05b605ba464c8cb11913d6637f83190e353d5e273815101f1211646188449eab03e475087ce9ea71f6441c884c9ea302b415f4833919620ca7a7c1151aa53d3608a8c089e9707942f4483b90760e027a4c06d01e632aa79fc36b1e7d3d1e6ad8cb3021a354a7a2c5ab0d9d3d0e78e82be9e171bfc7854f41869619c2785c3191e15036e06d82be9e7f078c15082709e7b1bfc314871a9e771bfc7854f3989061b3a79bc36d07453c7e37b82ff1e3d3cd60f182789e5f0de434948698dee1b5c252870b1e5e21a2414cb1105e91f2e3e58828857f0abc15f4f338e021c943b84f31823a044460a4f2f919622d2792c3070dee3c92456cf2303f92036456880c9e5b154c0b84f2b856a1cc41924f29907a22e645d88b89e4f01fc5eb426180fe0982792c1fd0e163c8e40688ad11793c8618386f7055e1b640de8f1f8e160af478ecf0f116d32e61bd816e82eb124c060417182e20bac0ba4823822632e23e4c7c910451fbe2e386c30ec11f263e487ef01b920fe3e5883e9e3715f42974f198b26171a3f8c8bb0fe1222e456888a9e2f1bfc3738f1105ba1c6a78ac6ff0dd60c3c38d40db9e2a036a3f6cefb0fd93c5678787ee9e270b7416d87730d86179a788c5930bd13c3e463882290571cc43ba47cd8f9a20ac16b480b9176202a786c0ad17e53c2e372871a915722b44554d51823635423f9c30503fa037c40688ad0fe53c2639286ce9e0f177c17a4f0582a23022781c70106f21dd43bb86c704ca0bd206bc0d705e9357e08a810d1abd3c061fb84669dff0ad438087310d9d0b3e15982ce9c77398439f8e5c99af338471d823b19ad3386117823119c13836390831d85620c72668ce1f19a208cc7064efd885208cc31e86609df7232c4344ef98e4a1dca13bc22f18ad09d613a82e904ed3bde2c080e9026e06ba77acef5016107be0da81ee9deb21243f5c8a30fd53bce27781008ba31c0c0f4859b0bcd172e2e586b70ba13bc65458ab90f3e2af2777c2db05d20852776ca91159a1e0c5674eeb827601040394ee98de6171a773c7af06de1dd2772c317042d3b8e01f8e98826704cc770c065007a01ca1c6c39d071a0bd2446c4ad07bd185e42586170f8b1f14446424d80ca093421e803f00e93b7e44988479166211a76ec43b007a05040394e9380823a4a130c26105ae207c45d882c87c30ec41f04edb80ca010421b80749db3168c3528ac2847f08fc03a421983ca17aa109c21305ba086276bc06701153b563538ed09d33019474c421f80c6087a769c8c110213b4621085a30cbd3b3e28a8ecd8faa3b2e45188749d930e9c2d483c09d8f0e9c21085a900760f0240cc7c510313b16320841a838f00ec1d383c1038e3b0e42588039106200a760c45108a609e275fc6410ce1204e46188129d3b3a744094ebd88a6119a75dc4f508353ae631f8257043d3ade01d81f30b4e071275ac319041d3ace18983a29d6310c4233484f9182213a757c69d0cbd3ab631e865e9d57138c2a54ea9902223043e74ea7885e3a9622884669d2b0dec3928e949d47090433847db91821f6a750c8c10fe93a7e3fb8e9d91861f7274dc89711061f5a74cc43100e93a5e0e287d3100322cc400446d88a6022a235c46b080a11b2252c46f09493a5638085530f521dd20e6c45b0d2d07260e481cd00593a4e21b83ca8d1b1c043468ac983da17b252ece931592181c52e4e938be217dc52f4205841a081417a45d785f20e0a2c8c5910bad) (ReplayFast.packedGroup 6 0x1ba861c48b211d43060b5816d05e922961bb88a4a083159482050bf84a63b5a85ec12b2177028408250b9829a139c07c4f9381d63e4a85bc63f043d42d622f8088a167014402982f4a14310d48504ff988863fe27edc1651fb542c601081d4a15f1f3440381fca15b03ac07182f4a157016417a50a9813a02c2853c4a908e9429621c8759093a14d2851c6411d7701a475d50a18b863a8a84fc1e304e53c7e22b8f1ea13b158c287509b8bba18ca84cc43d048e01da84bc151118d425624980bca127161c2994fb588be3ed21eac4430baa0f52848cf530781423e322908d8c861b3a845c1570201422604e8111115d421e3a98672a10b094c2e98692a01308bc31f81b32011420e3ec8862a1033f643678645083541fe31f8858a0fb216443e507b875e10d420d503d888640f2061c435018541e60518474a0ef009c0e940c38b863f2a05ec0c3002e02f283ac0ed035d0f1621a85af0b7e0f147ec85350cce106a839c4f70d9d41c67ab826b011605740ac8f691f9f08141cd82aa8e931d643a48fd91f9e1b3a837c209054d41b60a9900a9d4719047515061883e4182835c4591dad41a623d80b0a0cf0f9c831506580160f62831c5a70781418623d83bea0bf091c76d505d8e2616343de505b8b1a41663de87bb0e4a1de282bc3750e621de27a2c5b51e8941562c985e6a0a710142088670a0a33da4044808d00a2099c17a504f8112413602882f4a0971fe420150498b3e19c2823c45d0ab54116273904390c61ff407c504189c6144281ec5a707ce40f281fc84f108540f61e085d51086213c1ec503b8b7219c281cc4350b6e19c2814d029205d40de2d481b30cc63e4410f5015807240527d2c76b1f491f1e3e3884ca06b1dac2aa50338aba1f0a818c3e501d216347eb502f813a044c07c4e9d81063a7410f502d827610ec03b502b884a1cfc35486648c9f11ec01c84250ca2193c28b88751ffd40a63fa8ffea04f06cc10f50258bba0f72811c84309ca20ba75dc45b1d75172637985c8a043109439f86a90cc1407e25683dca03b204c02f863d04aa2164008821ea03718f40d987c710c5406600a8088a027404c10f501790de144280ac65f1dbe3ffa809c81b10c5404621b804100e5403e20c868ea01b1de43db459d836e1672805c11f1fc5402612d821ea00f138c431448d891a1b3a802c3a10555400e08e803100dd400602283ce8b8b16cc2e286ce9fff11ec1e14ff580863fd27fec8830d0d3fee75084e501f2003c41740fb89ca027407d4ff98baa0f627fbc3d90d0e3fce44188549fc702840804fc18866011424d83ce9f6b09ac76b4f9b89ce231a7bec0e101ce0bd27b3c45707bd16762d685db0b393d5e135845f01193d5622c8055011d3c7e2ee83e09e27002c0414eb988b201540444d5f84120ab230bc3a70c2d338602e8f66918f00c47aa48c58db23c7a461c4511ebd1d4622d87509183117c7e048bb88b63e3a459c58908d122c622d8f9a915f01847ab489b84523382446c1111abd221e3808f1290831154446423f80ca08fa111c0630445164637d85908bb31bec2ec43bf874e0efa112c0630449088603182208ecf018c75c43c3874e0f0a1dec3a707790f061d383c0894b1bf4252470d8dee1c32384c6f70e111c2e37b870a894f1bf425346f98df21d9a1edc3a907b503ee03080fa87ab0ea41ea43d987520f6207cc06101f10af615782bc85830abc160408380be020a1ebc3a907ad175e1ad85d680df0174037483988ba3ed2407c841101d1f0645d87c08f8f20e43e3481b9072206a402c83910091ff641c87fc8fc720e43f1485991862162009c8c3002521b6443886c90cb221c432487b918e22ba430c8c7118920d6463883490a722cc429482f918220ba3dfc8c10f7d217e460889a90bb230443d46b191621ac2201c85f0805216e42e840290b3216c201483190c2100a417c85908050b5e41882d6905b20bc16b47c1905a0b5a009c7c100251f1e3e380128f871f0c00947bf8f7e004a7b5c4211fc53d2e09080730812040279ec7031e953be63808ef89e2f0c6479e43cd875e0f3230dc61b1e2d3c463818f109dcf1c047734ef380d23bca10cc7030431040e034810281ff01a407f410580d20412083c069020d0f8e1d883e287bb0ec41ee408780ce021a047c067011d1dc63808770864b0ad419247798e021de23b9c7010ee50406034810088eb0ecc23a407780ca01da03cc06500f101c603280708e371bfc38d43c9875e0f223bbc7010eed17a638185e895931c0c56445ed8e0617b22f2c7030bc9179e38185e68bd71c0c2f543df87620f7a2cec3b50b390f1e1d783c6879f0ebc1e743cb875e0f2a0dcc2b703710226033808888db019c236407580ca01d2039c06500e512ce38284b29d270ebc7f9408b88be022a360c6c11ef9228e1d78f6a91430ebc749487f8d12152c45088a310fd3d5602e8111013a3d540374ff585ea039c16380b89fe7011c21984990b8a0f3a7f8c5811f193f662768fd89f1b10cc7c64fef880a103c29748a584c60bd2441c88311493fb602e863d04663d9a7f5c7650d113fa622f826b0d253f9e12986869f07019421d8f829fcb18ec3444fe387823f8676f865e9dd710cc0328eea9fbf0ebc219848f008e0f22105c42d0b0611a20ecc20b05e907460ec801903a1022e033805304da)) (q (ReplayFast.packedGroup 6 0xfc1248074a45b092403c51a38762468a8b9c63f22e548ae22c80551d720f7c0a484a30a9148a62c58464a44f15e423252258862472280fc455203d488e25691d2a443012c7fc521f84d641aa7dbc0151f6d4876343921b9036229a90cc5930bc9485e0488d429c8308bc72051e1889a478290ac0d90ac206b2909c0151d31484625186850ba60f727bcc3951ef1483e16481cea41b015478f520b82523e12904c13507320d5a8eac63f23a916c62e085b10d9d21fe0448ed70292094c43f514f8812453a7fac0430592075401382b7036a3fd22f0c45f00aa17841f04f9d80d213e41918f9ca40f10bc2334fcb88563f2a902c2cb0d9d3b2601d8ec9109620642ae85a9084206cc118863d038e45e433182bb06361ce41aa5203887a093c03b5201886208fa8e4c571239147fe272810f01f147f62118035077d469625191a4a3f710b43e451f984ce098c8a28f69035947de226857d23c147d62b68464a3e70efc43a850e871f02240d6805100a60e3a8f8c84b23df157432d51ed8b1211aa8f5c4b508c947a60a98eb8a3cf10ac1f583c8a3cb102423251e3814a11d28f0c3ed08c9477e0af8eb8a3bb0e4410382aca157015c85551db886e0f228ecc37b020d452e097914aa3af059c08351d58eca1a128e9c4e908aa155200cc027003202fa7eac0431faa075a8e8c1f71e461c2a8e7c46f08fd47363058f24a397015422c83dea04b115c8124f9d9f3a0412443c8870aa942c600a90b0a393113c23251c7804e07521ebc44507ad47162298088a387050c05e51c18a461bbc3b04d4d8aa6348e1bd87769a43353468d8d210b46348a6a6d1c10b4e16a46a651c19a8616946a051bf808e0f3a8dec24122d105d615982b902e944460319110a377032443451b9829206aa332c3990355197632e83fb0cc946de09e87570a6146d60f98a56a36716ac7ec51b180962f12068c0d1005946be2488fd88d631f2c3584a478096111404146098c12291a4ffc65313fd46b60f98c44a1e31b6487851ab8832103c88fc7030e021a3a552c05707c12a8602180b8813f027c05c46158c3a3c42307c043017a02ec159911e8c13182430786130c0a2962307c60914be183456146098c1e18543048a56948f291c5508a9f0c162a92550c6070c222a82523ca45148e180c52051a988a2118a8d3c2390d3a19828d2c1490aad468e02a8840a343045427280f8a33f2114830510380c6440a29bc04b07b114c629884090a6d46762188072a3373b2c28c519988a611928cbc7650a9546560a2824300ed464e00b8072a3230c5c10a4f6d88523db4037518f872a0aa21ebc04b07ad46362c5846aa31713d40ab8556a05f1394817518990ea145a8c3c58d073206ba8c2c7fd10f1460e3e7806ea3030efc43a8510a2ff114c0a98088a2fb10f4770517b858a02e28bcc63d04453dbe00a801f09de04bc0828079066a14ca3e4c57d08c919de3e482c08cdf19bc20586768e531c942a78ee683cf00b47b781e705e9037e062818501bd1c9e3938729083545de00a802103ad45d6137815d011945ce12b8220a2e30ebc219841aa2df10ec09d852e8f531c943d48760a2db1b64385506b80aa41aa37cc71f0df145ae36e83031ea145a63208672a2cf1c943ba5165885e118a7cac4e31f29458e274845b083544b61d4912c839b1dac0e6516186f61de28afc82f0a2e457631c915b8e7219ca8acc52f0a6e138439c9157905e45564478660847f00fc11f4f659eca15541bd8772a2a7203441250d7a1ae3f8a8a8c15f0359453e20c8670a29b04948a5c4ef0a5d4526028838c893f120c248908e891b127c246514789de04128a2c0ed01ca0bd28a1c7390a6540d622d9034a283100c89fcecb0a1d44f608f81571fc544ee37f8630a11b19dc33887272119422e27a908aa273082412082aca26f16dc75f513588ba057c0445133808e16f41e7513184a60232897c6450c86126424486ce802706cc009501b813a139480d4805900a2262896cff90c76441a895c1b3038944a62ba8556a08b0274822512782be3d5a823c15f208d449601d88111d913dae1d385a30d4e3daa891c4f502ed3b262108ec8a243190434a4f8582ce3e1288fc09f05e944767fe8830a237094c3495119a0fa152288bc237222d43b601d90eca22f18ec88790d0a1f7018431e88630ffa206c87d4ec39d860712864c22d219141fe221907ea22b40fc1e0416b82d60222889c5930d9d43ee87d80f88b5f13cc27885aea22318f4116865f221f1574418510d88ba0222885c03b0b520f0a884c63d105d441e429885aa20b00f409380729f1713a40a08f8aa20718f442c51018c7a08b410f50ff84aa43f631e821ea1eb107c87a83bea1f7003410f50f9887604bc03950f7883e11ec83090f590ea4102879c73f0ad21462878c2ff0e1143be1778272a1db419c7618eb6a1d720441e050e98b320f8a873c4ad21ba179c1f150e588420efa871c85d10dd4386299852f0dde1c9c36750df87e23c7a86ec3b107e2210286dc09d2171436639883750ee5435e1b98104a0c300e4830474390c21d0a86ac0590bce0f722dfc4f909ee16be2d785bf0d9d434e76584028fc3220c3f050d18b523aba867c56b0a5943363ec806e9d5f18ec75750cb89ca42e42b28ea1202d432631e8ed4a18f111c41748a58112229476b50c5a122) (ReplayFast.packedGroup 6 0x32c17a5371909e3fe29b7c63d0462409a7c8c5a30c7a08b47c880051fc13e1e7ed8f86a6db18ec7f04f91a1923e44880536b86e209ca8d7c63f235d470e16491c2a6d309bc7aa533788b24cda9b3c2370aba18f49b18eaca6cb11740b3930fa61e041a756c22d1d594d8e40c880322560a0c813536184ae1a228abc63b0d3a455a2efc2370c7a177a88bc3a7222d405e94184e30aca046423d9016a6bf15ac21d84e9028a14ba0ecc20303b1177e9af935283df177c0f7535584ae08b49aa535f9f22409a2a4c14d09ce15229aec06109ce412c86d535782324d5a9adc76515294d66050812915414d5e23d9040a233138c2b29118a63f018498f5355a16e3e4486853538b5208dc32f5351a1c2106a94eceb9253a41aa9a7c25320d5040e0988102a35f095c343435586360d5285ecda70a5e1d747ec4da78a6646bc2984d5589de42f26a8c267011a0db4154488d911a354408b811d1b4d35464468d511aa94d360e8833d055941de00b9076a6970acc15b81d6a693081c16381d0a68f2b241f785e6a68b108c01a811526824d0e766806e82d701440b5534189ca045428a455f8e021c140af855ea67f0e541ab5331881210643395051808641440e8917703ae08041039331056e413a828c2b3058e4144177933d80a6229299dc26701194ce602a8eb902b2229299bc7030e0a01541f1533582a6040a999c06f1ea60efa998c26702ba021a997c4e509c6305a3fad0610fea40ba996c2450ebe19ba995cbf118564ca68308f5320054c9e0d98ec2a64b091492150b7836642da840c43921014c8e08d9040a64310e433684190a594b6620292d8a63f139c41750c789c618fc86352fd840e4bf298ec2b3056a0d5298dc2b9056a041298cc0cf01962a8298bc08902c6229298ac3e5254d4c4e34a87630a954c4622e816701113bce09281531de64c3e00f8088a61b114c7d3530b87ca4a4a983c0a102524c1a984c0a1260f010c16480c0a0e713e48395285889a4a12982c58b25194c0e22e815f01194c060298ed6a5ff006c01581cea5fb0b0c0e852fb8d6a1b0c2e6504f9ed2413a97cc049217d4bde38280d305e94bd63aa9166a2771c0c89d52f3826a3df40d252f18b7244e4104866f067a0742977c45325214bb615382a906220852975c4390ebe04f42b74feb888e3faa974c3e707814b9e3b28a76a5cb175434f876515954b8e1cd82aca5c31bb42e652df8196229296ec2c903a13b0e01d8ec28cef0bf433b5029807240a280ec22d2039405621290149ff701847fd5037884240da8eac44723a9469e21491a69edf10ec7b7509789ce425a83fc06320fd40f601d903ca197043c86550e788aa439a327c4010c9d3c7617f8f1c9ebf10c47af525b8f22496a833c03b20cd40ee120903aa1a310848684fff80723ffa462c2af11894a8621e92a09f4710ac7d145918be2164292ac2ff24a914de2228536a36f161c8db51958876465296dc43100ed442e210910aa2db0bfc8b6517588be45d2853c4f1214d3e2e21d8f8aa007109c80140fb822603ea7f0c4211fc20f0291dc43b2475476e02091da8b3b191c2ce4f178dce3c5a96cc4110ce54b5e44e8688a48710e492152d5872a0ab2969c4511f4d4b461f2846aa59f0f9c7fc52cd87de113490352cb819605da964c57d08d54b1e227928ca58b113c2bc928ca587113494652c189de049429952bf8d3a1a1a95ec58508d54aee1f69206a573223c33152b789c6152295ac8511ff14ace1179012a5630e540d752af8ac6465a956c58b1d3d03ae075917a90830ec44204f2f9e5e1a3a955cf7d22f5483e021920e9f0f04ac7c352a98d4e197a953c42d0afa4662868c23721a1433e27490cea54b13bc0988534a1ef046487b415582460c840aa80fea547055c27a812302014a861278074a3ef10b48fb529f8baa1a1a94ec37704e54a6e2dc81d2a533175430b529788aa106a94ac101081e022275bceb71003200440a52938b164662948c3f7240d4a3e223911ca51b10bc234451d8a3a106a945c4ad07e24092944c05521bd27fe4ff89fca50f138c28a4f9987663e62942c3ed08cd436e08590daa153042c8544fa3889a0fac233451b875e122428d8fa28b7b0fd42de8fcaa5070ea42718441105d4a06349869106f619242a98774a4ff167c93ec3f3114149ee2cf83c6a27b13d489e5279886a0fd42db83caa4ef162c8b2527589c6145a939c44d08cd452e21d914a9d873b0c1e052718082123c8ed44d9895a1362937c44f08d149b61f98466a4d7138c86352278c761a6432f48af889e489a34bc09d115d1a4634b84110d213c7692a8f1d21e140668ce8453203149a605080fea4cf1c843a252658dc20afa2c8c1e10cfe1642931c6d50c1649861838708a4bf162c234525d899a02e23e1c8030f85496e36986110e1149660ee81f6a4af1b7c15f52558db20af27adc8331eb5494e1198d16a06718f40d990330cbd49461bc8776a49f0dc4192501b806e406a926c7570a65492e1778278a4930904339524784a60aaa922c7550ce540de118863f04b640da921c75f0ce54906119923f885201ba91ec84710b53d2e0a981211e9601cc00f840501113a7e1f6846a915f05444578e9f148d48ee0a2922ca47306cc3b35237895a155291ac75d0d9d48ce274844f0ada156a916c03f245948c62188132a45f))) (q (q (ReplayFast.packedGroup 6 0x4240d78aa9275a18f462a40e5a822163c1d08035084603942d183c1109621342ae880310321f640378109035e14c4a068c3f28263142072c58f006a108c6218c890b525034216820b1936103c31d94010e724eb2066caa5282a039459f85a3074200d421183c11096211c2ae87c50b1e341467d822704660ab40f88b4118b2089c1568201040e0aa4119842300ba0e9c1348af715ea0bd40668c530892138c42d8cf7021204d43278bf499ef33dc0d74cfba822163c01a8423078221343ec83a100de400c08481af19f64eb431e83a10b1e06bc68ec0e917e934162c785a3006a108c1e0884b0f8a15741d08d05044e08cc15681f11a3a2d040ad8c8c9a3b50346284d05a822163c2d1803508460f0442687d9109615741d0806f021206bc68e85318a6218ec6828c8c8a63168c76893ad0d321ce42988c8c9a3b50442c783a1281a314431e93ad19f71ce4a114531a84e14c267ad0ab10812cfe59f823318a92cfe5528b3f265230042c783a1283d2cfe1d084230b1e5044644820b089e324477b8c01212e507460c40e581ca494ca0a8aa501ca00d4211864b076e34841e0884d1096200c40c87d9167e01bc2c7900319ea2f6a554c7390a1a142c3de84cd155133d61d08109035e192c1db8d21282603a467a4b3f81ca2cfc11d815b1a392cfea0a8aa51a8e056c6a440e581ca2a9467d8233167e18ec6994b3f88460e845528d310b4600d41e0884b0aba1f140728cfb044e0ab40f8858f04662cfc6994cf7819606aa5a0c63b167f1a6430c865b0e0e1ce43de40e5954a00d42118d310b460f044218cfb0466089c1d0805d16822cfc2c79411281a477415682a91a5a080413482f5019a34bc03683ed01ca34ac0d79283026a193c67b4d31a82a2a9467d82331a61056ea08858f236e132c7bc40cd889e056c23481ad081203342ab4d4797c60e8401a84230b460f0442687d900de04242c381af282234169e2820a99f700d42118cfb0b460f0442687d900de508468294252759341631d863d1a6533eea109415074200d421183a71a9e163ca08863b1a8e3524105844f1a963bdc67d91831a0a507609293c5035d351e31d842300ba0e9c9948cfb283a49ac6a5913d1a0a13949d183ed1a8d50865529415074200d421194210b460f0442687d900de0424a1293ad0c7a163ca0681af1a5a4ca40748cf6a84f13343de54258e7204241d0858f282206bca11c4d50f7950861d0858f281a35249948cfb283f03a409a81aea83b00d421187cf00de04247b152538476494aa0dc63b0896506602e884b108621342ae882f0fb2198c281806ea82f08ec78fc233186d2a961f294108edb115c2ee8f1f154a1db4102541587ee5042a09c63d204e44ac12981f1200950462c7846aa81f316431d93f8a81b10b446151b9821246e2a05c23d0559502625684550aad3c7e22b85dd1e3e18d455280590e2a0bd43b6c2690eda1a42923c1f1248d501e206840708d1501601a8423109a1f64037884300ba0e9c31d93a30a064eb279cc4911e71500e08d8fbb8e7e3eeaa00c0350a5a14cc23b810926654ffe27781310a654ff63898636a7f7301423d8c8c9faf16247eb535985924d629fccc5327a630329fbc42d219d4246037859f21213fd609a8ff4a30704449e99182a7eb102c34a52878aca4a1a9f9c1430a614fc631d86991da14fbe2d193eea5d3108c01a85a325d14fbe21180350d320f9c94c53ed8b02124c29853eb823a4fa639f8f6ca7cf167c3174f9380863e4a9f2c441263d4f8e1da81b700594f863058a0aa7bf07b42f550b9821a42e29eec6ed0b9d4f6e1198c4aa7b304f429853d786120bd29eac5a71d85385e11a822b1c2d40a62729028a51f0184273928ea53b015422c83e120d607b494e52959dbe40827a5d2951e954f4e223931ea47b138c91e9060a7a318ec88e5185a792461481753cf9ee219729e6d06110ea4f2295bc4a302924ada94ac015002e054c0909294a797022400f80b9061206929e4c4e508f6044c28842c7858e02f29e3c7050e0215629e2c4cb1fdd4f0e12b863f0366404a9e0c393035d4efe22f91750116413c8a293bd872606b2993c5a704524c9a9ddc4e72773216444e510980c644229dbc0e9026a0b2405e47ab8f563be29dac63d177d4ece425855d21922efa162c13507260b140d784c301794ec60d693af86d609ca9d6c42107823b7c33153ab88ee43929d4c63b24d54e9e42390e4a74b009c55053a38c76110c41753a18c76110c42c539f86de1dda853c487214d470e24991c2a73b01440b9539b84a64e669b78c4aa337418423d8119233621229cbc14d09ce152a853c0a3214d4e561a380bca18f18f411686609f4b018c86347478ae616747d2874709e212a481a47a586fe1d943d2539380723daa9c8c63b0cc14e3e2cf83bca71b012476b50bb824e42ea9c5c299130d4e0631d869d27013ff62218ffca7134d9c4255125a24a4dba9c3c5a926cd3e463538f908a930184273907d0a913ff62ea8ffca70b0d140ea4ffd8b461a7431d842107823f8430b884b04fa3ff2877c2eb21dd41160309044a70716a47614dd58b52168c6ea4f239e461c229c0c03b0b5208dc7f0537f85660adc0ea537d8baa46ba9bcc76b26f1418e01d9062a6f704fc03853798ae61eea9bbc2b3056e1aec36585c703a94dd60948104a6e7) (ReplayFast.packedGroup 6 0x8cc6d7869b0d4a39526d7c2331b5e3162725c46d011a014c5c58b891c8f491c7b44e458e721cfc1ab813d1c9d36be72582331ae20334229803508460e9c31d92530b460f047b1884b10861ce439f8883109e39142369303011a01240a98ff91b5e4f4c7234e4584a63fac629913500923fe472284e9027a351a929c233019a114c67d93a508da0234029815d170a2e1c92953a58466089c066845319f6098c1338b85170e413c1ca92fd0586167c7b187390e7e0d5c09e8e4c9c9708cc1138d71019a114c67d933720d601541318e4b17124ce497e905526db0fb41f04e4b819a41ac1298eb902a6477c1198cfb006a108c02e83a70c764db42d183c11ec6212c39f88831fd647dc725536d9ca636cc745c44727763faa6b8c0cd08a633ec01a94171ae21a6c3528fa71b5a3a2c39f93ad0c7a39526b8d41719f6192c1db85cb006a108c9b68dad07823f84425884d0c7a15743ec806f021239543bd83951ae14db601a92dd9c562a92929d04f248f0e6c8e8c207055545461038530a13708f497e50978b3e1eea811d30304ce15d40af93c7226a014c22e9022a097077c18391d0a0474514827839b22a13d8e01a842307823b7c6a44f5388a644d40af8579260605ac00a802100a63edc133937f03aa0bd414f830d03590a961ca82a49db309ac9819175223e1a5483886c70ee9395e113826b231d38c62d485a31c61394621190031ea63ffa066c0cd1c5f0f948c64e19872a205241dcf0f107536b62d485a31c5d35ee224882e9ad3206440185a91a09088e223822294171cfc55445bb8bba437c22b9025168218d425585bb0e323e8479790aa8807100c3e2cecb0a2d186602e84e720964222111c73f0c76108c02e83a70ac6138c9359141111e0ee46a441798d8a1d82066cd690446282c066803508460e5411e81790b460f04425855d0f8a35ec969853103e218643528c072652323a30cc5a31fc2197453286190c7a1e5462d4d7b9ad205e401a84230b460f0442687d900de0424425855d27e2282c11e8223019a301465193290d4a32346d6865c9a5f1a9476841799ad2088c67d8179027a38420bccd69141608f46bd822319f603346008c9d265232249698585085a05e464d8739089634ba708cc01265232226b4c223019a00d42118d690b460f04425855d1c2204f46a74e11819a088c6b480350846168c1e0884b0aba08cc1138e111a9f168c1198c5b17ea353c6284e1182f21ce469892d318b136d61298a469a9f1a946a74dad8e7205e26bfd02320c120a658988289a9f108c39f811d1a9d05e61ca8585035610b41a993ff06e616142168cf7035615bc0bc4d7381b202d2111ca0b19f6033401a84231ae635fc2d183c1109a1f6403781091b6a0e5411e82c91b5a0d3439c831b0446316a6dac035084635fc2d183c1109a1f64037810910961574352865d0e7236b611e82c9267d35fe01a823d026a0b2499f8739072a0d3418d822318a935ee67d8be6902b162c7b14223808618f49d6859f03ae009c0d880c1044611dc9d388149ae7089c50580cd0c960e5409a82c9267e0d343958d691ae611441548fa704d21d8419286ef261135ce21185a3044e0b2409a933f0e7200d41e0884b0aba34c41198c589ad308cc67d8c549a9318ec34d865a9a8f161421685329a6318ec34c865a941733ec0668d7f072a282c7158d691a6200d421183c1109a1f64037810910962064401855d0c960edc2e584511f4e351c6828d491ae31a9432e8a8d0e721e6c3ca878315623b6456385791e2a20ac1a84d47806a108c1e0884b0aba351c352865f0cba18f439f8e109a6300d421183c1109615749f8884d0fb201bc40c88031a62341472c86a50cba1ce439f8d7d0222393c2c2842d27fe36d2698c03508460f04425855d27e221343ec806f1a6235c471a8585085a04443528dad1ca219726b4c395141638ac621803508460f044258819100634146b48d7b265211447d38e4c9ad300d472a8aa51cad282e1ca8d73046608ec32583b70b96310c70c806d006a108c1e0884b0f8a08cc11d82270d4a282c09e8123055a2a340f886191ad238446d487a12799394639c93fe9aff033467d8d7e9c5b1c043484d7f9afe00d421183951c560f044258803103238b46248d0518b538b67168035084638ac1e0884b0aba35fc72886a50cbe197431e873f08a23e9c6284e51806a108c1e0884b1032200c1ca8c431a0a3152716c035084635fc71583c1109615747168c9d27e2328a716c03508460f04425855d026a0e545528c9b0d4a197c32e863d0e7e03a40d785851c9d38ae2d485a3188535fe119823b0c960edc2e58d7300da310c70c81350d4a282a6b9c5a30476310a6a7c64f0cb534b61648d2c9a970acc15a834c9a9335fc9948e509a8f38b49948d729a67103c20484669a6335c49948e2a9a5f00d4211805d074e1a6c31d86611eda224c084884727564562696d3a5241d34ae2bc846a9a3b16a4763884b10062064682d36f248e44aa67dc3f723192d061f8909a967f204c10f4aa98d364e42552c69b26d9216e81f85368f7708f496e4531872a502a072c6ff0e021eea066d415019a2a94a0b858f0c960edc2e583a1006a108c07293290a62168c1e0884d0fb201bc08481af15524eb431e8d1c8a63192c1db85cb074200d42118c430b523b1c42687d900de)) (q (ReplayFast.packedGroup 6 0x212c401823b0b5200d42118c230366449489581c703ba0bec0fe407d806a108c07a85a30782212c426880310321f6403e8bb100de0244084810d0236045c5ec8bdb17aa2f8c5e98d051d920ca46aa40f584f600d42118bb100fa026c31e80f50b523b1c0d99125275a212c4269383038e20643ec81dd05f645e403781fd06c21c840868f5b100d03d65d7807c813702445ed407d9762033401a842300ba0e9c5eb8c211d8e212c421884d10321f640378109184618f40d9936f22f201f4040831b0f7e20bc04d80f509c204146044bb3806a108c42687d900de0424421805d074e18ec552941b08964eb461a8c2b105e1ce4216858309c214ca5d8c0cd047630845d7c09117b12dd611e931d23ba354415482f5072e2dd21a9c1091702168c129826b175e18f476893ad04421a9439c831b06a6382a5d7c26b1bbd2e1e1358b871bb12ea60758fda974b10b45d1c57d08d12e8621684690ada2e8235bd13b0d6d2e8615382ab06da05cc277832902092e1e129826b26de377a5c2c39105552e0e2298b6296ff0fdc8f64b63885a3c025afc45300ba089c11d82331aa2372c10482a7055a094c135826316c62d846ef91dd072e18ec17a8de100a205ac34d93171bba3a2c6d24b5987de49ca5abc3f714eb15c42354a65885a20461fb8ea48d6f1adc0ea471589c6500a35bc2b327ad16b6277820903a241dc0828327055915ee2b99034836f010c16487bb241e009c0db8ee90181136e245849d0b5a0c8c36741b1a41e1eec0d8859f21d643f21a9c23d072e0d4a1d0c23d054d0c5e10487ba858b08cc0668c2283df014c0f740ef819603ba066ce2f0199056e64e83e71909039609181a4819b03341db80e504d6117c7ab808b22ea41ac981815902b64b4c92f840b0d261a5488f85e90d921b2c35b86c30966413c3ba858f2822401418b831909b60b14250415b819a039472b826b01163d5c01a815b07424014104820d0e2a2bd468e8af082b70334072845f04d64c0c8ba8a651db219243ba86910e062c7483840e594ca033401a842302b6204422980e5260611b4046805302a605742bd8a750782168c6d68ba917562e148e8904e94eb21343ec806f021229d41d0858f2822416426a81ae94eb04242298bb1176637248278111073620546d1457b88a602340ae846d00a2014c9818b5717622ecc7e7904e81cb0334229881102b6192c1db825304c6099c2bd8a7516be0e842c780e51f4e14c4103829d209e1aec3658ba30b8e4ca48288b5896bf20445328ca294eb03345328035084636b41e0884b109a20643ec806f021229d41d0858f282206ac0d7815f09aa416253ace3526de39622bdc81114ca15ec53a8209200a328a38acb7f1ed115ee408815b14ca03341338a7519460e842bd871516362c64066881114ca2d7c6514a759022056c532803518b2328c1d08d1d188d20460ad8a65019a00d45c0881119f6114c236808d00a62e1c5d08207170608f453a4ba1819a2994229808d08da014c5c282aa970f0334532803502b62e0467d881108a602342368053170a0574981906b1f4e0aac10a831920b600d45c0863b08460e9c7188e871d1a0f042219418970b0e841cd8b83975a2ebc7b44b57874250442c782ab0c5a4162408c03502b62e0453280cd04a6098c1338cfb08a620447d38b830742163c072823d23ba413c6a58ba1026a4ca45ab4b83975a2ebc8a8904e902303342298035170218ec21183a71f4e310c7158ec71022210c7268b83280a39225c1d1df1d72054c6d993d31ca52e0631d85a30d323f825bfc58d01c915ee1d08209006a108c89a815f0af600540d59023021242449bf47158e2a416a5afc3a10b1a47e2408cec7102242da0adc23302b6316253ac3a10551056e5af863b046608ec11380cd006a108c129826304ce2e940ad8c371706168c34c83c11096220c53a8443253d29d62298b8116fe29d25c1c453044e2e145c38a7482b703345328ba50c7608cc11d8227006a108c02e83a723be3ae40a98d710b460f044218da91706111c98f926b1b6e056c6d84b83a66e477c2298b831abd36a670993d31b5135c699b8453044e38545c28d5fa3ba4ce25d2c395044e357ca0b4a659c5e29925cfcc5507ce313a5c4c22318a52996066845319f61dec532826b011645d4835930324be102c34986950bd21b0c3ba4b5f844e463a532c0cd08a600d42118d711b5e29945af85a30d4a0f047f0884b0c7a157432e8e4b04c6099c5c58b89209e0e5411e82c31c892d7e066845319f62ea45d58b5f08da02340298e4696bf08f40668cfb17562ea4131845304ce29d6827820725c529966b8823d0ef603346b88daf14ca4c0c229808d02ba1ddc2368053002a00d455285a30b3e1a6c67d8fb72696081c82792e71749299601a8aa50b46167c066845319f61dec21183a704ce39547a98777047a1a6c5328b5f011129963bd8fb722ee0a8478a8a6514ee1e2453a4b5f84a601740a98159010a370c34d863b173e2e945af8feb09ce4e8444e4dc3a5fa0e5482888a51b860acc15a8739069d3d4e133826308a644d40af8579002a4f1c7a98207053a4d2c8274e5584a600d455285a30b3e03342298cfb084608f475c8153266e477c8288dc30e724cdc1ca92fd26720acc15a834e9b871a6c31d8aa91eda223c42f8feb1b3204446e14daf99f6) (q (ReplayFast.packedGroup 6 0x165c2118035085e33ec55483f71a3a481c8f68ea514d22f8c08d89fb00dd29a66888d151a261d9412292d91e6629a24fdc03508461f4c42383c10b3e1f5476587cf085e091475f90530cde459439c85612682352c4fd85150252138c6814d4b88460e9c08d8d0b1a263e946884d1d87ee3416227857122c92ece09a92b089b315d426c4bb18ada4b1a5d7c4190a692e8603e86b719312dd604886328fcb15c4a0446b796ea1ada2cbc7e501222f9c3f28597012208241d045978fca2e84048859707412e863f28b7581220d525afc57d1fde47ea552c56d1f8d229609a8e188fcb1f944528135185d22963f28e19185d1f9635b87e504121eee67d87ba8fcb089c2cb92d50f7730841178c228d6f01f4319ccfb186116b619880c08b2f16e43dd44db9e9a30aa1d0cbd9045e2f6a1aac07d17d10b1622584e702a2465a132c36f0d290206132808084cf045c03741b782523f8a0dac57708d5038e38186ff0c69026e1cb82ac81330acc15b81ce810309a417a407d806a108c04c85a3078221343ec808100fa026c5c0806f0212043408d80e308a606d45d28b86836b114c11e85ef0c960edc0db820704022e946468b0b160e30541358fdb0119038e0408035084602642d183c1109a1f6404d806f021a045c084809100fa0e845e98bd509264c2204dc07d047a00d421180990b460f04425855d010208cc04d845301c606d46a78af715ea2fd4628839721ee47746a882a918a6098c0b582f4836b0d4c04d40e38136114c119807d047a00d421180990b460f0442185ef076e0e9c02e80e315ee2bd46288267036a07c41038201058a31647da8d5120990b1657a8af708460e9c02e863b27de49ac6278c5321823ae20dac23d0c960edc1d381b7241e04a401081b50b2e30347da84e518b24e8c31d8c4f21ce4fe2133caf515ee0b2411e87bb25fa45dc10080891f6a4c5c860940e81c70b240218453047a17bc3258143036e081c57b8af50926470c06080e3003e22920e8c05106da1ada04cc2670132114c040807d084600d411e835503a22c4c5888c891c22046c164806f0fa6211c1e083bf0b3e11dc97e91771faa4b7c04441d186aa01f411e82670102108c01a8209055a0b145c381d0858b026403e823d04120a9c13582ad072e099c01a85ad0f76316c1628c5886ab02641a9c4531749074603787d3108e0f042cf934d0c660742162c59f1549099e04c8453010201f4113823318aa2bdc57a820904ce0ab46a891dd04d6098c1cb82f518b2316c028816b0c761a6c98b8c53181a111c27385670eca21fa040c07d019a108c01a84db0b460f04425884d0aba20643ec808108a6308c31e823324823b449d68b8102120d4c3528739186611b4045805116e9020601a842309b6168c1e0884d0fb2212c40c855d00fa03341d38bd7058a2ecc0378c3302121144611863d1da24eb43528739186a082c615932b28320204110823d05920d5226dc07d019a108c1d38099185e08245af8c230fca033404c8317970630ba0d8c47727ed026606680990136136c0d883a10b3e0c5c04889fe970f046c08b8bfc93ff2f8c9948bd2874300d421183c1109a02443ec8be3023601ba18bc31700f906c603e8209036202441d04633867627fa1d0c42d006a108c5ed8bd3022e01bc3eb87d31106211c1e0859f07ee15f431991fb27fa46a42e9844f17da2fac5f2869b23a906c603e8209006a108c0d8806f0fa6211c84b83c0838f114434a41b180fa08240d88253074106c603e8209047a06c40e344db813601f410480cd006a108c5eb84db00de1f4c42383c10b3e2e1c3dd932a970f00d4211806f0fa6211c1e0859f0f9e213c03e8209019a0fdc31991fb0ba6113429b8c2895530fdc96444db819a308c03e820909b61f9699585ad847a0e8412981b089b70334611863d17ae01f410485ad17e2136c1d045ad885a042403e80cd006a108c0888c09047a13bc2d6859f07824eb45d98739186614d4a0084c31d49136e12980cd184601f411e81b1806a108c0d84099813230ba133c22720de01f204dc23301360b120e3caf515ee04240868117181a2fd49838d5509b616b204cc09117cd01f601a842300fa114c04c81c70b460f04425884d0fb2099c11d8b8100de043408d8aa90fc92bce31e8c589553094c135912518b1099e01a8423038e168c1e0884d0fb2026403e84531e3e01bc08d8ba5187d071e04c807d006a108ca0b81c71d8e21343ec806f021a046c763884b08a6099c3f2c08d08da014c5d28c5116162c1c60a8d6907223f6a133c5a908a6094c135912518b23144552820b18b5071e03e94170132114c0668035084601746218c370c7a071c8358c3d04ce01bc3e78ba5187e4a0c5ab8c4084cf11b4028801f08a602345788af30212043408d8c0b187e05941028ba0838f30dc31e807d006a108c129826b188e071c03787d70fa61574441884721ca11dc5bf8c490d362aa47f587390e7e31049fb8c3e838f01f41358c4704ce098c5788af30132114c084810d0236045c6058c3f17e620e47c3820b031a31043bb839118921d9434d8a9481eb0814153409980fa114c066803508462bbc5758c210b5208ec763884b109a200c40c87d900de02645c08c33170e022c0468ba5185604546048fdb07223414611409980fa01ec13d80cd184202643f2880b1d8e) (ReplayFast.packedGroup 6 0x8dc0e2532783e6107c99353398d1e3cbc7e24fcd8d523f3293cc04124f1469e31d91a6a657104433653218b124592984c07d25fb0f948f652f188a211a2973c843109e4b3a94cc04525314b8e2159228a5c311dc8ac52df808a479a938c3ef2351228e1fa88a29de70f942b084649d9f0fcc9384e858b0611aa25ac4b507b93a062298ef29b5f168c31d8421074e224442288591b5e34c270bc2391c2d399608e8ecf2005397e72f8e7d1d0a1aac7304e5f9d02397c3528e649d031aa43538e809fe748847f992d4a34b10242028a47234a0f5a96ac6990baa18ec2218686a5a74e140e952b38b463942569cad11dda2a5e5688ad295272a5c7768ad115252a5e3c2878d0efe2a5a569c79915a52b463cf878915a12a4e3c2877d15252b463ca8ad09ae300d46b8806ea5330fcc24a8fd0a52f107c9ab522987e648a2849c0591ef104ae249857d09de04ac297432389f20c8a2d6c5ad254942463a990929def3bdc09b9091067a4fb28b8c4f500d20ec494b512fa25e45c282ac01500b241541e55273825a20e2929c13f1dc1491e98881671fc648d6029936b011947d622791f4a227059c2ad474f89e213cc20c845b0ed645a4338868f0e9e444a90ec24f242b1d548b4520f9d7246642a891caa3f3109c9a051d5825a48b26aac1e90b3617a22d6c143014216b46aa51d184524f0a8e1c61121e107ee15e915303f50b0617e80ad058146ce5088a0f0f0e281255ed1b323862a1c3c68abca3871e2c3d18a98a3671e7c3ce87851515465e02182c903ad45e60498bd4a2bf114c10551519dae0ddc044513b8e460c72891c43124dd43ae21d857d21cf114c23450cd8812497a1e6c4770799425e2068ed6a12b015422c83e0a12304dc0749094a10f0ad415c8153023e03fa83bc84f0a6d18d61f88634a0df1d7c9ec46358bba18d2832c1f3264d416e09c9202a00b0ad41598245200941663bc87b4a0a319ac2e7504d825a406e17182e7056a0ae407f9123263540163aa834e9fdf09ac22f86410d253f8e27a93649fab05143af824f26393f3e05d830d01813f1e003806e8647028419193749f6f49ac3e74f8788ee4c1a7bcc5990bcd3d9608c8ce49ec7454c15e40a58956029200cd0ad003100065c093f100024dc44474f5b8b6a46ca2e8c0331875086610c92190ba2074a23ac4a308e90f1621a83af02861d7c451849b1f820f142078534873b0e743de49ff84863b6a052c0a513fd12a6208856b09523d926b8cd710fa53d5e1198c229ea70e5c3de4f1f8afe1d4c21c9321093e19b276cc4391a9d3a363a9866e9b47053486d84e71b453a2e05093749d0f2e2462d4e59911e197a6d9c03d1b65395e8668898941710945054e558e7e3522729c7f517713936121812d25b5392e2b884689c931094031901a9c8f0c1c0fb4e459f4a21bc9434e3588a63ac2718c63b08861a1c44e889f1026214c83290fc84cf00c41334e15900a197a709c53b0d093846031863f03664aca6eec52925b1372e3fe88849b9318fc90e90b69b87104420290869b6f36dc66982331c1d36de11d8db6926b24d40e0893e9b6f08c466c4db58da63c926d9c24326f536c6118912a9b5f14041de4dad913a227c4228853078200047fc4da984860a9a0b5c45d02d52c9e2cf90528d7f1afc2e64b25964e2c9417a4da5876a101c20b867325c219c26d1c7f710fa152a6b9c5a7253135c642383c294cf114c53340e582a603926b4c2450135353e3af93fe9a271a7c8ea47bb8eae4ffa30cc74d2469136e2bb92c686ab136c08d810d182905a61f684f50fca21040b490aa816b01f43dd80b500fa0d5430c932919151866452807d18050d561d08355114a01f42118035074e04f4216858525a6327c60186190a5e11dc1df8843109e48848fb8c8099ef448c0824ba1868a02fa40ac135102902d603e80b50f7727ec5f442a5809640f205ac39500da1eec113807d084600d460180b51916418423d8d131092306c3f58ecb02460a9464984e30a22145c2b08739035e2e8499f42a582ae15e40d540b59a9e01f41aa8b15162e1eec601839500da089c2118035074e04f4216858525a63de40d58cf7193e03640a4844b0c3214bc23b83bf108621243ed87eb016a02c415d8009069a020c1b9825304020a9230cc44b09de13a460d8c930c32357e31f8c569a9f01f413b8c4497430aec6b949ff890611d2103c4e928110806103820105e91eee03e8355114a27ea2cbc4931e350e862cb83a113fe38443dd89ff17420e842cb822700da30040488423074e01746448c2f085e418423d92c5108621246488ecb0892138c8af4d4b8ae24b1a689d06110923b2c3f5847b0fea02749e48149242a02c2533c57d251927fe3dd8ba1074219ec7d3841126491eee1d08be68d6f090497841eb83ce07ac17a43a18b2e1adc1d080910f762aa467d932a8f771adc2cb83a10122089c97887ba87430e8455489fe8743089c97883a084f30b7413c49fb812230c22cbc59713f6229433dc091185d165e5d089fb0b2e108c01a805d085e33ec5548d130b3e0f04421884d0fb6213c3ec806f012204245ac8c29185614dc08a8c09014209146a58c2d25060fdc7538a670cf630ca6a5c44f09ea481c080862b029236d41534d1387ee481c122905284f30b6c13c49fb93f62f9a534c2450cde1d6c84649fb9742))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c35d82e505c60b64173864b08421c5490084310b9e405c10a882915e24a142f48b010c260f9c8339439099e210c234884f08a6114456e92211631405e38a843115f236cc5ac942907ca44ec2338ebd089e0f94235842116022b8458c8add161a18ec02f8cfb0afa2bac80b8b06a8532be438a920115e216a493786cb0d76192c57c92010b9e0fdc8f6913b153e2c7434d8b188e2b2be4a14942d28560f9456b931b254e50c438a542da8562b5c5888af900fa0f941f3931b16022be4a16909504d61b02a15d42b15f11c561f2803508422bac583811b00de47b45ab87d5163a2c347658714a8731aec16c9438a4df50fc57c8b252636041a91bc57924dd475e15a82b909ea475a2b9c573246d4c6e56e809115d52c962158b24966717546e44b2587e63af2083c3f3259227fc21582e505c60b641738ea508ce34cc2358b37087e113c2b08b33020e4c6c592858b0b124a645948b3b1642051e3b28da2820f27fc2158467089e114c2358d3305c60b9c15a82b90b164a640bb8107028d50fe2c5943d87e611aaa1dc45324bd4dde17282d9042e4dda569c58b07452a6e5498ad3153550e68f6871aa86f17a4309543587ee3a9aa19c19f011150c61198af4a85f2cac1198b7aa85b41ac580542b819a2b5aa14c07d15ad509e1399302a84b1d942b38a2aa847025c57548058b4a2012a10c3ed212950760ef81faa83710c4917541795ba024c56b54158e72455aa09cb2b012e2d9a536c3a9088a29b2a07c2e505c60b64173882903e62bc2a02c42b07d65012a06c6930ee54cf696c928ca42f31845e0811d17ed47168e28e370466337a8e2c22d047233627b2c3b5082e29561d784070ce6173a391ca552485097e391825e999f077c0fe4cbf86de1dd265ac36f0f5a0e8a446d1c519863d946594823911a208c65f8cb50216331a656c45d06c532ae65e8ce5022632ca4f7c10f13dd208e6558823195932ae08c810f195515162a28237199d47168e28d8b022e37b28e2c11b023a356a70bce1718c146ce21583c6a30b06fc62150b5985602445f14e179856025c5e34ccf845a333a67bcdf1022e36325d7ce170a892b0e0a890909583107c80b4aa385e24cf21b1c05301110c7e1b1831e93fb0a244fe4a158f261e0450a4a9d880a10242ad4a5d84e242d41394a5b86da05ca50bc787142d29562058bae94871bfc38087b4940f46cc50387970efe2822503ca130f3a281a520c36d148605ba511c59f1482288a522d2171be5290e67b80fe9483182c301892c944724bc4e986071385184e8c28a5d1586288c560460d8a1a142c4ce46058c0a296c2fa8a448c0b17dc3068aa28bf718142fd85fd0c262a722fdc605148217ec52a46058be2181c3028a4284c7014c8e2408780a6098c043483581262f7a40ec4250852339218ed12d18d9097e1b0827f0436097c18e88351039502e22692e2a81300fc8ce47c383661f0c89550f3884a43caa02cea525395006324841aa7ff1cfc7ca53fd88460f029fcc45325194406409910304ae0044880472d8e5a1dc29f8c3a7083e3e9272bc0350852395c9f84ec580ce117c76253ef87ca119a21bc453086e49b29f6c3f523a710ac7524cb98ad613a425688412812474c02b8cb8819f20ac1bd817102ee3f1406781048e871b648788743116d4f9661f8c8903e631829ebc58923c14f361f6913aa793114c45953c787ea3af29e2d28310854f0e12d8ff2a73b3bbc9ce4e0998ea31cc2d28c3a8b37166c6f84dd58d921b0c27d4a59876e37542cd8e08944b1ad436185ce944717f452c4a2184b62894510867d144546168c293c314ae17cc52d53c38c1617fc55f53bb88a222ca8c2c6110bf2180c52a459b8b36375c2d38df28b37168c2d28dce83d3188c79e41b983d2166c0dc517d8aee448a867c13f22f920166d888051d5941ee21884649e87190422d907a9e531a5434781ed0bd13bb61f991c89c1b027401c81111dea47f266bc58b23c122be21888ae99a310bc9784a718922433a536c04b1c9129ae09c901091531bcc25086c91dd1222644488a8943f077414081fc870f0db40cf8176870b0d8c70642d1870e0b441c24a1d8db23d0c8784a1b87063ca4878454599ae334229fc53f14d628742a28a708a7f14fc50d853b143d14fe29e853f14d92b465498eed15a22a52848c41f23090e7e2c6839e95271d8c5494d71884635c272ac439212136962128e5480030f9c0004203875e36920f7c20303dd3f5e1fb8fd6a7570ea49f253a7883e4f229a3c41f2799477611e91dca64707b49a3525b884e4c8a83fc3a920fd40a620f9028a47308a491c513b88623a9286bc0a121ad0b0637182c086cb0d9489d51f5885a47d290ec43d243940161cb9004814b13dc0524fab889e3eaa2afc45d0abd40ce183925a9fff107c7ff487f80c640ca290c44710fd146e290851aa027018c809512d888644b2870c41921c14e96396841aa7473534928808c9fbf0fcc7ef538588a2497a9c1c58923514dfe1f380b4a6f704848ce536384524d8a807c5d309461dac81a845b201d4dd61f7846aa6e315e4891507588be022c8ba904e873f0e7c83a53658c76111c95f535787524e8a9a6c3ed234527be0a589eea6830f0443a85148edb0fc43b640f59f6a01441358d5101e945267da808b229148a62299228a21f18ec8878eaea67f) (ReplayFast.packedGroup 6 0x61481754858696105c203802b0036189430e92d31eb9520e2fc85fd125d52063088928a8ff0564635945928fb025c61a547389a2236aa2cc24917a14f3e0f285ec936b1bc40ea42498492093ca294249849226d4928c407081a3c024dad477080e006ca2c83af0b9631ac1098c9d24a226d4493525183e631224dace2b13693c8e4e089270c22270a719c407003601d419f8072936b169c71949ab882e101c12294568a770c1c7914159880e0ed41d98023081a0ec42c5846507ee51f4a398c6b190a3274a3f85e5194617544da93cf08da022489a8159192e494425989d10a7626aaa3fc40725e151cea3b947328fb2f4400d9478a8f718ec7158fe0a8f304e48ce5477875e31e2a3ad3cf18d551ce20680cd260a3282a00c45d00ce13cca0041c78c82071a924c42f249151b6217946ca8e316e45e5546f812230b2a36c58f21cd51ae02592cea3e7107c271856323e53d3e6468be31f6a3182798cf311e9e362a8cdc41f233551a69048f110d1d519e20f91891ffd2926531853b14911ec63d89016a8cb13cc2d84d459cc6226c6a244d78dfe135aa31d14d2112304a9e7c09317d92afe0498c5c94af0ba42f48f2e8c0b181454f8a570c022afa92cc42523b6228423b859f279e145a7fbc4431fed20ee056925683030afc0c0883aa2a7256c3ca89589e473c8c0ff511389ea1174889488986d60a841d1427d8dbe06f415e915304f9036e17e80a90dbe036a1c1c799052e0e0a357d07d0a950d761ae83828b2319fc2c888890d5d09f613e9258a8c313a42995449a1560f8a859d0b3011d495e17e925691a702bc05588d29e8f3d1c7f88cc3021632f29e0c0a924ad482634781ed0d29170e21a85c30ce135566aa85e9076a00b28f2c6410d1d44ae1f9842b2331165e21685969c8700ec8954cdd812a387a5d7c03b2891226e12a82591c8515162a28baf19ba226c66a5179807247322a2cbaf0a89386620791e496bf162c9fc4ae59fe204245f78ae51c32303c8bc8c1b02122b945af8c11006a162c9e0846aa2f310bc6078ae50b16439c8bc50a58eaa0b24125920896bf3fc494c8bee95cb3fc4084835517de4a646088c0915ca124c1f28b5e95cb2b94573c097181d2b965738ae500fa306c1229325214a1c8a7e0cfc109161712a2fc4ed0e4e14d2926cab5156e1e5454245878b0e49327f8c111023a3fc460a5351913a3faa7f8c11702223024018810926a23fc42168585278246648bc53c195ce2b9411c83e507ee0fcc60c8c11170245e460e845322ea022c85e4ff1a6a2045c0888c090212303c0668ff118214d4608b8111181216140848c1b0ebe351c207928c9ae707cc6b94ff19fe2103c97150bda09e45149e04da79b4e42f42418618891312247ec9350a8bb1c1438183dc9e870e643aa905c8cd310bc338466785be0b6c0bb42bf815e0afa0ccc6670cd2106a07ec2db05be066407e81728e471d7c3914ba1974202ea2d6c0450866126c2d645af8b5e3d0aa2dc13f24595166121807484930924a295457a89619caa2ac63d0462197aa29c407003601d2a28c24b232d513e1f391cc943b0bfc50e544d899e25eaa25c74b0eb63e6284ec4e30e7e42729a0c41f0ce619c439c859f268151262d3912aa39b18f41168f6a8dab1b548e6544786da05da86ec4e3088e450265cc56b19723dbc86e504988f60e9c288886f10e620bc423863920923ffa8aec87110b2457428a452789c6149aa22c42126b9510e212873f279e4ffa9e3c42b278d49ee23b927aa8831c8418f54398622078c107448b8146010c0a182c909160302a18c44f09e2106a6bdc42f0b6a35ec339542d8456308a861d15104e5030e1f980c2a14b106485290c2a35345440b9513f885e3afa7d7c2551f21178e02c85e307c137262ea82571b9138c62ea82571c61146e22f851a902310c4408452ba352177425a451f89c61094815873f0ac644fc44a451b8a4a147c2958fae81eb117c07a44998932146aa15c3e700f950a61f99206a6e7108c81e531b806a045427291809af71d2c36741d184d607bc22f82091f6a02341558015004207423d3ced700a20a9c6a882008a4f017c6bd451d8a4e14721b9c7a722cd06761b980cb0aa6067482b808b02ed405e18a871a8fdb0ddc9b944818dbe0af2187c46f015a120206ac6eb061e0b3a068c0d501a10376063846f015a129c3f680dc9b87370c10550058e5a3ccc3394fef828a480a760c01702012b861f28ea4944349bc38ac05b15f9104e031863f0886218a15bc24720a507261f283a080b71c5417182e7162a10bc02d83f71a3a3af45868add19f62bac0bb814f1e022bd436586c705ca0b8c22684511d8217b458c87791441016e57c8715162a49bc36586bb05ca0b8c17382b9056e17341208ae1081a104c229844d1d82016c0e482a695c31c5458a842f250a1c5457c86cb0d7649bc15b85cd24022b5c21180350b3e0b6417282e705c620a458a8af5074e17a458083e7202e0f042c585710afa210c98d8b0d160e3fbc7d28b18856f0b6417282e705c620a438a8b15085e2be415b82b3200a0854900824122ee3a8c0eb8ad70cde414c360804308461ce4570936d16020f9c80b85610b1615f4575919b160d405e38a928d1629401638a8b1515f20b6417282e705c620a421786cb0d764a142f48613200a1c6a38ad26f15f2)) (q (ReplayFast.packedGroup 6 0x26144c0867d097639cc1e9897e971f0a1c047909706f234748b342878132425c0ac8287172651f25bdc9df0f062772143c09902b22dec490408f813205640478921050e2dee498879912590a1e0ac94990132023c4908b7b0dfe246c1d786e5125a1e341438933171a52d25bdc921125e1e7c4964793a8fe261a315c78913b5023e04c909702b2023c4a5862b1726454a315c1590c5625743808417081a512c1718ef912ae1a4c3cf862312b118ae3c68956811f026484b949902b2105c1d7840d0f26023ca4d86ff28961a545c68b7b04ae2e6a047d499075e008c20687010c56512c0478b8d16f609545a1462b882e10343808b8f28961a4c172862a971f0dec77c47938132425ca4c8159075e008c2068b8f1726226c047879319b227743d08789137635344f14cd982b24e9c3ca87831a9a277a3c9c159131626243be8793131a35344c04b93882e101c314866c913735145c9889b04b638da5c9cd2904ae34d25a2c94b0536255a4a4c9430f3e2502315c3b5081a0ec42f6862522423a548b24099a12e026431594af293205641d7824b1292386c7079439171e389c351825712ad25260149097013218aca578329082a0cfc082824b044e52641d783b1168a396c71b8db9036650e45c78e6312922e4c69a4949888618fc025825b1d3a252407988e8968b026431594af049e092ca4c83af168a3364a1c83af1726024c6944b8f882e101c20686930c3e19b25a2cb45212e026431594af06520c44a4c8159082e105420383b3171e0e8c171836f0e6e3d143364b8f882e101c011840d07162e3c33686290c3e1e74349819f03c629725c7c38b082e101c1d7909f172652c4336862929492d1631594af049e52641d7840d0e060bb41788701171e47941398b2d1726024c5a254af882e101c339462b8132425c1a08417080e1034338862b08cd520e20b84070c5219c204cc099126652bc84b9499075e008c206892d29060dac1b691211236023c3408d44a907526467d83a28133520ca4c83af00361c04a258341171a2dec04c8b770452245aa57d48305c20b64a2554a18aea459aa41d49902b224c449687910efe1e5c4978933124a0c542c58cb4850352041408930a90324b41888986a8af1e4c4c053a78f2a1e6c4dc509783da0ebc6394b938046425a388c379213d0a063c8892e84070ed41d889851e7a24820f6c2030bde52640ac8417076a0ebc20683b10c0207b4355869f171a398c14094a105ba0c5438885e91f321a3c4c287250f32273a140c3af293205640f686ab171a17bc3008281289651f252bc9cd0c0626fa140c5ef29320ebc0ac81ed0d561a7c73185f70c02080c1da83b105020b7418885e9290227322fbc417076a10341d88a5685030ebca4c8b8d02b2105400d8029074651e4a2593a719be1e7419c8329067e09240d18585020a02e479841ed8bde080ca4c83b5075e0ec44e58f3d0bd224b40f6895705023172101c2030bee515c0ac85ef0c02080c2fb85ff0ba6526420b83af081a2e4c35585f9171a52bc4c489c30d260c440f193a70423072c1084b9382b217bc30082030bee17fc2e994991382274c4c383111726512c17282169727056420b8407075e103433989d503961df497d821113b60ba40f1940c8c03105c206911f172517fea4185ff13a517de2f794a129720c544c385fd1241080e2f7815904061bfc78a949d294252e4388908d0bee18042fe8799124e19ac49846018bee2704496866b0c0227544c9879b099e26da2fbc5f10bee24b2101c20328af17cc2f889d284070df4a4c81590406515aa5cc3192941515e2f783af0766274ca3e89c30d5651fc3358b8d171e515a101c37d0bde05641d987070f3e1e843c4947d138226dc4ed866b0e021c9410185b105c615c43ba54b78e0252d63928f9889030be424054b3815a35b2a58c2571a89454e8a9894aa95f0ebc1d88e630baa396aa4fc6e70b992e4e1d883b50bca0ebc5c98b97293e2e72a56c02b00363c54a55cf17039d52a64e6878513a1529e4e989cb0bff17fc4964d419cfe38fc12d8d40a94b255c4ac879112b5528e20b84070ce60a7ca3e508d880e0ed41d783b325fe173484654a1882e101c79d871b0dce19b2a4ec2d90d761c6aa4cd49902b2105c1d7840d293a2e5ca50911f173952861d783b117261c0ca4fc5d50d3e272a738c3d31ce1527613d949ca93309ec0ac8417080e40eca4c949d944226aaa4cc417080e091433983af0dfe1c045bc948b2932526ea3f89db13a61e244c35499848a101c1d7801b068601e45be822f1659525e392947ea92b105420384cd09a614b2a3ed47d13aa274c3ca8986a927008c206829f1dad1e763ce89b913761e444db549191fe23ec3c888fc8f3b52444ea879d13b952463cb879313a5523e392948da8fe276c3c489d2a917251c4a08785128551fea3f878d0f3e277aa44c78512b9521ea43878d0f32278aa43c9db0f062752a3fc98d0f0a2622a3ed47d13161e444c4547d8f3e1e644ee54778f3e26e2a2ccd4d0111092612487910f3223f40d08988849323fc4ee81a10f3e262a0acc3af18f209240ac8bd0a8af080c39285b082b30564a2b947d18d5515e13d805b28ae2c7c4d58ca0a8af0ec4a3f945924a251dc0adc15b00f94e9e20b840728ad22261888888a54b101c1da83b30c324a92854d3a72152) (q (ReplayFast.packedGroup 6 0x225c25b86e9094226c405380c70ced225e46f83af003600a44d28ba129650c3e1da83af112d0a461d782911e2e24c44ea8297047a3172148c1bb138a0d144b686e1052226ec26289a509a6237c160882710ca12ec18789b085230a440ac451593760a463d189d485170d9404783af0056006c4a28515051627140eb81d31e2a08244ea82910caa3982145c1bb128a05641da83b3076252b478b861b0dce17bc49889cf290e2754180828b03be1bec77f87a303ee25dc4dd880705620d6c26984bb0f9a237c06389b0912f1b9c2e7451586ca2514047878286cb0d34047815906ca1e341a4834b0056006c372851503ae25043c1c407075e006c03a8b7886cb0d340478349069600ac00d86e50a2a075c3b08725075e251c4b78365139219545bb4515876a0ebc2e385cf0c524bfa1b2c6e5011e1d8439289da869b0314047815911de32f466c88fd069a1e6c3c788ff12021b943928760869b03144778159069a23fc3cc88fa869b0d344758cd911fa23d43758cbd018a23bc04781590f5224043c688fa869b23d466c88fd197a0314477808f02b2105c20383af00360ecc206802905760be467b88cf01721e0c47f86e509421d843d488f11f3a1cac48086e3015a3d441a688ed0f1a363c6c58d531042089c21284e5106614541b288770c7a225a3c1c2bb19b223f465e80c511de023c0ac83b5075e0ecc39c878312020d4463a8eff0e7e1ba46c580ad11e133de66c84d311f9336606288ef19b20562672c1871e4d33663cf88fa997b031447781590afa23d43d188fa9957274c4ed877d13a92e765a98618972f131405d49b58056006c37689b4818b49440624265882e10341b58264972b0fdc8e44b7783863892522c653127d266e203801b00e518064a282cb92861e444a0417d81e605f460440db812e309a062ce33011e056420a83b5075e0ecc0148601172e03141968343020a036c4a088fb00da2cac6748cbd0c3247146728395021e330a06dc0c506862e5c719808f02b20ebc0118e5f072a2e541d78e7d19ce38fc06d823311cd03164cd8e3302b20ebc3ce8a45034203145ce8c72818b105c5cb8a450676266c719808f02b20ed41d78023081a0ec44ea89d316ee03143be85c7059602244ed86b51e7a3cfc1b7940c973b023c0ac83af0046397c5cac6a50d3e33a46f98e8301223ed46a140c5948a0cec0ac899b0f3a2e5c719808f076a0ebc4ea89d316ee1df42e389db0d6a0312522c15913361e745cb86011c661054014931d29222e540828101033e036c52289d513a61df44ed8b9b8aa620aa522ce33011e05641d78023081a397c1c893170d4a291467440db875e036a5cac159133652445cd8b9496ef2ddc4a04b9b82b2266c3ce84070036103401484671736134405d4b9b881a101c2618466972f266c719808f02b210541da83af003600a419c833f06520d04082879d29222e5405380b901820c4c0d18ee9172e397c15182f101b7036c6734b9782b21e744b489d513a625cc4e0877d05fe49944ed882106de20cc1d1944129263cb44874b959c6610541d781ed1a8e3d1a5c9c1ed0b023d1a263c01b005202e426380c093370c5479d899b067e0ebc80b86e9080e105429a8e3300520ca4082801b1e2a03040f688ff16fb023c0ac8c750e7e31ba4cdd0170dce3c54719808f075e00ac00d81d713362de66db8c7496ef27545bb89c09447101c2068a2296ef00ac00d81d7075e19646748e411c49266e78a90170dce00ac00d81d7133624fa511d407099e119a4cdc08f075e38222dac407270912764e0865913a90bc65118f2285970ed41d7802b0036172c2e382cb039d07fe1da83b105ba0c442f494a683db3cc465540db875e37c45ca8b9719ee043408d8dc11cea0c8c952849d1f3103162a98cbe811f07b41d7808f18e50266011840d2865023e04c9499082e101c20681ff0cda023c18a8627018a0b8c93b83a2818b105c20381ff0cda16d40478099062a189c37f8673293210542068f9906521cdc93b8cb4811f105c20381ff0cda16d404c899b011e52640ac83b316ee0bc406280db1e890bc61d78afc81b7105c1d7840d05da0bc45be911f173a09cc12b94a4818b105c203867306520cfc19c81590f3a105439b836f074605ec0d1819f053227544b488db11f6243c06280da96ef105c2038673013205641d7801b081a00a417082d906260c247cc833f049e0e4c7ce80b91e8e52420ffc08f03e22e4c0ff8099067a266c04783af053225044b481bd16ee2de4a254b93868202625c8c7851385259e37784a085a725a44b5878512dd07fe015801b253502664cd80992716023a0fcc1ff05a607e249ac935037a06fc4b3499f931605641d8947d130e186c3cb898513020f4c25d897e933752641d78c5c931f51f43138992813352641d7809918b924961ba8f2a850f4e9c4ee87a11375026614a808fa93205642069097011e0a1c5c98099124a13142649164924b2e6c37f8b91124a248c31686231342263c4cf87a307a6267425d899a97371bfc159944a924b1c64492948303c6092c1074b91875e0ec45c8944a924b1bfc00d8029123a336449284d311a202fc0568b9a99b31e8c4964b9b875e2d4ca254b8f8986268204ccb93013205645c7948c97270264490909702b20ebc20683b1130e2e3ca3f898d0c5a188c3c5897b23ca) (ReplayFast.packedGroup 6 0x10540828159075e11f474a891101e62d6ca5b80ab0de20d3215fc203022212dc240830d05661bc4a5b4203818a0564a3e80c513120444167808f02b21494a5b86ed0de2260c15f860b0be6080a240c1950212006c01486230aad04460148195021210541438105018a05641d7862b131226343be898b0e561e8c088848103d90446062862b0f46257c4c48159131a1df44c58867032a042400d80290a46030408847a382b20314315872b131226343be898b0c461e8a395c7cb032918ae0ac80c528fe18ac39547939f6a05c2395c159018a51fc4e9434d82120ebc1d9834d0dde131c25040ab832a04241da83af00360ecc01480ab0a4618644b580c1134602bc5aa4287832a0424062808f02b2006c014828728fe219c3c987a90e560cc48e080c1061a274a3c9c159018a0a1c3c9486790ce3f22143c0c502b20ed41d98eff105623bc49282871312515c4c54925832a042420a8407075e006c01483310dde0304297833500f207b4951888c91df0654084889712490b3e0ac82cf018a51f244bc415005204145cd81008f532dec3ca878913c50b3e2f781950212056420a83af00520b3c15f82b30de20cc408294b70c461ea44338b930f9704244cd47a9832a0424203801b0f460d1c03c47a3818a056415986f1296e26343c3898100520654084841506620414370c3af1725188e0478195021203140ac8407075e006c1a382c90bea01e45bc8789126d17d615986f1296e101c1d7801b068e0b2403c8b79128d0afe0ca8109003600a415f85578182124c240c1950212006c01480c10dde031404781590ec2131c39288670aae260215fc195018a0ebc1d9830d12be0bfc36c811122da22dc78782bf12ce25f2088c159011e03140ca8525090226343c389810a4625f405781108a4b0ebc5cc89870d522882240c7010c450c360ac83af07661e843c4879f061a1bbc2508523136d0c360ca8109080e0ebc00d84810a4a0c342948073111914a60ca8109082a00a42608105254620aa292c1950212101c1d7801b0606023c1d78d8f032a042420a8407003600a40828321066a35dc03c888d19664a8c1199167128d13061d78109080e006c1814481832a105420381090a5e0ed41d783b300521d74088830d0e023a5477f861902022d6c48780f312e50c364d380af12dd04461da83af07660442167c195021203140ac83b5075e006c1d98029131211f42408523134602ac4b580c1015e04465aa8b9c815705640ca80c5131211f429189a30212023c20a83b5075e0ecc01482b306620414260811111ba02ac5aa861882231bc41598109080e0ed41d783b3061a0b3c30c922d16ba2d540888b2c8983042420383af00361302240c159032a03144c4847d0212023c20383af00360ecc24086ef0942131c260c347059201e444b4481811e05640ca80c5131211f40848415080e0ebc00d802913a651fc3d48e950de20404060834d03da0cd403c434d8212006c01480c1075e042420a8407003600a4082830380e607b2148c0af1b15065614884c1032a0d340628159060651f43cf87a10a5226da181c291098206541a68159060614a423ec7a313710c0e25b829188fa13040ac834d0f9617d4477894905221e640dd8195011e0ed41d7802b00360ec496986e70c36171ca4a85ef11b625a449689cb06061b7ca0e447d9e2e13040ac834d0f9617d4477894905221e6c3cc81bb032a13f44b489b713821b8424085250976209c4d089ad10ca11bc23e49498056006ca5581d691df06542068b631e2917d60ca834d0bea23bc0a180d491df17d41a680c502b20d24a3e489796f2250a2fac0c502b217d4a3e85f5098206541a681590a521e8ca3b89b68f471e8c3d089d290cf219c4de87891371219e3d0878f13bd17d62fa87cb8dfe06543c1c3b50766103430c8b6329391b6e37f8623876a0ecc30c45f58bea188c4b686e109820be40ca84fd069a1b6c29289a5097626c4237847d10ce1f2ca4a8f5111bd1b6e28a81588c4717d436d84c102b21e6c3cc819509fa0d344b489b7097614944d689a108de11f443387cb22d6134c46d45f5898206541a680c5011e05642fa947d061e27143cc89c08beb0ed41d785290bea4f744d987a1138517d618789b30f4627022abc787131913060ca834d018a023c0ac89870982262ca3e80c502b2261c3cb8981081a133c8fd44c1876a0ebc1d9852913021e2c4c687010c3205141a58b99285e24da0cac34d018a023c0ac802b00360654260898b06920d2c2ab81cf03ae1bb478b8761292e261a2abc0c50982262c047834b0f0624da0cac19509830ebc5be4195869a031404781590056006c0ca84c106920d2c2ab81d70dda523c3b04557811e0d2c0ac83af0aae2de44a445578696514a260c195096f03141b2d47d02b106fe1da83af037a06fc4b689c50dea173a145c0cb0aa605da0cac34d06ca0a2c1a2829102b20ebc00d8029076225b40ca84b71eb2188c31689d5139e265c3d189bb09a6131425d88df174226944d880ad07a6362225bc08f061e27141d7801b00521ba44d284b711be225c5d080ad1b1e16943878d8c896f0ed41d783b10e1e13542608f3d132e26c44e785f51ce106564b6808f061e271437083af1262070471084b702b210541d7840d09a626ec26085630ad2388c6e781950aad12de1d783b311be)))) (q (q (ReplayFast.packedGroup 6 0x1c0403c827b00b603744d586d30dee0ed41d780c703fe20844138f0f1df6219445b916d0bde130c4d0846f015a129423f85390e7632fc14b86b50b8e27020ffc83b171d07ee0ac879101ba080c05d830f06de0d1c0ca83a305ee0c4c184948111b625a40fd8f2122da180445b833f1e1e4f04a4841fb8bde07fa054c0dd02b2080c05d830f06de0d1c05494a503f60e8c16e831104fa0ed41d885ef0bfe17a44e641fb80f209ec02d81590176080c18787011356037471980d507ca01e401180a9081a3b5c05a80bb02b252944e98203061e037420b83b5076207ec2f786a50d3e32a4677807f0d2624442f4855305de0e1a0fdc0d507ca01e401180a9081a3b5c05a80bb13a60564101830f01ba105c1d781fb0e7e1a6c32986571386180414086930c3a08f42e54281a73e15b467540a98176274c0ac8203061e03541f280dd00f2101c1da801b004610341d8868d139a02a4150829f294617fc16580750cae07ec7da945883f70e845e640a9817603740ac8203061e0dbc1a383a3061225ac36f83b1076a1a344e6819506220a040ef831311ba17fc17b89d303f606f4300833f11fa02a492b8825101a0a640fe427d817603740ac8203061e0dbc1a383a3061225ac18988dd032a0c4414082f713a60a0c0ee827d03fa1804404833f1e1e23f40549256861f277c3c889da8523133c14840bb8176133c06a430d926a249c48e81c3122d0aee80b86b50ae23b9a06ac407081a119a05dc407081a118c26a80dd09920564015801b00520aec1868f1506760ce431686270176074c06a430d92ca1e5c4b442bb85760d1c06e831502b2080c1868cb50dfe01e413d805b13561054203801b005214b405f834d133a23644db80ad06a2183439f88f5067e0cc44a4830f1ade070c4d943519b2e194c35289b30c4e36521a6c6df0f2e268446d8505107602b44138865097e473c4d6430583ba077c4a940dd832a05641a68365032a0c144af944d032a12ec4bf84c512fa01e41dc89831e2e267c49084d305f6037446a430586ca065403c815907623c542f789870f2e260426284bb09a6133c4be897f11aa25ec1dc846f018e260c78b861b133e24844c284a7060a077c435888b101a176435181fc868f162ca034331927a1e5c4a0430d93b61e5c4de4303821200a420a810106d2101c00d807306520c943988947122a257403f806d04fe329a15fc0f300fe32947f88cf0840705643b18203057e32aa16bc55102e50b3e4068a1e857f1e143bf89dc84071d8c0ac820305ae131418182bf061a25b403c83b10976133c26989b1132e237c1dc82fd138a186c16789ce857f0acc15f430d82b21dfc16b84c5060601e41d889690976133c26989ad1326236c06282fd0c360b3c4e54303934a1dfc4d042d785ae1dfc3c089b685af27543c589ba859f0f4c06e42bf8dfe105c20a86eb1f320c9c39b4297855e169c2d086b10581080e0ca815913161dfc4c3419582b206543b19486832b0df40ac947d032a278c0ac83b507660ec415f8f170dce186c4988eff139e080c4ea8301052e077c4bb86fb0bfa12ec26982b106b626c446f80c7215d0afe0ca807902b2271410184cf132e0ee426289a4832b05641018195098a0afc0ac879900f20a1e0628286857f05643cc837d076a0ecc1d88f170dce186c2699487134224b446d89cb09763bfc36e83010df6077c4d6897308de031c158835b0f9a0b5c410886d1ea2129c4b483d3131e3c52148c99913920ee44d34287899e264a0cac15906fa51f2088c0791e2e03164e083b9134102ae46989610152235a047c9a1015e25a203cc159050e0a44a438195021202ac1488111061a01e4062808f02b20ebc4c5895f18ea1cfc6c580a9015e2354266897c85230a4405586ff0f050a4605586e502220654084808f082e101c1d7801b081a1d847ce8302822301e405581950212006c01482ce80f302ac0ca8109018a023c0ac8415080e0ebc00d802902220cc40828291068e01e40f685f505922de415f89370f1e24f215fc01b0052134c5cb4291822202ac15986da82230564143948701561bfc15986eb1f320a1c0ca8109018a056420b8407081a26344c5878113023e7408842878156065408480c502b210541da83b300520afc143898b05221bac77f810502220d364c08797130d0a4605581950212006c0148291059f49740604291818a0afc143895f131602ac0ca8109076a0ebc1d9830d06a23bfc374897d0a1a0a4215fc0ab032a04240478159082a101c1d7801b0dca1c94a5b876105660b8c5cc837302ea15ac5108b530a5e1aa4266834c850f02ac0ca8109011e105420383af003600a414382bf099a14d406082cf032a042400d8287005202ac15f84cd0182101c20a8535075e25b44d280af1b16141c4dd889709810afe15f8195021202ac143801b005202e4186808f075e0b3e1678c74869b25a405488da861b10542038533098a14d2167c1590e7e06541438109018a023c1d7852906ae22346f6824306fe38ea15fc19502120a1c00d80290172031420383af11be25b40c580a91ab60d4441592a30ade1302143c0ab032a04240ac8415076a0ecc01486eb1dfe041408882038a2a1e643cd89b6822302ac0ca8109080e006c01484d3098a02ec06a922d0dc102ae062815928fa080c0ca8287057e25d408880290212) (ReplayFast.packedGroup 6 0x1842ab8e5d1cce36147358e391a6e00ec763809d0366012c3e34557875e0ec42ab8d811b06361c6ac8d7519f21084763863d088a052c7fd88428aaf0ebc1d893471cc238dc72d8a6d1a69154670d8dab1c3a4d1c6b54361813602ec24e8407003601cc1b0449d8056006c0ea8417080e19b424e43618056006c0ea8417080e3d7214fc361053e153e05d893105322752286c8e3053223ea1b0c09b18ca0d842a78a230a19153e05d8611053e24c229ac5ff1252272c30889cc893b12741868e1e8a5f105c00d80250046103401483b12412355434745298a5224b414a89868a530a6414d892084933cf412441bf804610340df45258dfe1c043db40bb853e02ea06ac0d513a6092606a89cb0be6270206bc3b50056006c1d981d72696481206aca570be217e44e140bb8176105c203840d13aa149488f85290536262c1b5824901aa501c25c87af01ae222436392371dcd092605d840d082e14940f184070d1e0924233452981360ebc1a6840d082e149488f80bb03c6101ca03846704923cbc25c81d301ad09261da83b10491035e0f180230052065444483110346067c06b4525813602ec1da83b11592273c4ea85250cfa1c444f1452593aa02ec0f1809b0a4a0a6c9d7898a8a4b026c63440bb817603760e980dc8a2b34ec6f484cd8122338a05dc0bb06de0c0e0e9819485170ed41d893ce81770a7c05d428983ca092631285e884072d141428289130d02ee20680231dae256c05d8195099a262c4ea8289013633944898c25031e064c46f828b137502ee05d81a18f5e501a05dc311081a008c76b809b082e101c1d181a113ba02ec34992370eed06860ac895b13aa0a243b187070f3a06840cf8249112e244c181807f12ee03cc68041c98dbe1b4c4b541bfa18609d20cac1950152262a06ec0a90406278a04dc09b076a0ec40e485ef1e7a0d8406e81bf0bf2143614f89dc8a0f101c20693ee81bb0d841d883b5013607242f78f3d01ba06fc2f8829f138906fe14f89ce81bb105c20383b5075e06fc37381cb01b90d8614f89d4839349440e4435b8c4a119a0e4c417080e0d6c3368c990136141c1ad81c913820a744ab83b1076a3cf420684170d26008c76b83af1a8208f471541c9881a105c1d883b501363cf4283829d0d26008c76b835b06c21dec20383af0a1a26fc4a8867f1cfe090c67681c908cd14361d883b501363cf413d8653139e16444ad450786b6105c203866d1932127624e8945148a250224ec49d0cae19544e244cd8b1e501a1b0c3b1076a3cf420b84070cda10340ca80a913aa262c4e289cf05460a844a2895b0d26195433f8e9086b7026c20b8407076a0ebc20683b106b61dec0ca80a90406262c4f182a305420dbc33983611e7a171c34986b50ee50d8620b83af081a082430f8a2528190d6e0e98158867719e437c431f8196511a180c67f13a1026e14f809a818f063c06387f285630c04167883d05620b541ad8db512e90b3e45c880b206607f40ef89cc85630c041c1429f8152074e2c49406837f0ed41d7949e8137026c51189dc81bb19cc2e3409b81ba026c1cb82aa8137037449883070e0e09ec1da83b113aa184404d829f0f6e1a344e781df115a24c44ea86110ef60c1c386409b813603760e98931060e1c1c13d83b50766008c1d8815900f20654101805b1316278c38080dd053e1a343ce89d5294625144e7861103be06fc7238807101e20cc45f82b125fe1bd419d86cf1dfe23fc44b871d12ee0c7c489819f0aa61e4c6a642b1882e0ed452a86d10e1506fe0dd81be81bb256c10189e301ba43644bb8361056206544c5836f0eee24c40ee8159060e1bdc383879d13aa35342a78611122626c406482cf1059074e498827b138a074c4ad81dd0da9074e49889c50c161c1c13d83b50762074c3bd9263117a22ac26681db03be273c2f6868d0cf227543db86ad053e19544a244cd938a24c4383860b03a61dec93188bd101a0c1c13d81fc83a7271449883b50056006c1d881950406262c4f1829f0d1a18c44a281d323090bde27582f6898304f42c344b7884a4272254c3b32861129e122924488270ea420944a5884a4ffa240c78d152d11fe01a93fc88fb11349b6446f88422072103c56b040d0e1e228916486fb10b45524373886a44da136c42b1dd907be13681ee86cb1b943d8435788ae178a1a8c36f0f550d3602d8b8c81531ce40544347884a506219cc23110fd0cc620790cc864f107c6bf40e381c616ea073c0e727950c560189182862710243a7430f80c6474217bc6c509510b2e20f9180857700c49f542a78842445a14bc40b21c10a060718fd284fb109c73241ff884a500a0fdc4251f7507a6210935282ff10842ef417d87524e8206ec0a904f6103420384671262105c4ad869303ba0374310861d13ba1b544e240dd815206544c5820313c601e41538417081a1a4c203846707ca008c7da80dd016a24c4a0389d5076a00a41d882bb0bd216d44ee82ef0c220cfc1948e33199223fc520817f12250376054820313c601e413d805b0e0226aa05dc3b5076207a2054c159017602a43ce40cf83822722054c0d5017603741a3820302b2008c18780a90f2207ec0ff8969064e0cec4b99491112e134446d817d121e35342a98fb5019d07fe05480d502b21e44a3980a901aa056410180bb061e12e43c889ad03f6)) (q (ReplayFast.packedGroup 6 0x35c039808f01360ed41d98029017602644d388f10e02225c19e80c1072a063a04cc0d701360ebc1d98098817709ec03c805b02b2101c00d80d700e6023c04d8415076a0ecc01480bb0f0a0cf41968341072a041407e8619031a131426988f1017e208a0c6c8fd098e208a07ec7850ec6101c00d8073082e103438186ff223e52a447e948b0cfa01b459c40bb81ae023c04d83af0766268404cc5230dde128419e84c6811f501c04d834301360cf400d8477005203042038073013602ec04c81f1082a00ac1968341020a073c06e80fd03460634411808f076a0ecc5a78b510c31063605d88fa81fb07c4015801b039e11dc01480c101fa23ac78688ce81fb07c4015801b039e02ac5f940dd92d206f44a040bb944602ea06bc3430135033e0c682c08177026404d94070f6602ec2f7829900f2016c06780d701ba03f44b5418f8c32208a07ec2fb053203f40c6c825101a07e207ec6e30579037619e809a81af026c04c94070f6602ec2f78159060e1e1406b833d0f6625bc1b791671d2a1ca429c80dc81af026ca038099053202ec2f787b300f2016c46280cf8f6605641da83af03760cf406b80cf0dda173ca5b866b05a606f4a4540d783760ed41d7896b038206f44e189430dda414205dc0990532026ca0387b300f2016c0ac81f106ca02bc05d833d01ae1bb4067896b0382270a067c33d0f6605641838785019e0dbc8b38e950e5214e406e81c1121a46ec4d440dd920a46ec4b140cf819e0b4a06bc1bb076a0ebca5b85cd05a607045c889c88177026c04c81f10532501c3d9807900b60d9405781590176035a057c3b5076614d41788703015e1bb478440d781361ecc03c850706ca016c0ac8407188626d4a5b89df0a5e02bca54867d1cde08fc676809b296e14bc5d587b300f201f41d08e9129260cf484640bb853207c430886d7188626d4a5b80af209652a2057c3b5076214bc2f24099882e101c1da840d076202bc3bd80bb01ba0264150869306b63cf204cc2650622101c1d180d71e7e026487340d781360c441a0840d082e447c1da83b10d2a1a4c39281e51e7a187c06b820e81bb1dec04d8351051603740c6818f01fa06543bd80dd031a38cc206802304a63b5c383809b06a2065c1a0948a832f09fc69d8ce30a2a38f4196807f00da086c483819711d90636383828b01360d4415182a129160cb407e819518b2086c4b9878512f103f6a44895681bb0a2c04d835108ee101c00d818d05460a8403a80dd065a03f437f89cd13be25644ba868304362e2a07ec2a3054201e413d805b05160d4407e4195832a0c044ed41958d021a0c4e540dd80f2250c785862d0c52037207ec415076a006c1d98029067a0e541a186190182041441188e911f623b447b890101fa239a0c6c18d031f0dac84f418d81360d04196828b06a2288c4e989cd13be25644ba894301fb19f40f0825e81bb24fc1dc89388177501c04d80bb12660dbc057877b0ae2459a05dc0af125a1e14511892e815f0564054c09b0f66501a04dc3030152026c184940701ba0dbc3d78ad2815302ec07e854f053e17bc511818f039214a404d8e330152247414c8968815302a43bd8a1d1e3a06ec0c6832906560c347b2850d0de602bc047829312750636054877b1e3a06ec1cc8417080e063419f86730a8a245c14c8940831b0634286418f925e0a644e9418d8052105408280a90ef6101c8788a1d116e029c430882309fa14cc3a292670f5e1c7c4bc40fd832a0a7c51180bb034224c448e892f039203f405d8931015224b42cf809b075e0d342f783b31c660e640c68de316ca33040c7871d0e423d1448f8de70652195c48b418f8f22287417f8709116e21843a287430cae39420c6c0bb125a24c43c885ef143a02a417f8709116e2184a0387af12661c7c3a287430232195c471833f122d03f614f85ef0176288c0d0892f125a24c43c8891d05fe072438488bf107e02a404d83af069a14943db87bd1242286c168835d0bae0d7c0c6818f1236247c48188e311a206742a980fd0fd906860fb8195053e17bc5118507037e274c4ee896b132a06f417d861d128606844c480a90ef60b3c158883d06660b440c688fc8343288c0df829f032a141c4ca861d139a274c04d8417081a06844ef868f0cfa31a20d0ca23037e27740d080a8837f141c0ca829f0bde288c183849d02b214ec0e49261116a22f445f88c9101a20fc0fe82d503ba077c1c181a103b6065414f8a230176026c20b840d0676187434781bf06090e0e1da83b10f6e0e0c30e868d12990e0e4c2838313950cee16a81db0762266419d82808a770a7c0ca8507093a0c1c2f789d512da265c8e1861d117a273c4068cce893b17bc3bd80a912da265c36c861d139e077c79243a583463aca0fbc195053e17bc51180bb03ee24c44b689dd0a0e265c30e89cf03be391c4048f0f24a907de14f85ef144602ec05481c90ef60e94054877b053e17bc51180bb03ee3c7449741f7944607240ca829f0a0e127417d85ef132a18744e681df1ec607da24ec0a90ef617bc29d43a5923a14ec4b54361806a43120cac3610212026c05d849d14460a7c31885d30c6e0f94015801b03aa105c203866d076a0ebc011840d07620cfc0ca87b70f7a1a342b08ed7290a051409f812d027215441d28dbb1b7236f4680885b1d8d0e961d783a50762) (q (ReplayFast.packedGroup 6 0x3cba157c6410496170a14fc069014209ec9378047047a0b2414f93e30b6645da151c11515c90a863228f38837f06fc85941d5859204d455040b7816e075214fc323091a4c1a0e4c49b03923f02013c2c9026a2a8405e802708ee4e3ca28429d89d244ba14dc017238d0a668cf885083fb19140fe42938c7e4d82148c10f09ca07ea147c59f08fd0a360748bb2851709148c7428984d6032c8384287a73230e2132c39920b909863b7869484bf319c2db8c648493160485e423f8c8e369a10dcc3b0b4a31d2108c58d08be022c8ba9145071d004e01b8012841f04848454203858e183a0fbc45b03ed07f6279818e83f313d42bd41f789e619240c741f5a1ae0bd20f5c2f305da05bc7c041cf88be10e432081bd223e3d6c0e741e98ea6290c78f41a18c8606820f3c4e908ba063a0f2c49f0a5907863ac8a7083bf10ec3af814528c1076e20081fa83af116c8d58f7e83a7436c60a41cf8ebe19b20c6c04b0319072e13483890555006e00d94008333006c0cc41c98036517a0e1c01b0a3906fe00d81ea81a3006c06841bd80363b120d1c01b2145068600d9080833f006c393419d8036458a0cbc01b03cd065600d8eba831f006c20d418d84b618fc7fb4187a0c64f5442185fd20ed060612d8b3282b309540bf411180220ffc70a81c481fb11ec28840dd807635ca06bc89d235d03561068b84819f006c749843308be019c1e583c90b66146c24c848881971c0c71640c9a18242ca016c01b0142011401640c7823e49a2062c0a1007a42ec08090d702ee032c19780b881770ee403e40af80363f149d28774815b00c47f8806e815710ac1f9938281534a645fb409b8852489a04cc1f50f81023e226842b07d60f7c82a83dc80f30fb48e5406d8e0a135a015c41f1c89008e16c82e3004500a62109390804b442c76f81e88047016c13d83a2803701b404c8987013600ac511809913a602a42f781d300f20564036801b004a008c01483b10f12276ca5b82d905ca016c6aa827b0a52023c10880d4815317bc1da83b10d761bb412480ae8133288c01585ef03a601e40ac806d01360ed41d886ab28fe016ca5b80af0dda3cf406a402b83a601e4a03806d015a00ac4c18099098a25f41dc944c813301b404c802b12be0abc05689830152074c03c8159280e026c20b840d28fe26243928e950dee0bfc055890912fa0ee44bd84b912fe0324434853922da3ccc3ba88b506b20de42fb8f2f0f9a252c31281dd124100ae05680a90132074c03c8159280e026c3cf829b00b602ec3928e95296e02ac36886e5134625ac4e1891107720abc17c818706be265425c89af0dfa032406280c7139a03744ac83790056033c0e1894303020d2c47e402b83c600ac00d81d7053a008c52e40cf8136074c03c805b296e1b944e183b9081a008ca038e950112033c1d080d681bb078433f826081af270c04d872503a6101c00d8379053a1dcc03a89431d7e195466a40cf8136501c74a81d300f2016ca5b86e51222103401180891a32373403f895906f25282063c3b507620a22062c0a903a605643cf809b280e026405680bb1d2a01e414d805b296e1b9448889c312d61034011808900da0ed41d889b5125e070462186310d1a2564155807f1a3102ee0e981590f1a01e4a03806d28fe131414840ad815202640e9807902b2501c036809b082e0ed41d7801b0766103401483b10dda02ec02d94b728fe1bfc26284d30c363c5c36780bf0d1e03143c6896f134e238449980ad019e06ec0de8bf7144a09144a340c5803600a405f898d12be25f446a8985015a19f460240bb81361bb403683b5075e14a414d8293018a24da054c1d302b201b404d83b5075e261c05489d30f12276c05d86ed296e2884294808f018b072c82840bb80da261c04d940703a6056405489d30f12276c74a890f06be061c392809912d20be403c80ab134203144c984b9135a0324434916d0a7222fc3ba883f06f2080c1c040ab83a6501c04d8417080e0ebc1d986ef0a4612848e08f41098d02a60e98079280e1314143809b280e134c46d81d3098a268437286ff013225a403c806d076a0ebc1d98f170a5224b402d80cf0d9e06ec06e866b144902660e9807902b2501c036809b07620acc37894b70132261c4ed878913a6131426984bb099e236c4d68993018a044430d892d1396077c29480c68133026c37882b3296e074c0ac806d144651fa047c28f05362502036c0a906da0da4011840d22a20b8c1768099080e006c06b8073011e026c1da83af076600a419e83410c3201b437784a10172131c0c640a98132101c00d80d700e6026c20a83b5076600a41968341020a02ac05483a305c20b640ca80bb0c32208c47340ab81360d04196833d0132101c00d80d700e6023c011840d073203f4055819b0112063c036c029082a041400d88f1121603044b8893b057e03cc036894f19763cfc14689228157026c04780d7080e006c0398099067a0d0405586ef075e00a405c83b3094210347d340ab8052006c05c88f1127602ac0368caf164632c4590822d289632da07ec029082a041400d83a5033e03f405c88f1121625c449d80ab1e91065600d80291fb9063e203840d031b132c23240fd8dde0ebc00d83b300520e9429180b9094102ee1a0833d05c20c44a2592ff0a8902661cb940704f601e402d84070036) (ReplayFast.packedGroup 6 0x2f32027c5a700761754221863b08421a642fe804f25aa40f430b8685103e0d9c0ee804d01310606225869904620602012c69d0049184622683ef1d6117fe12385ff25b5183e8a383350bed183691d8c2088ab1154274818e8b670ab42d982a884ff17f4000827f25a9181e72a8605881e3e9a301cf83007e3112300c2591fe517fe9038ddd08d5150e34f818c84bb096c83f868b0a86291a027c5fd25aa110c34c85d50c761a141b385a308423b1c81e884b0096013c2ae945504b917f62d184211b5910e634c84431842308c0c08bd6854310e415045f7887613bc2fb42c589ce0b121adc4e306b5061623d81848bf70de454e45f98b5215622fbc12f0a650bae175924a82df050c0b745f59452348c55c45f3870a2efa2f8c63d2041178e27a818e8bbf43bc19f45d989c6135a2ebc0d52181039e044801501cd173e0868ae48b57043c5dc40c78b56031a2dfc06100c63032162c05f0c7641f416245958fc23f9207ecc33185a308c07e8bf08aff16a419e40fd89c64fc443780fc8ad74fc443792968a5b2f240668c928867210c7ff41278c7a442495c40c587422f2a038c03d024e4414038840901890a863a98e8d0afe19cc9988a430a5a165415043f182e6034c8e541c98c7e41120b7c43303910296052816e852f3fb461142078c7e16fa0f5c09d02a203e46e582c4814b04bc27780a508761154256856b22e23dbc7bf90e9052d05be21d806508aa12b427481eb040e173c1f8818f11960deca24816f05de3de2124c13d0491173e2b592228b9344245df45c3911e3bf22dfc25b1fd516ee1198ffb21f61f3c7e345b589fa2e1c08e8bf089bf0bc426f45a18e6616822d9ceef1e6912c611e8d2c88b3472c22c8055096212b419f43b18bba115c86f80570eda007c13483b11e5e1a4420c91d88b570c847be41f9895a07e22d0c735031d061604e803909ca043c19e8fff2052061477a459b883e4624885459183e6169401b9027100236c22c6d1090f9e49022c3cedb044e49621a3c34722150fee12c80dd009617541fd8ff681a31c6406845819d52400a263c765098d15ce0f9880481bb0f9c06e456f8e9619ca2adc5a52055156621091f11ffd100608e873f20060aec3ea84010f89155e3b28a10870b442444790c68677168c19d417992ce1bbc0bc42fd84aa096472740df8a6e403c1eb40b389ca027481780fb0a2e02c4059838505fa20dc3f880de87170e4c1c582f489bb00ec26e415782ae048c0d542cd8b460c1205ec2cd01791546019823500dd153e1b790588a770f9c830903f244114d63f18a4689bf2f5c0a68bd489bb16a49c4910a804b18ec012447182320d72068c4df01a213721b7c7bd06de1ed2068c47101a1148e35385228a5f2f9c2d28bd88a5307cc2d2933e8a4b472c95b8f5481af111c88080d68a4716948da451d8882444228dc69306d63c1a138c40b04e10f362cf83cc8a2b39dc2d28e228337066c546450d8b2617221c1c77b15724e7c79982db0705079621c875f048a4c9499881e48a0f1cb43b8872f031d127e17c8145049e127c39144f3848e125a263c257098d135e03186a3088e18fc12b84d689e321c446644eb8d4618fc12b907f26a1135e9dc8fea89a704748018ecd01f9131e31f923924361a221b4cabd06d2131c3d0878f159d131e1b48abd152a1e1c54843dd89560f72262c439083213b427585b10cd90b6e3bb877105b61ad438d44a1880a4caa130c45f04de098224ec40f267103f620f80fc882b1a849be401380c6004a0f4c57f03d110361168414880f08a420643f187e2101a193c061064d0d3e22e834e86ef108c1bb43b988aa15ca18fc2e50771078621c81e0805b01a4016419b83360c7a24dc5892585126624993f2892f107c82444898b5635ea240c0392151106e21c8748882f018c3e144158d3a38c2206c6a11b91101e8d18cb8864f0e9c19340e387e2038a1ffc42726350ee61778aa2876b29642cd43b3890e41e21d8c82b06e21a421a7c15f22510a6e14d8aa085870b0c1a740d181a212ca1d7c4f128c90e9601c8035176d0d861ab83608713115c1b59368870749341c18abb0f3e2a221c1c7990f2e1e44543438186f602ba1bbc03526650db650a8a17142502f624b80bc86d70dec1bb8694820341cc0804369957a3bc455a878915090b0616083690c224f821b4ca0f0c0e28321b2ca9315362b44240879115310d8697b90ab1ecd0d7e1148e4286bb169c19e435b82320cf21acc1610ede15621a8c05904e10d3639c82fa868304d4955420581d2461a02bd0df00ae42ac10287190c690cfe8d48088867b107c19e414b8ad2052c848433d9ffe21d407e433b88f6519a199c11d06590cbe045845f0c8209ec1358fb51442447c046912100a20dec17a824507220aa2070c24f1db5027e02182c9026a038404f432d8ac6138c195c47b00720b2a168c2d117950c4635986be861b4bec158877528d10c262b1827c860f169c182c42306c10c0e5da83a117bd03961c980ed01c90c0621c84ef03790bfe2208eaa85f7109c93a42f9849e490a178c14f1e090bb60a980c685c304e484c42d58d8a1ad425042d3a5f6375427d86b90b990b460f98bbc84e31a4c7978270859f17ec30242c780d216fc0c742c193ea27cc30189f6857f11ec1f3841f2312418215ec76b0aee156a158c2e91e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c42288ba281bf11445e28bb70eda2f242b88fab178e037c5dd923708d6102c1f2906110862114427863681bf15c43c3884f25a2046423d906101be21245e88ecb21e51e1e2b8884325a241823b6c74f178e4ed43b6474f88a22e9211fc575087604ec11f819c81031dac22d8695241202041c6871726f11ca679c935e8ca3109431e809509c6149c635886f03f5188e31e82330e39066638c8131047d038e0cc80e304ed15ee62e8c3b18ea172c63982130a4509de0488e9f0b16309a071d1f70332038c2bd8c0319162dd46228c990b4e09dc728457b833247dc071857b0c4e194403586230476394437d46518b3e1ca4715457b833203343a98199019a038c8fb807b0af608ec2d48e51216915ee0488c20833306649e68bc2833306649e68bcc83334f340cc41f9984230fc624811908f615ea0ccc0e3177a2edc2d483ed23ee2f1c0cc918d177506667ff88491d9611ec08c8185252e43cc5dc8bc903f22f42071c0e303322afc31680930ca1100635484008ca32fdc328928b18ca168c8fb8c6127b63942328c74f17ed0cee2718423074e168c19d8e511ffe194429388428e9f1e1c2c5807b18960d443a791f718c11e1e0488c248e9f04742118035074e18f411992411ca21f3c2d185271cd90666071874f033231745e1877f0f07025461341998f0e1dfc3c184310efe06646258095184506661f693830c7a1e240cc878b0f1b02545f8419980f606623c5c47b07da4e0c8e4822d012a30bc6168c350b46147a3c4c41f074e30945fb8c6b023211ec879886f10e6149c4238c631ffe4a2c2d18c648f0f01ec5db8bcd0f0a162c5df8bc10c7a08b41a8876f17951e165e08777812a2eea3a7c0e30eee1d3a3c1cc310f03025463347778eee1dfe2188cd68eef47dc37e8c2a8edf168c35390148af73ffc104c87521e5038e13d871501c60fb48c6857b04121c860488c26841308242bd87210ea702445f847218cf627ec2d18e5101223d5a104c7210af5038e10480e28e43115c03d83ed23f6322c63780cd216915ee3a99201176e2f0c5df8bcd083e0fb431e876d17924a2c25691c9179610242d1857b1ffe2f44390884a8edb107c1d38527108621bc7ff92970b462eec3acccfb17951d4e900874fa3ee2f1a35fc429015907660ec86be8e4b1b0c3928f288b6f114421786410b6e0ac6a3482b1015d02de77280b68e93024c5e8474588a219041868245227d1d0e22886410d1e3cbc97a46fb8df6318239dc82b249e071a307cc4d18e6086c0f986e4802f10c4090807726f6005c2c2860e833b019421d819c8e6f1cfc8f9473581262f321a0c015003e0d04855461f88ee147a231c3f508a210ac23185dd0c3d156e11b855a8e671a94a2147318f9e213c3e8840b0c6f18dc84285368e571144105472987de0d5c2ee8b411d6a18ba393c42d03390d46938840b06a11c8e09a917a8dcb08dc0d98db1100243fa1a8c4510bba0d4486f427198622fc46108c350c7a00e42d482310e7e4eb20ccc4510bba437c5ac805904e101a603486e50331196e39f86a50cb51c8639f86a523dd1c7e12981f11b511c7635282ba8e374fb4617471980d213bc0c744cd812a1332375c0950dd50d2e2178641227e0d2c336471188a21904383830d04961ac2386c6ed0b261732385c61d1d4d1c2604a8bf68e0f51a415891668e071144217864124920c3433642e9a8d21dd424e82e91e211bfe04a8c688dfb02546304617885a185a28ace2b0a291bee0498bc68df311dc96f4591845a164237bcfaf17e914ae22883ef0a551bc62458618830f18f42d1803b046206cc0c38fe0891b22547658290879f102c3248647091a0f3a377cd5d1ac6356c31a8d568dd702445e0408fa3ce47ac04745e3889e178a374c4251d5d026e74d809a8adf09142b746e589ee13e42d8914e8b8b17147e546e38b523692370cf4514d110e66188c29087230ba36fc84323f91b7661d8bf31586302a36dc04b25cd1b6609c824325b51b5e5058c6a8dab18ec95f46d38bde4b441d046d189ca012c89640b3822602ca28dc0cb0a350ec694583b081af1a7406b46bf813e3fd235ac3e71ff9127e7ea849e8d5b159c356461f87d6187a2fec3e70bf9127620c849c882b110c20a431f885e485216ec2dd063d1ace21791bc8d6310bc8b44669885e3a8a244c4f723c506f621781bc834710bc0d14435891219a2163c435058d1ab635187a48193117406440cf808e033a240c47b0901037635080dc8d270f948fa468d98f6322c64493c318a11a2e0258bfa8d03141c972458197e216046114347874e00cc31d823b0b520d1a33fcf450cd1044635081f30896017c21282370b4a443c00381108cd7024c630465798ea086c34c8ab08a273204642851318f914367b88da4879710ac1e544b5991231ec64392e5191d0f2e22683eb23ce11941e5850d096919562138bf31882311461e8c49023a138c252935710dd18de3ee88512349144e2898da48c6b012c28cc41f2079144e7b884b687f314641fc85128b0308bc2c090088c63024c62f462d8126319a315c093184918a60498c648c4f024c5fb4623812630e2203c443080d18861fa92068c3f11341f084b5002a479a30dc05b165506c62d18421112221140d88d308c2f160c3dd41b1877a1ce40d84367812a2f020eec3f50b6e46ca04ccbcb0d32) (ReplayFast.packedGroup 6 0x2ac40c889e6810315c40eb827b00b6020420cc40b117510065ab807087671144320911f0b6219a21d8c42f27764a142004367a27e1c3435842f38862494a178c5db20e509561d3841f200d05de094901b083206dc86b817725960bcc06980bd07663e82038c07104aa433c06f425580e22eec1b3813f885e11443074071874e037c3a783b11b6604fc6188c2d184a30ac210844909c601c41788255184504fe06f8db30f0201ec319817101be02546d983a718c2318c607810f0aca36cc09f89ef0b12194462543b18f0a1d3c1d380df00be01ec5e68bc917762f1c2108449029e159427185c910de0ec40b88bb9021e0a449438bd10e7216241cb8a290f7219343b186ae8b9311242e443b189c62eec2b2814f0892108456d827b00b60e9c5df863d220644243ee887d111e21bc2a5876307622f2c2d1865b17a216241cb87b90e72143c331847704624c1c5de43b1829e112422883f7076246c4041825327ea3a9212ac63d045a095480e90130fba3c4a319c07101bd0f466d980de80e301ec03840fb8a4e03ea10dcc1307ce306206fc0df082e037c228930507a2037c2178ea727764a141fb8c270802086a1e8c3d1082e037a1e8c0df0ada037c1e8842f08a22fc4384860fa7764a14780840087a30f4406f856d8b16334226cc3e51d4d0f4606f83d1082f15c466843d181be105c1e8856d23ee07da1e8c41701be10bc1e8809101263a9c9dd83f70802309220bc0df082e13642b6cea707ca0fb463e8c2921ee31ea26cc57d19a1105e06f842f08a219041e88ea727760fdc200878500ca0ac4127913e8803114432087450e061c1c33443d78862497a1c2c47709b108262108209077d08fe11c8400843b11440ccc0b507ca47ea071c13b2811037e07180df18ea2fe4636819918e21d3c637819d17860474018857108a20244613923708d60f9439892411899086e04a8c5c833b15c4891419981c6037c6368bf918ea066462e819d18de086c2718425088a0ea4218881118e61a9c9dd8c790e7e0e14626419d81be2fe40718c6d0332067410dcabf1785067606f8a6517f2038c636819918ba31d404a8c2702763e0ca04802f0c1e30ea0ccc445075231d43a78c6f084a138c0cc8bc3006204742c68c4c833331d42128431240244ec1fb8c4d277631cc31e910918f2086c07dc88f0cb5037e07180df190206640ce8c670e6a0674633857100961114601803908a20e9c02f8431172a32641f3823f191611ec20f906110862124750884f0fd63b2c1eb84a3012a30c48c58c1b013a03ec19393470f7e0874059423f962e2c5411f832d812a30c20cec57100f6448c5e6937f16ae32620ccc0df19260674633873501be324c0ce8c6701c632042288c030862066464580951862162c4618cfb194232643c4832d20c20424425940900ee200c62291ad044e2ebc62b41998862319c025803908a22c5c58a83a70afa299464c81991836027404a8c310c0640b40f985a7044e105c62b435b8c8e3ce20cec0e301be320403d819d179a4dfc0488633193106762288c030862480489d8f01188a0f942348c99174a15842d38c8b06b61e1a06fc0df0126037c071856d033a037c03d8fab0c6e2fdc9bf8b57180118de048863718c22d5c63283e727b64ca231bc07b26fe03342f1cb57185d067606f809301be038c38a819d0adb317c19dc0cd03ef0244614419d80d606745fb8c63012230940fb8c61242e0cec2adccfb18c907de0488c250b162bec228842d14ca319497488431d4242240cc8c0e833b01ec06680b507ca1d4c066844508a200d421083a700be47ec0488c2d1856138c08e8c230c7a420c92040df8842038c06f876d086218dc0ce8bfb18be2e5463f86a70b4607dc63d8fff109615747568c4e83ef2c04581823f012a30a20cec6370eda10c406f819d17ee2e543c7419d8c6e1db4218806501be00e40ce81f7086211442b88b950f1222ec2b68c5118aa316c830884b0aba156ca0d8c368adb00e431e822d289e322464e929520c107de6308b9518ca0f9c2d188bb20c231ac425873f0d4a15742ac865d0c72193c2f18113181d067631b876d01be06740fb84510ada13a47bf8a650f121e2c57a823f184507de06f876d0c6e02540cec4510ada13a47bf819d0c8e019421881f715f21ca231bc76d0862037c22880e30c6e2fec62f8c7d00721bdc63d847b012a30a42c588c308ca32141f287368def11445328c7f012a30a47cf83e51f5e313a31bc76d01be114431b8bf70e122fc42c58cfb0f121bdc600478f98020f9c37b46378eda037c31b844508a2017c3c7809510221e4c3c8803908420e9c31e944f192248f4644479387ce1e242c58c2e8f2310c49c28c228f1f10c46318c610f1e4e14612478f95c243da31bc6370ed91e2ea278255185e449409d940918851e262188fac8edb037c07183a5178a2f043758bbb19f62f2ca278bbe81bf114407180df086211a42b8863708621144234913b07ca48043b68bfb18f631f487b87868edb44ec1f2920108621144210876d17e62fd4780818718011db631b843108a211a489d83e5240201943b687878b161624615827118451db60bd8039088a11442348421074e017c78085891c5607e41e088431092213c76585370ba612740c78639105e1db423d84e3023243cc64b476d884231440c38c888c6f)) (q (ReplayFast.packedGroup 6 0x2d49bf83dd985e0f461f2846b23da2d5c2be8c35185a088c61540a78122015c61483cd01be30cc025807b014e308406182410d6e0f446138c2f10a20a641f38845216a11fc5938ba4814f015c06f8c330096029c1f08c2726e630bc1fb83dc87c3015c06f8c33014e0fcc1eec46b0afa160461543d181861adc61392cf185d0f3602b862a876318ec07d437d8afa3e321b6c3f323e90d862be943c85d72ec434980b485171a6c7f54279a03e2104849845483ab011c2e284851fa104962f592e480af07542c5805708224a3202bc125287e015c0ea807b04f20a2c55f42798b1610bc13a82eb04f233ec1ca8245258a4cf42538f031e760da463c42bf9fe23db20eac125057e037c0ea8c76857f0afc0928c7503ab0fcc0ea42bf857e049467d81d507da0fcc6368c73278631320ead2bd03a90d66214823303ad0afe1f292bd057d0d0611c93da857f0f940ea42658e721cfc1328ca283ab04940ea943f18dd0756a0882bf03aa0c8c1a0834d99f632621a0c11d084e049402f863b19f6162c64e8c73094a10ac43791e1250631fa191c0df19f6326a0ead41103aa09a406f8ca30c463162134c0df193d075609281d5287e31d20eac2bf1a565044092858b03aa18ec2138031023a026c34c80a700be10ac8f086551f96011c2cf8fd11fda11dc28983a904d2316a15fcd2b2822324c64b8cfb1922188c62941d598f2188c626412580f60c8c0ea83230b1646340928109057e132c95842bf8646162c21784691d3e4b141a08e2f057e210c23f8245164d04962c5842f08d23a7c96283411c5e108c018812508ee0afc3e7884300de11fc1138b26857f01ec19183a1057e3a84427922118fa518c63d41258b160c8c74f842f258a0d0403d8e2f07420afc1db805723fa0ddc42182271d42213c9108c7d18f642246e18c13190a4014092869f0aad0d0603d83231c5e0e8415f847b023a4ca48308227108621244278ecb24424b142c58e9f267a0d3463e432381260c8c1a08357885e162c8f08cfb18be0f9c632434181260d046308323085e162c15f90611086478467d884f18be48846324299a59e0f9c14c434181260c8c2c582bf076e015c1a0842f0b162bec51092eb20de1d7c76c813d1b4e318c6a38c0f0c0e1b0c2708e1918d61dc40f584c906d90d0676c8ff086470afc0498c670062029c035832318c2485c62582332482395c3eb8c650aba2dfc36b4323857e024c8fb8c5f0ab60c8636d92e8857f024c51083b700ae01ec634858b0da6033464d8c9f085e4b1494691e108d632542088c8307ca0c846469329023a138c113915b057d0c862c580cd193e2c6c0f242d18d3a1a6463240c78066026e11d85a5013601ba043c153010e047c1ca80c703490b1e2e99364857348e47548550837f019c0df428d8462049a134c5630e7e138c224805f01f60f348a041d78c7a442472c41758c7a44248aa410198622bbc5758641058d037e02b80bd87e6474a038c4270d4a442439f85c280af02f495680710e4201c40d480df017a01c4200827b00b6015c080809103ae30c2080c0710352192c038807b043a05d40488423006a0e9c6158355185a4cbc224810080af115c1f6945d21be17748128057003e00541ee82691e5e3dec7d092710a561c3c25e862f0dea02fa0bac0bd01be09ec02d807b07da4a1420584090142115ca2e8129036e05d4333836083ef0f9c64c4161885e1904388913f0cda0d2c9ca40bd82c2105c2b68161017a075e03883b1035105860388161157e058405e807101be075c31686310b16114407484450096024c235846918ca0f9420592e9108604d43ed884f034e14dc0a485d32236020a0ebc07103530244315416182c206a20eace2f016906a605e80710e4201ec05a81f707ce19ea05ed435017905de08d8f4c817b2d5c05e80710122024c67d8c24817b01c467d872100e2037c13d805b084600d41d38cfb07ee2994228807b012242d48f68c29185a2bbc618844509c602f415181018b1a308a05ec0a102ee0c8c09481750eea1a3c90485db215a02f408086cf0cce4bdc243848882eb0c841b580fe8103050c24c81750c3101c60d4840100e2162c66880df00e203a42c58bb3010248c40ea82130b960a346748cdf19ce148c66940818102075406f8043035201c42c581d705720fb42568357070e21041ac937706810ae6038858b19a202040ea80df00e248c415c8bc2826f04dc249837c857348c4146c28d179902060d480710b16075c06f80e9010108065e38bbd17964c9c5df41a981be06a4038858b19a248c45e641a981be01c49188bc300e2037c3258201246206a40ea85cb04262f045de852317950a6e1688bc083ab33ec03841a980e2037c3258201246201ec67d828d01d2075415c801f013e0b249ac8135017a162c22883ed28ba0f841ab8f1907160a6c0d48f61042d0a365e08bcb177e0f445e2420180e205862c5828d01bd020613d8a21026a0e5404f84b103520584100407180e2309c04a807118ba01c406f8db3178501c6038845b010210bc72543b38c821acc39283b28103020417980de87a30f9c7d740818f0a0f4404044018ae23a7a040c071080217242b88bcd17762f2c2d186330102102445d40818ae240d425780808c672f2c5e38bcd17a215a4352873f15622adc307c6ed0fdd17267d580708323) (q (ReplayFast.packedGroup 6 0x109427290d3052101fe13b807f041d081e06f820704f20cee0138bc884f309e414dc02701261e12103c3d104f2009c2c5829b04960b6c1038bc085b70fdc8b285b920a5081e16d829b01860cec12e80271796138c01386a1026e0e9c20f820717a10b6e14d80c3004e0f845e1429b87a2162c13c84e30676112c013807b0742096416d8f430eaa084c14d8275123228dc51c8a3b0d421424621830f19b50b6e1d083d10b1609e429c833b004e11543a487650ac60b6a22accfb07a10b6e109829b14a60b6c799939f149e29443ca8a3e874309e41d043e187a2138c19d802709362f145df863f052e1d621efc6a326b50f4613c837b86f60e860138bc086f7009c3bb434d899a332a19dc027179d0cc61fb85b90942459213cc27905d7009c06f8bce852f0ea4225805f083e441ca3542799a96009c5e4829704f205240a8814f004e46c45e28bb9177633eca1f8bcb06622f0c8058299176d09e614b84e304ba10bc0138279178a0e8420f8bc307e64c8420884a684f3097412d829704f20a2e0138bd084f3112c0138277110a1f8c8d8808284bb009c5df420f8c760a2a103c44b00be18fc9dc820683eb168c69841a98b523ffa075c0a1025203ac0fa4093a6e2024c06f802700be2f3c22592c519f62f345e581a9178a0f9ca358daf10a106a62ba8e9e812709b40494199889616540414137804e2f0a049c02726e22f0a048c42500be31dc6088c6d0da231ca02bc1212326083a013c0571a96009a02bc091004e01ec02b836d026e06a4175872080af009c048836d089e024c02b807b17ee06645fc414787ee47d2048c09100ae189c0499299004e15c422783df012209e433c8c5d15f2319412e8c5f07da051a048c33b19160244013826d06760d3419d8c6e869b0334615433b81220dec22a834d114a09e41bd863b06761154213844b00be01ec6048c2709ca0e9c05a882f07ca223c1e891ed185e30d42d18da4869b015c1a68bf88677009c1bd805707be0cec1f0809104f2015c5f88c2f2532097461343e1819a44f41368bf886770f7c1bd80270ae2113c27a8f7f04f609e433c826d14420cec1f684ad203e05a48f6888686770cec63643df96ae009a1bdc07b00ae300c94c8c75016a2c545ba83e5004e15c422782790cf207dc6408147895a051c3618e1900b30fb44208059089e517425685710fca15541bd877319ea42b47bb43dda1c609da1d0c25b0a6a104a199c57d06650a3e217857d1a9d09de27192ae804f024414782771862009c14b8c28851f0a3c013858b01d20e840498bb318bd0e8614780e90b1609dc1d080931766319a1d0c58b25850a3e013805717f60fb41ef427784ee015c147809317ee0d360668752851f192c13b806b051e024c631852d28dd0a3e13c8277004e024414783219dee47dc614428f8122192c03d828f019a02d461583e5044647b461a428f83524ab43184277804e015c13b8bf917f6502c3a94277804e4a6413b8c6c804f009c14792990e42009c14780e90b164a640498bb318b90a3e013805707c22fe2062c3f32579009e13c832100f6009c12e828f0742031404883dc8643031401389fa851f06a4062c279004e031412ec07b06424dfc31640c5804e015c0628627004e031431680e904f2009c062862908460ea4225805f0c76024c631825d10b24d5c43e886f1dee19ac147811f0b162dfc0d38c6b02924aba147cc63054612945bf8c6a84bb138c273866b0256303a062c0cd0699009e025827900d601ec01387df10a60974967828f08b609ec062445b8126156a147c1a9004e1f7c42982790096097496787dd00f60e841f292c928de108c0488c2b09c6116a12ec25d08aa1c8212ec455004e1f7c4298279231a33ec1f2922118e5009e147845504f2009c6388091184e3bdc8c68cfb18de0f94639842709c64884428907f1899009e049825d012230b4013845799f6324212ec42308aa09e40498715051e10bc025844b0122115c6128485185e17549b992cf07ce3084428885504822114441847f0b3e19c4611863904b912160488093184a2bbc217844b07ee3c048f6846b1a66104461a85610afa1d9461584e3048a10d424390790946151c43e845ba0fe308a22bc09300d601ec01380c599f6319471780c4804f0a3c074804b04f24dcc96783e710a221144528423004e30e2147c455085e012c13c805717f2024c5fb809117e2162c8c68cfb251a0f94600841126e648845f9885104822114147867088ab015c94c83e187e60f7e8c6875286671d7c24c427981be015c6028093012231a44528c32825710b4095401d9082007413c405781be015a0a3d0d507bd029e2b3814680af0244053844d07c2015c2158f0080af015c619845b08aa0f8422b8057090a2dfc6168c2b184e30d41e88332890b015c618445ba3ee029a22bc0a70ae24dd21f0c3e100ae30ba22ac297014d0f86053844d00ae01ec1f691f723da481c61a90b51862188c61143cd806204748344297889a4aea0eac3f303a9029e048805700be01ec61480df18660f340538c31052e308411d83e108aa309c1e880b488ab18ec21483a908562e54616836118563edc80143e19862308411d8438852f024402b80a71862037c61983e1184e0fcc7ef85bd1f9630ac617859f023a1a6414b43e180ae024406f8c33014e30c461483cd00f6) (ReplayFast.packedGroup 6 0x44406f807b03d50b160a58059022210c49428d4b20be023c6488c710c6a31f214bcc910baa31f212fca29145619f451341eba132091c90083430b65052e02c81110862091c1fb8f0116fe11ac96c85610e72052c72684e30222016484c81091b66023c12f8c5b181a07ac5fa425f89c6044402c90990212417c6d9808f00fe097c0158c7903d62fe2015c3a70055097e608856b17dd052e088805916fe352c82f8db300fe31c45ff8c970296393460b411180fe025402c819d0222318a103c50d21e5044603f809500f6037c13a807f029e1594047844b00b210c40888c5d07e62284625863f04b6081c635858916fe4f5c632921918be175453c42078eca09dc103888104be220c34f868882230164218811124a62fda088c08f00fe15ac625408f811e037c634805901be044402c8db301be301403f811900b2480406f808f052e10c464a8c4709c6159419e835d0b3e16a464d8269056e3c0214cc3e521ee325214bc43109fa0a5c6348db31a9645f48e48c0527f6327c65183e5023200e4104429784da31da088c9ff18ed024e11489f8811f025403fc07f0126023a07ec1871af9024e02c905b00b21dfc06f80931906327c36c947914d631a40178c59289e31da049c09309c601643bf923101fa012c0888c03053229ac63a41118baa0ea4271844900b2017c212863b0d324f4414b82590db229ac62e40fd80b2320436c941b18be044461e409380b21dfc918809301be31f45ff8c9500960a64a1f8c70811f01fc0498457011e016467d905b1931023e271808f00b21dfc2c580df00be109467d8c9b18fe09640be87dd113a291c10781390292199464e40fb875231b2047c55b0db2016203fc0df00b210c403f82c50762113407d8041011d03ee16280fb01fa0dec02c8431064e309461385a30742309c1d3863b084a016421884e30a4e12bc421945b09410ec607d8c25064e30a41bd825901fa1a64162842508960164218805f075217549e891c909c630b2193c07f185d0b1607d80fd00fe0dec1f283f307da0b146f18deb0c0237c2162cc2f0896017c6d7885128d630a207dc37b01fa18ec03f844b00b236cc90080fb07ca0fcc1f686ef184e0c9c25840fb80b248046d980fd0c9601fc1bd80df086201948f691c9095a0b142268507076203ec02083ca81f718ec212864b1bee0ed42e58df10eca271c07d43b180b248046d9863b084a192c1d383b714b21212162c0592402192c6d984ad0c7610941d883a7076e0b1429384330ddd0ec661380592402192c03d8edb044e10e207ec0fd00fe0dec02c8431186230946178db320be2fc461392850a7630a207ec05901fa093461840fd984201fc13d821301f90976518867d146903f61bd825900fe037c03d8c2f03e61a8413d8275147101fe1d8825d08b60fdc1bd805909c601fc2cf88a101fa12bc6e685a91bc512be225805f184e0a9c61040fd81fa30c203fc0fd18620dec5bf8c350e7e01fa12ec0fd08b60fdc1bd8059086236cc3088b7f239212b412e83a7076e107c618863b058a1216293888f1086369424242c58b52308212ec05908d6158422584af0b3e228412e8df31bee109416284b19c9a3022257c4af00b212c439f89ff1bed12c621284e3089601fc6ed8dfb07520a346f044af80b227fc6f9407f889610946a4888f10ba217c03f44ad9ba638147038d610c761cfc34d85f913fe37ba07ec3f701be016493c8d1d095a11ac2b08c251b66426408480fd184d12b668e805924f20dec5bf92cd184e30b461a8c29083e138c2758c2289433ffc5f844859bee3ffc6b3445ba83601621dcc76514fd0ec602c843107ee0e868e48c2c86f7037c619425d874e0ea46f5420787ba217413b4059804e01641038b571791081e013825d00b233ec5dd83a117860e9c22d80df179e18ec225842500be138c2b2814f10b221f413b854b17a21d8c1cb85891f1105a639c8f5280b3009c1d08bc315b6037c5e7825d04f6186c22d8bcb0b460dec2278571076213842728bb900b21214447884f28d62f141f684ad203e221c0b44059876213840138bcb06f615c422d83a11786168c10380df179e026431d825d04f6186c21284a103ea15644478bb7109e51ac5e283b90ed20162250c4e517722f0c5e585a309fa140428184ff15562814558812911510ec60138bcb08b60e845e185a301be2f3c1d3863b0896109402f829710622f142ae83ed23da12121bdc45b004e0e845e185a3074e037c5e7863b084a2f2427183b1052e2f445e2829b8b123a7a12ec45b084a0e8410380df004e0dec14d8bcf17822f2c5e180991792112c2d183a709c6444412e449981be009c5e78bc517822f2c5e18099089618ec2fe8259253d0dee1bd802707422f0a1bdcb7f004e2f0406f8bcf08b61a741d3802717a20dec447845b0e7e009c5e084250913431c5df437b88b6009c06f8bcf0c76109402f837b24d6024c5e44485979e36945e8445b840e0f860138bcc8743009c1038bcd01be009c5e7826d0c76112c1f9842b004e0e8419d84e307c211341e892e3199a1a6c3b2856307ba217442f92110a8d11565bf8bca87c3009c19d83a10c7610941f9842b00be2eec5e2941125062f441eec86f111e369493d84b68743009c1d08bc887a310ac9eb43a1829e138c22583f32532009c8f68bb717a204641ee81fa84f3)))) (q (q (ReplayFast.packedGroup 6 0x17bc35382130b9611ac29183e5187651ec623408380fe004c06f8059018a029c2c5877f010611ac1f28c8d18c2180463d408380fe029c3bf858b0106031400980df00b232346478c61191231ec3b2869b04b20fdc0258e19033205240a88c1502423b049bd40a7814e01646154083810601645bf8c888107031400b80830282004c2d280370bde016463093e50dca3142041c0df00b23234053807f010617bc02c80fd0026192c02c868c810701fc01f80a70b12031400b80df00b203f4041940926f6318463d8109182a0bf434b408380b201fc05380fd0bde0314224801301be01ec6f28df904b2012c2ea92d507ce09d444f88a71bda214c3f1927d07b6020c90c853d14f103f63bf8c2a818b01fc05380590db230aa053c07f0862031490080a716fe03f40a0827b0026037c02c93d723da0fcc6468b051612060663d83e5009e31ba0a0c059187d03f602c8c88814f029c06f80591919029e03f80c5002e112402c8c8f014e393460a40c580b21bf2047c7130a9d01fe02c802700fe2f1a036c63b00d901fe03f8aa9002e0bac8fb91ed0026009c1f283f317962f145e19221084200e42d1911480ff037c0138bcf0afa01fc7d4828b0eca004c34d863b0892009c5e58bbb23ee2f142ea86850bfa03145e1407f804e2f440a7857d0a72004c06f869b0eca159c2fa406d8baa17f43424017804e2edc03f801724022fda00bcbf301fa005c767806d011d01fe07e878d02f6038c8168bf3044e01fa07ec05917f9005e00b857d1f5247dc00984210d162fec81e8c00802f004c21080df0afa47dc7d480171b2501b62be801301be01b46c8408f9d9e35b203fc0df180a01fc21d84490026017c31d869d1d9e15f45f88bf902760e9c21092e1004901fe0138bb680db3ea48fb8d8d1b1206046bb40179b3e0f9c07e4013802e01b47f78012802f01fc02c8017185501fe02c8c5100b201b421880130dfa4a1463d804b1a96321c0a78db317fa037c646844b04b6020c3ee8e4d0fee074a00bc01320b601b2009c059191647dc0478c6700da3204196923126e209a46018c9304b2004c00b8c1a8027012c22283a900fe054404e80830fba004c62b41078282165a047c05919164654036c3e100b2009c5e3808f0afa09ec03f81bb004e01b430d8fa9265a0c440f2406d8afa041c1f9848f00da0792047c08f0222063609e842f0b161d7c30285328223016437d408f811e016401386eb198e33042be8361198604443508fa91991044602c8027198e15f403f8fa923ee332466283e707f5023e01380df069901fe03f808f049a04420a5c2f709510446047920100b2322c63380e30659023e0138bcd00b2009c0478bc6812347dc5e2408f811e009c5e080c317862b5c17591f7178a2efc08881e928e21a840484111804e01ec06f808f177e09d48fb8bc505d62f0412c80c3178615f45e886a301222f2c68e833117923ccc1dc40918baa0f9c0c6408f85d615f4061802704f6090430d91f705b60a845e18bc517962f442ea83e70a862efa00ec3ed003901fe0138bbd033a009c5de8059011e38a403f86031bad01fe03f8cdd011f01647f78c3e80ff311402c807f232a416c6e8407f988205ec84c824720be037c218805900f6053c6238c3f0afa370c2ff812f251a4cf4624900507ee05c415b870d0ace097a02cc059022236cc900809117e6016408889ff0296024402c8111011e112c03f805f2402064461d8119240210c46208c4509c615942794191a402352c622414b8122016408892011b6601fc0bd843109fa052c227917d04da3c045f98c3b1c5607e20a5c0590222052c4ff807f0aca024402c8111240236cc72686dc8297024402c811124023102048c059022227fc0a58059011e10c40488191033615c48f08c75083e32041528c98833702440f5814b1925064604881eb0296016421883f72392324a048c1eb00b210c40c8809107ee47246388059022210c48e481eb1b66023c03f85a9040d02460c881eb00b204446d9808f00fe066c2d2809103f6081e1038d9d0e7e40dc6bc42078232061423d82071c9a371a0fdce7b1b4a22547658e4d052236fa048c19b00b204446d984310ae247840488bf900b204446d9868b011e14645fd409180b210c48e483e50ae247840cd8191011e112c03f805f023200dc0488daf08f62144104946b1909024602c8111086247241f2857123c2037c7268090833706440f58059022248046d9808f0862066c8e483e518e601640888db3011e00ec76381fb109636842ae86e283f701fc08c847b041232720cdc63b0a2a36647478e770d361cfc2ac419183d6052c02c81112402023c03f807b0b1245f45bf85cb0a2a064434c8c9083232ac40c481930322066c51641eb80b204444ff807f029e052c02c81111b66023c225805f03d6138c6018bf9084a18ec2d483a700762164417887d108609dc1e092fd180d07ae03f856509c6052c02c81112402023c08c81eb0b1247b45bf83e50b960cac32b8c7283d707ac03f81190aca138c0a58ca10afe31e20f5c07f0232053c271814b011e112c13b887d10e24a5c0fd8c74829701640888db3011e112c06f843100be417c6a5824721320424942814b03d64cf4339866f0ac216243969219058a138c193849706f731b463992e518f10c9e5fd8c0125ca301a0f5c14b00b2) (ReplayFast.packedGroup 6 0x2560098083002e31845f1845305ba19e42b88589274602542f584b4812b004c33c8be3002e318422985710b124e8c6438c8f0eca0254645869b0c76020c63d844307520b745838b0b278e3c04637841d08622f1c02e807d014a0f4c3428acb113a17b442c859309ce15045638c15145e16a47ed909b187d02960098be308a63c0420e83f70b1630ac2b08c7b07520b745838b0b0a922abc60a84bd097627ac1408183041a3f6c51740958026005c630842f17c6114c903808318f60b7403386790ae2321c2c483f7191e141c0928c888107004c5f1845301064aec645408380262f8c00b8c6118a218fc031906b04a6015404a8c87088e020c44e88830fa2204c9b78c3f24022f1c2148233043e0884002801106364904418810901ee138460a917f020a30ac0508b86812b004c9a68be28107004c5f1801718c2314431f906b04a6111c1078c8f1f4631bc5bf8c890d321a1c2e9909507ca01f4892807b978e480461f401780f609ec00b858b1c2e10c402c8c8b113a204c9178c51187e095c9b7407b802e15c42c48c8f190e1d94223805919161a741498c50802f004c02c8c8b002e1a745f1845300ce2c1c585827b225631bc03d8c8907ee2dfc8cc8e19191e10c45e38e17006a020c63d8443012a321c052889d041e094c236808d002a0084029815d1ed2451406840a580262f8c5858b0708a60164645869d002e44ac637807b19120fdc70c919908622f1c13d8e17006a020c63d8443012a321c02e84210fa2204c0be923f09ce31440848c1522e60c6c99a409582be4c0c823836304a61d8c1bc8fe5228a22740d387d1021248fa041c01304f62f8c8958c6f00f632241fb91990862385c02c8c8b08420e9c34e863b00aa41ac23e934d22fe094c2e98c87251e305203dc01300b2322c00b863b17c6000476a8c7b111e0154835847d269a217c12985d326ca321a02cc01318a218fc5f1805928da323c12b86a3085e48dc6438feb113a204c03d8c7b0886131c61f824d178e08ac3b3800b113e214c2298cfb25c632249678c6e80f7004c5f18059085e017e1f6929280b3004c5f1827b1c2e093461f805918f64b346448c51280a08a40d992391d6e31ba02cc27b1c2e093461f80591912101c628405980264bbc5f1404b9662025c5b5402787ce09fa00ec4531f79005e1138239046e2f1c7718c3e80270164013804b00260fdc00b9225190d004e02f801d00b2037c013804b191a32240098c7b012a03f2009c01d04b2004c1f38ff280bf009c00b805918de09b4643404b8106009e8fb805f004e012c00e827b0026192c8fa83f70931017e02580e2804f012c00b802706da2f22025c04b00be007476793710f05012e053804b003a004c02f80df26e23e2c03d8aeb17e2029401c8c290d6a051c61740a781be017c9b8801d012a30ca02fc01701be325421d801d002e004c225863b0d3a3b3c2be81452476310463882370189012e04a801d826e005c631805f003a465402f8013014e0444025814101de051c632414180be061c00e4111822204de02f91950039044657c807b01be017c00e9371014a317a071c0170675007600b80271792017c21680a70026037c0138b95003a46c40718111179603be1f380ee8223017c1b6813681df3fe40d8885081c7009c06f805f085a00745e240a785d6037c634919500bf037c02c8c8d00be020e02c8027178d017e02c805f02824804630405f802e004c02c8c87160a2c242b884311f52478413691c90302322200bc05f002e3b7402f80171b66020c02c8c6080bf01640138bc7002e4a64224801301be009c02f812b0afa2f0c5e78bb9074e108431d84e710b221448fb8bc528d63ea45e54083802e4a6413d80170892004c06f802700be020c088812b17862f3c5dc83a7084218ec12c815109ce216404a87dd148e0c82041c083002e48c402c80951855020e76e80178106029c30b801680ff10c45bf922d1885005e03f80831d9e0664053801701de3e0c81680e30efe2dfc01782270026037c6088c1d04360b44a3d40ef802e302404a80170332303a00bc07f01063b3c0cc80a7002e112400980df01de053c6348c5d184a18ec1d39444829f01fc04180a709ce03bc7678013029e025491d84ae829f01fc04180a7033203bc06f86ff186503be218813b0b0613048c391b709963862053c08300fe46540a780ef014e30920a7c0ef0026056431d8191014e020c03f869d04b2053c7f5889d11224344306414f81de029c61a40ef812a020c2be807f033631ac2b381590eca053c05380830a72037c03d81d30bee3ccca128a090cce3cdc0778a8b031627920e9c01303221084224801702b218ec1d3935d181d066e041814500fd05660ac80df0dfd05660cd8191014e004c06f8de91c16376435481591bbd066e041923b00fd0646041807f1d9e066405381908333020c8ca807e83231e0c03f8083030f3b3c62e40c5802616a421083a700be06448ac40a7810601fc81682271f0600bc0718eeb014e061c062919518b903162c292d10189064623b865f1dbe442a062c013170203120c3c77f01c63bac00980df18ee311c641832308420f9c0c38c58814f020c2c292d100fe020c2c28eeb01c63e0c017902d044e029c062ccfb018900a60148edf21c9031600980df193a326c96e8c72814f09ec00980df0c96)) (q (ReplayFast.packedGroup 6 0x1ec0ca84a701f90656229819508a61134107845308a20a2c229803d0332109c1408cfb026e066c0a392990322037485281d2833704dc140803d0332109c08e819b018606440a083e708f608ac1bb419b850200f40cc81d3057205020cac03d28ea066203dc453030603f40c1845308a211340c581950336138c0d3819900ba109c150807b0516083c9ab87cf03bf06441409299047206c6801814680f7109c02e845108a600d45bf81b10516168c1db819509c61134229843f00f6223c42181f50a0a0f0a0d8c453026d069e2288453054201fe03f828a833703f4a0883e50db2066405a83f303210656229844f02a1062e229844f02a2114c2b281cc830f145c93d86628307113c2b1845302a106062298fc282e3114c131808d275e06aa0acc441088e39a2032c0e100c9053e2c4801c80cb019432286c70d8a1af421e824f0e9619d4126843525f501967f780648243114c2ef846c820f45843bc83790119019601e824d00ca190c320841120b6480c950812d002a11b48a880890292352c19f877905be0bbc06990ef251a481c99183e307ee0f942b09203025a0424867905b049e08546b482ad068619bc2cf81070242053c7448d9b1b8a061473c414f802e305c5ff818518e104861f2805902420c9c87b837a8243138c6238c0519360d7463b41079812041c090814f0fea38046ff8e0325ca37e20a7cdf11bee37ac9728df48243359c6b18d6525ca3572083cdfd1bde4d1c6b0409394c6297c3be8a6080cb019435c86c9007a093c1268453087a119c33883f70b99019601e843d00ca114c0c7803d08a6480c950812d002a13ec044854d2245016600b8c8c80830fcc753403d808200f412786b10eb644fc82d8451087a0194320818f223e065482690730b261d0a020c19d049a00f412786b10e9644fc32082f908a210f4032818f0e8611cc020870b0e19010601e824f227e4874032804123ce16da01ec28b007a36cc0a3803d2402417c726919505c2074c21e819104b207ec0e6814f030a169c09b403d849e00f40a381eb0502048482d81cd0126127c02c4093820e0a0412784310cf204640a7825902824754096825703a609d4049414f883e11ec04e90cb172a0542090c147049a093c09b81070502084c0e981f30b4e048402c902d028a0a3c2be81df039a09640a881710216137c4f6412183a6041c1408fff1096200c1af8140820f093c76d8190807b00f474c41058d462a5203fc07f020a06ec090833b020e167c2d488a10321041e0828121046e041c2128eaf111e3b4c91c814082430a0409089ff032104866d9810500fe041c2d48147030a393412c4111916631aa082d41b03a503de1a6828080ff044403f804126f6073203fc1cd0db20444918814726f600fc2188057020e109403f81e9029e138c223818b0d3a19e413a821f11362554187407fa6f600fc2188057020e10941d3847b01ee111c271807f040e06a44219109030d01fe083847b0862048403b822726f600fc31d869d004a40540f285a3065a01fc08240f78302009407b41118306091c11081070306096427284250c76069c0cd8db324020e9c12f8111022611ec0d4859b10861cfc9e981b122fa0562123c6d9050108860c1943f13fe069a0c1c259030608840e68107022610c4325813704f648bc12381f303a5091e917813914d60b6c10985cb13e508860a392310399060e0c181cd14d606420c1c3f72836060c45782a716fe0884123825b018a0a92153c10709ca01841d383f7084a10c409c858b00ee2dfc2328227087e0a9c8ab873f0209060e08893550305041e00b81072476074a19dc3e50675041e0838361002e3b3c0c88281084203741b6d1f7041d041e08380171d9e0642083c361002e04dc2be843107ee1194083857d081e0734140916f08ee0092083c57d06da10fc207844f020e10841d3863b050205440a3802526ba11dc8a5825886db0fdc2be907a86c3465400b434da402074a19dc34d06760d841f58f9686c3074c9c08190869b074c09b938107ea064219dc40d02810cc6553860f153d0cb620f83a70bb10c8e320903a86430fcc752431189c6159423843038e2e0e720f3c06703cd0bf6019924081f342b4101400f801e0ff407c4013802614ba17bc01306050bae0098f4e85b7004c69042c580262d2215bc013168d0a960098d068543004c5f4428b80262faa140c01317b909a60098b4284bf004c679425b802633fa12cc01317a9091e0098cfc8443004c681421f802634a2107c01317c1081e0098d1883f7004c5f141eb80262b7a0f4c0131a3507960098d1683a7004c5ec41cd80262f5a0d8c0131a29069e0098d0c8337004c687419980262ed20c8c01317bd062e0098d34830f004c69341838026342a0c0c0131a7105660098d1082a3004c5f2414f802634fa0a3c01317a505060098bda826f004c5f3411180263422082c0131a4903f60098bec81ef004c68f40ef80262b72076c0131699038e0098b4a81bf004c59e40d1806a108c03780972859031622386a3098d02e63538572814f1d9422385671b45029607693bc812b007c00a80b88107022c22e826b039a487c8a4808d1162166415590c1041a17a203dc0130c764d5c41783a71a79005e009801718c22f8c04a93f91916020c63d8b0516123ea48958c8918de0f9c027942b00f5) (q (ReplayFast.packedGroup 6 0x68c1808101185a30ac33686710e72089c0e78c2f03ba308410981c1049e1d0c3aa92f5177606e461a81c70ac6021413e802d17e10776320842f0202092c33841cf8c8210bc080866d039a06f45778aeb03b903ce0e681bd0c8210bc5778aeb01e6040433681cf03bb068c3ad82f10e85073e320842f01e60404338824b185e190421780f3020219c4113866d0e7207341808c2b034630b40de84e1065e308410981c101c22eec19a834b0eaa49a461a830917e1070661181b30c8210bc0808671044e07341808c2b065e3094613841f20ca43b41f28c29070e182425d8078820307341808c2b037a13dc27c832f184a10bc3258c2308a62bbc57581010b623d146138c21185e107c9f7906481e7066c0794195985e30840f9859f09fa0b4c0708bbb084e0d540198e970aa103ce0ca80f3039a1904217845300ce02bc75c82b0815f07340de849d085e114c30e8466812707340de849d0b2630d41978c250c8210bc229806715de2bac20d81cf09da3f642628c2f05d21b9c61082130d560e240f980af012503ce320842f0cda1d7c21781cd08a6019c320866d033e06540cd873b186a19c41138739185a30240de8c2b08e6158c127824b177603cc9a281dd184d066e21793ba832b10bc45d80ed039a019c217845303fa19041308325181230d41258c2102ea3474079cc21039a0cbc6128c2f042607cc3558a19147a03cc1a589f482eb308c0d980ed044e19040e680670e4e30ac21784a908a607f41978c2515de2bac2d78f45184e30bc20f90ed269a30a2076c42f039a019c32084a908a607f41978c25037a308c5778aeb227e0c4c33f83af186a30bc1098c2103e61aac1148a3281c7352c068cc3101a230d40e080ed184a038c0ba40d1839a065461681e50336158461280d12256309a0f4d34f18510346a16805d08420e9c61684470c760794271825522ae1f6428580d083cb070461a8c2d03363094a1684e3088e10a402e81e5184e0e9c88785a316fe30ba0f2cc2d03ca1d0439e81c1186a066c612942d085201740f493a90f9e400c103d29917e107a61db8ae915da0ea41d683ab185221ec1f5885707d216244c841e583363094a1684e3088e10a402e91a722ae09f444a83a707522fc47658c2718521be428741c1985a066c612869d285a138c22384290c76017439f82bb22ae2fc41d39299184d066e27184290c7601740e68453033630d434d873f0eca158c290805518524a0c4478efd1845066e0e6819b034f10ac9e4419ba612309a0cac1cd0aee065461290e701c710ac071807d184d0656a168577039a4d348958b7f1852309c0008c2e82ef04240bb8f850b6905d607181cd01da309403e8ebd020b0fcc61340ed8d3618ec0e6942d05762fc4905942d0c76408444c87d9112a3b2c39f81cd02ee302406891f9184e158489540e3839a114c1f28467085607349a68c2718520f9c2f140df88a64e8a036c4e3084a4d5c1ee405b884e4a1a025cf9305e9008e011844f0ae211a45108431282e0b9416c804b04f6085c06f805b0d7610bc365802304da171c2168431081215c422782e305ce4d342f4882923ae1a9c30982cf097e0f9481a834f0aaa1d8c03680e3160d01b659b8b2b165e110c03640e3847205dc07140df885e2c5202dc6bb085e1b2c011826d0096171c17282d9293a288413d805b042e0b1406f8ba680b71aec216842f0d8e1d84365802304da012c2e382e505b209ec10b80ed00b62c1a076c04b293a1aec21786cb004609b42e382e501da2eb406fd34d286d016e17282d904f6085ca4e82b30d521cfc5308a83158a2b340e0860b1189012e5ab80238046037ca11805a8047008c228858b1f62037c035805b282e0b9416c805b04f6012c10b858b01be008c22886cb0d8e1aec17182e721ce102c217846b1d3e171c2f48f290eea20a41f2861309aa1eb40d78109162a08e4071c2cd15f9037e011845101be0f5c56b40df81de2b5c025805b04f6008c22886cb0d8e1aec17282e305b20074875843108ce4eec942821707e6133c3ba83a30bd23ca432087610b8e0d943098bac8097008c1fb804b01be44ec0cc40df8096016c03594168097008c944845116c60fdc02d86c70d7633ec7538b7f27da3a943b0841d0862504c0258b6f012e2cd2025c2d904f60b8c1d1804b01be2ca47e68b3a81bf0e9c11c809716da2dcc5b08b6909c61cfc354844102e9016e01184510d961b1c17282e324de2be402d826904d641ac06f85e907ee2dfc752877527e9037e57c802324de016c134826b0d8e0b8c7f4869108164eec3ba40239442008c7d48b1905ca09ec17182730d8209ec01182e30d8e1de417282d9042e038c08280df050629f433e8a78820b2934525867d14a5038e01180ef003a1b04a108b0d05ca0b6413d82170d9a0b9c259845305c61b1c3bc86cb0d760acc873842f08563b5c2e390b1281e09442a2825d1491037e5598ab90d0629ea011c2e30d8e1de416c858b0b12041415b80e301be03b43b2802304d249bc13d837f07460f7a082cb2505c61b1c3bc8b0d020a162458e41058afa162c0828a2116d62dc45b3832d16c1041638a85890b160b8c16c827b06fe0e8c1ef8b188047016c011837f0209062e01a8137239a050203dc07b0ac24a34235846907ca10c42158199030702d40c8407b880a10440c184530316) (ReplayFast.packedGroup 6 0xfcc1f683f7184e30a4617827f184a013ca158c2124022eea016c01b186607349538c2b01a238d45dd4021803630cc0108bbb01c600b2010c01b18660734229843124e6302401080771dc201cc916822717e2005461080891dae05241298c23216e205c3fc902f005b3eac6154021839a49cc6048c2300420524218801b18660734a0d9253028a01946108bf1185630c4118902f09ca10943fd87fd1032104c0f490b68043308c0e69273181210c400d8c3308a602340448eb9195a00540248c291d320ea4221824304e60de49198c2b2836093c9298c21186239245f8401b804210c47528071185e008400d8431220a2fc40168c311846024c612822d0c7a0f949c9810480e32044010c02d1862308c0498c25045a18f403181cd177610a40108c2f00e230ac0578c27006a02dc0378177185a0fdc9068c292506223c8f69021186902de0388c2b17760084617802d186210a46118093184a08b400d863d00c607343eb87cf0aba408461a80b7185a4a0c1fb920d185102de22984f502ce0af2057cbbb00421c6a038cbbb039a0c5c010c071039a00840168c311846024c612822d0c7a309c01a93151ed501c600d8021005a30c42148c23012630942d68bf1006202e47ef8c20804330ac0498c25005a30c4353801b184607342298021185a059c0bb80850e7e30d445d85770ed62a72010cc2b012600b46188c23039a138c010940518520ea42208071019d00860e68c2b004209bc129808b012630940168c310d4e308c116801b15de2bac61385a302fe39446108bf1215a4d62010c1cd0116024c612802d18621a9c2f78429184608b400d863d00c6114c835808d1dae30a40b3801500420ea4616844109c64a0c0eb87cf0b3e16948018c2117e24c1c05b93588127006c611802d186218f403181cd08a609ac90f808d1852059c1d48c2d0882024c615842509c64a0c42180af185e03cc5dd92e900e2033c61340f39c9a006a057c1cd0036114c135808d15de2bac16e80d51fb5024e0e6826b08da0054229808d243e0b7400d802d186210b487c820b1d4a11a438c8bbb07ca4a04323807d0bd24f1c613401b839a114c00d809301e63094135846d011a0144057842d1f563a9423481732502072c3128eee815f07340798c25243e30a41d4845304d6023416e801b184202bc5dd8033005a30c42148093186a308c1188c090c7a2bbc5758c2b06aa139439f858d1eda11043528c2d0bae30ba079c01b184202bc5dd8033012630d40168c31184608c431e86a901e630ac1aa93e881e700b461880af177610a4611801b184200cc05c8c2f17060732076c25302fd02be0498c3500363084604802d1862308c0e6845305e62fc404e8037015e03b46128ecf0d52309c1d384210b5205fc97c833881db4654057c02d0036073417980931846114c61580af184a27fc7588c2707ca09c2057c093186a00b4618873f084a006c61082f317e200dc611863d01721aa461785f927da309a049c09308624eea049c1cd08a62eec049820b06a9024e0168c31177610a4611801b18420bf43eb855d01da30ac04994550b5202ac6134093805a30c400d8c2118460bf43e988470126309c97e8ec6812730242728c23005a30c431e801b184208c417e87d71032409c12987d51d961574019842915de0734575842b0126309405c9367185e194c1fa81868127114c8a493c708da020c046939d0555006e604802d1862308ca0d8bbb085208cc00d8c2b06aa024c6138035015e01bc39f87cf0fa630d4423802d1862506c5dd8429184618f4031858901e630b49418e9f185103ce0e6941b177600b46188aef15d61d1c9a68c2f25d230a2049cc2b005a30c4a0d8bbb012602bc39f80cf815630d2049c031040d006e0e6941b1776114c0338aef15d6006c01a803101e5006e0e6845300362d8c617401b885a024c0e6806715de2bac067872700360d6c9fb40cf981203b461a8101184600b461881cd28362eec11984290c7a2bbc5758c2d275630a40b787d70aba34bc61383eb019d05be0e68055184600b4618941b177608cc22992410d7e04245f88eb9067e0b2498c4101984600b461881cd28362eec119863d08a6019c5778aeb111e1f3c69786bf01e7309c0b78bf081db457c0e6409381e6309c0e6941b1776024c3a680ed0eae30d43ae842d0e72308c0168c31046618f4229806715de2bac0808bf109161bc47d0859d031e070c6178e190b460f949d64101984600b46188233085218f40e686bf1fe21f5c7b6855d0d4a1aa43318c2f184a167c0e840f3a8362eec049874d01da1d5c61a8739184600b461882330c7a2bbc57585bd1f8230bc5f886a5057d03b6a0d8bbb15de2bac01a8031184e3f045f8409398561ce46048355012602be611802d186208cc21281cd08a601bc3ea8ecb23f21584234846b08560f9461382cd07ee30ba049c0350062081c6134085846618f477e8f6d111e0014769913121f900b60e6832f0c8230940168c09010a09345dd942d04960abc92186b101da0c7c6138c2b0e7230b461a8563268902160328093184202145dd4093984630840d981cd065e3094114802d037a1904217866d02ea066c04980af032a30aa042c02d181207341978c250e721d7c6158355084e15443ea8cd11d9615848fc402d839a114c32080f306d606f4270832f085e))))) (q (q (q (ReplayFast.packedGroup 6 0x64404290eb032202141798bf9002230440078c71014a006c86d8ea110de042c00e8c7518de129406840a58322021422983d6810b00446088c75001e31c40038c7703222bfc57e8bc308520394042801b20ea03cc5fc8f9b0292162c05240e584663132042c01118222f0c086817b18ea10a40078c7109ce001c63b819108a63134042826b243e3ed40468c6d00a2296c1d484410552163411e85d0802331d40c88453189a18f40728e4d05e638d4a0d812d18ba2fe461d919d002a3b5c1298591002103966268c75000e31dc0c88aff15fa2f0c07d80850036039483a40fb846610a431e8105001e31c40038c770322114c57f8afd04d60b7490f808d1fb631b41c891dd01aa0aac61d8c73174a07c401981b30b4a31bc0e292830ffd03ce1c98814815f114c7cf400f800e31dc0c88aff15fa003c63c8751010645f400d8085815e3172007c00f18ea2bf457f8191000e31dc7d58c6f084a05ac04584530e7e02141359127019e023400d82f5189a059c1c880d50c7a30441548c730522089c3528f72810b003c63a8c5d0d52021400d8097178610c4a0d8b950af5036e116863d091a4082042c19102d6001c63b808b001e31d42298aff15fa06040af91350af245d41c58c6f002a055c979873f189a51e40f680851785003e003841718ed001e0038065001e2f0c0798c5d0322036c078d46d016d036e217819108a6064c00b8c7109c6109c0798c5d0cf2019c63c85070d461d944ec84d71899003e5e1842f01e6317491b80b6800f064c00b80f318ba31d4003800f18e2036c5e1805d047205d404b801b01e2223c3e78a0b200631e45fc8399283d03c60c98017084a18ec0798c5d0322217c9418c6d20d6425412982c681b7064c00b8007001e31c4271844718ea10940798c5d0cf20644a0d8c3b189a4a7407d830e801f064422980db178610c493988af001e119206dc193002e31d421280f318ba1a7431d86790322114c02e80db1c32066c60884e5030e006c98191df208e094c6368763088605f496b40db81e631742bc80da800f31d40798c5d032203c4003810118e1001e2308193002e10940798c5d0d3a111c27180070b16304400d817517864414a0d8c4d025a2fe461d811911f20c3a0bac58b02e903c60c9801718ea10940798c5d03220654638844709c6001c60880f102a6006c2b280af1822064c00b80f318ba10c4882941b189a04b45fc8c3b023223cc187410580c63132078c3e501e6317434e863b0322114c0468eb90112094c63680491fee175400840078326005c27183e5084a06442298061000e0524044810500230fdc639400781e201840c9801709c6111c212863b01e631740088bc304720a8c7fd87cf247e000c00390428023111c0c98017084a18ec0798c5d28360bcc61d8bf9006e044c8228ffb00220ea43ff8c6d0a520fbc639419581e631d433c819108a6066c6088195033a2f0a0cdcfe302ce444c1ba808d195a09ca0cac0f318ba08e402e819102d6064c00b842515fe2bf427281870036057c8ef8cad18da0e2c9ab81ab0f9e04d48018bf88327064c5e18195033a31c20cac19103262f0c0798c5d2836313461d80c522be31e20c9c42d032205d42c290e6830f03cc071417581e602dc62e416f84721f44448923f234e04248a141018af2006c0079273015d03ce33c819108a62bfc57e82dd01e605ac08092c718ea05bc1c68b57269a408c639801b0bd631b42ea8699151e064c559416f832203cc0ba934d02dd05d60c880f315fa408a0b7cc6d08860ea40c8867901e604040b68c1100c231e49638c750c76006c13c8fab002d05b67f190d9222504062b880f382de16240b6816f01e6064422982dd020231c433c80df18f2119c1fb8c6d0cf20494639416f8322114c080846882db0404a1d8190820b0644024805506390406080858b085e31d420e8c71085a005c271843117860174223863b02020414636935710de05f443e816d18f209dc2528395237105b62178c75083a31c4216801709c610c45e1805d088e18ec080810518da05f444e88510322114c16e867928220f945bf8c730bd6175434c83d51c262aca082c19120d63ae48f482530292313460882a30b750406638842d002e10bc63a84311786107400d811b0aca04040828c6d26ea313463982330d32031c61d823d14dd0416080842d002e31c400d856508622f0c08d84e300ba10bc63a8409083a111c0c8867908a605f49ab887d10de07fc02d8c790e720e5c3dc876320ae4e5c2a58c1102924c3a080c42d002e10c45e1801b18e2138c02e842f18ea10740798c6d26ae21bc0ff80d081e731c4223801b032215848358eb904a6052462680630c7e4a1420e8431085e10b42308bc318ea005c8e5823309c6128c915911910fa004459f400f801e15f400b400f8ae2003a071c09718b9033e0b6933a801f304427280cf1786109c00d810d00c215846388447029a025c62e858918f209dc43e88710fee07fc0078c75085e09148ae40cf8ae231c4608801b019e03462c48c78819f10c4053925317f102de04b801a815f025c5e14093812e01de01e8198803700b421781cd08a611a403b802d085e0084616801b186607342298067250a16241fb8c29186a141c61792e50bd64f7c9804077839a00b4038c42f1d7900b6618801b18662ba4576802d07ca) (ReplayFast.packedGroup 6 0xc44649403f993e30149828d4b0532006a01ece35002100e6914802c806f004421b8011001e001c01c843108a600dc01e83e5245e051461c919d1896005485f9124807b4a9c0084037801e00e401b82f317ed00de01e800f00723184003906110962064008800f0072114c2188007245e30e42d48037002a4e6c76b403d8862004422993ee807300e40088007232a01642298db32402393436c824300363a6400e801508da02241298149007a0f94758403d8fea2fcc8928bf48073001c0088431001e48bc01c8c37189616a47da8015006d00e62188011001e48bc01c8c391f6a090c90940398862004422f85a9006e005476b825315c2449201bc43124a6003c03a807328f2090c0a2812d003631845fb8185181d0046007803d05420a0403f843101ee3a940a083e5046206cc0088007084216a4892871f1d85004603f84310641003e007857d25a2003c00890eb00fe299409b4011801e10ec008922d0276006c7678007025e007401f8075044e093476e803700720a848bc8146807343ac007403798ae05045fa84210b464e4c01c83c10c72210c0f38ea121b6314a008c037001e43ac0e9400f80ca00dc035941b188a30fc008800f1db60fcc136927d034e089c8ed8c410b3e187c6244011806e506c61f8c450022006c218925317e6046423d803901a6311c9dd8c4915c20822069c039003630fc08c80d3188638ac35a81f927ae30f2069c3f716fe47246248c410e7e129427886ac80d710c401b806a802310c401b801100d748bc0e9401180221dfc2188133006e48a4949800707ee48bc6228bf3187a310c01c944f186d00462c5877f00ae00dc0358077049a0384a368cd11e9630fc6208007188e4cbc20f8010806f00dc06d90eb01a5036e01b843b01b603b403f84510f9103b606d92a7006d036e06d8007084200ec1f28ec710964e1c032827b07ee06ec2e582130a46315206dcecf006f00dc06d8e3503f5036e01b806519160fcc1fb8007191200ec21080b918a100de032803701da001c20f80db07ca0fdc64c906518ad03b601b83f301b738d4069403781da006c218827b0272494c0a79011280a0424096801d0b7e061c93f8237006e316c13686a92886314a01bc4e5084a18f406d8c07190a00dc1d49367106209b42208c96830f053c0d3813882ff18f411b855d26ce4aa401b8c00829f04e42128237000e00ec2d4817f07ca3b1c425855d26ce40ac0a78c5a82ff38d409cc07f084a10c40329253028e00dc09c800f27da050405c81368273109423d84dd028103b6032923101da04e41508147084a29ac0a0800708f6137209cd231086201942298f4b02fe300c60d8a6b0272001c80c81490fea3bcc848417f9e96114c918947914d604e400a800720323b5c2d4814904a605fc7af8c1f2052301a0bfc5a9046e1aa4815817f11262fd442381a881db10c40328c8b03f601642298a6b118651e40038c8f18a2005435480ed1dad06062648a0682fb0f9490340bb884a0fe405d866282af015c04b8020822b10bc7c740e981d204362b893f881d3083c1f68d0480af4b1402b40b3a3c2083a02bc17d021a0a0467d810d0166015c0cc913d04da055c1508239106a03a442687d9036103a609b85a31ffe051a02bc43100ad02ce0868259021a02cc9188199030208e40ab811504da064401a923f0fa6211c0748cfb026e168c16692e91ae20f941c2820e8303043415040b3821a0a84086814702ae1094272826d021a044c007847b007233ec09b85a307860cf442588431092157475087eb1d964324059417da46e4b14086842b086206640afc2a1019a003a0abc15f02ad05d601a800e82bf10b491b414b83c2008c216844f09d2063c0a581a082af07ec086c157260615e40af810d0bf648da086c10d02be11741b1942682af09ec5109022821b0434204857921cd04360af855f0af2008c9df410b81fa05443b2828a820b104416e917504d6192432387750bd21a42080c42f0add01fe03f80d28127024c14040dd812e2f32069c03d0541007612c801d01a638d45dc40d3803a040400383a704b2114c0bd8ae50846025c6079207183601f406e8c1908ce11ac2168c1501a6304c8f68b57183e305c99784a5088221bc8848c0c81a7015475c91cb22a2034c16b40dd84b217bc22c821a803b041460a83e50202001c1f683f7003a16242b88461182e43dc5f780dd1836042c1798bb882170404003807d15cd037660b8c1f1832304c12c845300ce433c5dc8097181e0b7419785eb0d02307200ec3f718320fb46098101000e041460a841f003a303c04b8bb90216306c668824d183a0374605410b87ee306400e8c0f012e2ee421883ed18260f949788c1d081a303200ec3e50202001c12c93f9183601f400e8bb8820b0d4c12c410188560964229817b020201541f58eb922a2483c1f841018216303c0808c1b020a307c354825907e64a6413692a717de305c60a811909c6025c39f85871771042e60981011836041460f842b04b20fcc1368ea5254e27fc60b8c1d182a2ee402e806c8203040412c41058b1244ac12c410188a650a207dc09718c50396062814081c7316c9728c5481a3312c1178c38814b313c1178c3c810b114c9714011989230f42758c36800f0644007842f000e50ec00d4007801e01945e1800718ee064419780e2801f)) (q (ReplayFast.packedGroup 6 0x2eda03ac42f0ce618e4337859f25b20fb41fb83e504f601940348d4b01861c54003805908fe212c421846911064fc42c48151161e325c6488c7d052e1e9c34f84431fcd01a6038801b085e1904228807f223e428433486b3064603bc0fd80070b3e01a400e8185028e04fc8538401076501ce00880b700e3015c0388b5f02a101c60c6842f007e01c4a1d81d280e315b4039875b00e250fc003805700b23ccc05280a904f62d7c03a40a980e20044298839522723d642c58368814b01c45af80fc80e7092c039866e8147003c5e7832d177d01d600880fd05160cb40a040738b72092c038842f0d620164a1d805701fa042c09b828b0ac61a7c2c5838280e310bc01f875528da163c0e9824b25b211a201fc071007e01cc062828b00e201d400380a50152016400780410bde0bdc1f28d0502a2111c271807700ba07ac20f83a704f61c54217811b0aca2dfc699810b02020914370915d092e21f40a385470146121c23a40c5a5de01c2054c0a500e24c9402040a588224a44038407580e201d4208862080eb01c40208245207101ce038806b00e609141b9407380fe01ac03885ef001e136417b407180e2136c039807100ea0044078807300ca01d40358059084e06ec1098011026e054414581f30d42138c223892b015101d603881bb00ea1d5412283970d6216ca03ac58927f101ce0388065085e06ec007819917962f1c229807f0eaa01cc5e48075048a129c1cb8d6905ba354432282150632403203ac00f033201fc5e78447177e18fc0318011080e48e45e2881b280a09540034073801e01c40cc8453022901c60388073001e04340cc4073801e01c45e58bd1033201fc5e7869f08a601945e3842f03762f2427187650ac601cc1228ebd05ba0f945df92ed0c7e094c7f58521113e012402a88531ff22f12039c00f00e22f445e4819900fe2f3c062801080e3034403880fd1a96054403980e5002101ce03880fd01a2352c33c810b026e1a7c2178245200a038453b4071821a01940688017084e01d40088073057219e403881bb0426114c21780670a0e316c6298c550eca07cc531407588a6034433c842f00ce141c0328017084e00cc75e82dd07ca2d7c00d811b250a0fcc2f58007014a01bc18380750f9e4fc462a40a5837608bc05280e318a503460dd80d10022034c00d8057287e2d7c14582450d620d9c3a140d381a20044019806501a607ec07e828b048a109c08d86b10e72036c43c87d900de0386117814081b715a408d84271f2a47e40a881a30039034e032842f00fe3af402c8c9b07ca046c62c822f060e0fcc00340d18066019413d823500d60a2c02c8c9b084e01cc03787d3108e02dc145842f287e001c2d3930b08fd01ce08d8073003503160628bbe80cb299c3af818d00ca091496c8ba481530c3c0a0409381c6313a03fc32f00d501d62178ebd07ca0c1c6a58c9080e7114c03581090546054c8bf808d06c6007c9b580fe80e301c464e86a1194501c635186ab193501ae020801100e2019c2288641085e003c9428ea719a24eec1f283f30ae215f42c582b1000e006c89f809700d501c60088077012e33442c5801a80d7092c10040658126006a020c3f7001e01040388198808300dc01fccfb003500f60338453031d00de04b80118502114c2178011007a00dc9368c5c807b068c9234037801e2f0401a803d006e318421380111896318c01f801b023601046348fa50ad61f3c4378bf700de41047c380d08083318c2b2800f1782046c2718035076e0a04229842f0c82334475383e521ee4d045fb824b02524a4426783ed2776084c18682c118c900fe008828108a62be457d812302a645fc0468363003e01440aa838b04e606940d584d11d4d00f614083a707523174a028c5e806f0a3c008c28108a610bc0088007006e31849f7875f085e0a040078bc1007a1904358930d0cda089c00d859f0b9e0c1201ec03d06662fda01ecc690502114c1058c6b001e2f04607806715f63fc401e801b014e052c631403d8ebe114c1058067085e015c2c280af027a141c0c0906e806f00440038c0f0502114c0078bc10546139401b8bf708f600f43fa832b1c1a05242b0818901b202341b18cd12762006a01ec28108a605f201bc011000e00dc00d8357050200dc00d946d18d6015c6318563181e13940078bc105460044003803508a60b2c23b93b72522034461c830718c900de60784e5001e2f041518011000e108c01a8c4b0502114c217817b08ce0f9401b8c6321ea4a441f6847718ca317c01e8cd1277613440b0403d98960a04634812120fe012495a4037801e2f0421183a70502114c02e811518d6105c634863f25220fb46328c5f0d3e1754221907f223a2144129938d259d00466078c4b0502003c5e0943f280a006c2e7801118c202a40078bc1084e317c1d4943f003609b46318041029a05640e48c68802350fc00d828100ce114c57c8afb04161d7c02083c518d631a45fb80a718c60a749fb400f801e00dc008806518cd00460328011006e46546454011a40236cc0088453086200dc4ff8007007a3c040328c451806315c64c803f0b4e3ffa01fc0370022210c4248ea127e21fac7658c9300ae00849398481003900f64ff801108a610c4780800709fa00f41f292011b6600442298431006e00fc1978c451806326423485710f0e) (q (ReplayFast.packedGroup 6 0xc0a8929907e63f7c95e814703a6137c11d8f9a809b0134003406b809a01b4003404d806e04dc007819928560db201bc00302a2003c0cc804d006e07ec95e801b00d616f445181d3028e08ec0198117247e1f3c75090db003a01b6277813106f901ae026803703f63a14026803703f64af400d800f033201ac2e781170256051a035c007074e013401b81fb257a003c0cc80030016087400d815101fa159c007819908520a2c085863b088e1a6c03584ef0262284482b8d23020501ae00d800f0332017400e84df09ce1aba026c5ef001e0f941fa82f6806f000c0a880370036159400781990236002c026800702ea47b407e873f00b701040a0404d801e066401b801b0236000c0a885bd03a608ec019923f0faa3b2c02d84a50e7203f41cb85891ee900de007819900ba000c0a8800b02be10ac1fa8b591d4a5044107828b00da03f2001c011000600dc145800f0332002c1368007016a0f94026406984da001a026c0570042003c0cc91f503f6046c119803524821f5c0da855d141603f201bc03704da013201bcfab006d01962d08324806f113c16e80cf02d6003c56d8ad705ea00dc5e8857700ca20e47f183370605019602b8021089e003c56d8ad7006e2f442bb846b21ce10ac0088063000e0f940b582dd071a000c02c8425179e033c17a801d09ca0194129912523ba2ef2032c00f08da41ac1558049178a08348968bca807b018413c40378006016401e93c7006d00f60078bcb04da1cfc3bd8425001e000c5e780570042001c0fa88951d960a442b8816d177100de3bd800700ae0084005800f0ae22d5c31985a31795000e02b8021089e003c01e803704d6022c0678fab011a032c008814902ce15c400e8469000601945e34037801e066401b842b009b001c03e83e514e9010631e823324821f5c3ea855d1d9602ea01bc00f033209b401b91c8807b00f407e8577001e066400588bb08d610ac1f28182807b015c010844f001e09ac045921f1f6a032c0468011002a05240b3801d00821394212804d17a22c7411988c7180e019475e846907ca1534940807d007a18541e7800680cb113c205842b0d2a001c2a992d100f9013620c88b0808309ac0658fab160e020c64740038c7a015c010800f021e1094148887710de21e42ae8ea10fb247fc001924115ae03248ee80d5177a2f2c2d2865a806f0f9403e8006802300dc00891f718a100de627801118a205040078bbf0016315c5c1857d18aa44aca158006802305042298af715ea003c5df800b18ae00dc008826b243e02346278149008203d49e38227000e05d491f807d0f9e0f9442e8ea508d6102c2b085710d2a314c3b182fe8083002c62b8141001e2efc01b8011243e313c62a942b164a001a01fc45304d6023490f806700ae033414480070856230c1c081050d2900de0a08af715ea003c5df800b02360a8c08e802d010e2fd2008c00f177e004461b80330016315c11d8c590852050404d923f18aa1f5c9e3855d000e1b8c015cb7f18b500460058c5718b218ec0078bbf085201740a0845300ce2bdc57a80110056001c21581d5008e069c13683f32256067c62d8c5327463f442b0873f0eca278423b90dc805705040078bbf0016315c03e83e5173e47b49a68e868023003c5df800b18ae16f45bf8fa9000e316c2b88b8900f9002e00780710036002c0208bbf00ca016408d800b001e00dc0158011177e0134003803508a60b742178ebd07ca4fe42b0804118b2352c6298241007e138c9a086431e0216241f685e701250136061802a802301c400d800b0022003c04b8bbe8083002c03f8140807f002c2178141007e1cbc322803c807f352c005814108a6041a01bc1410017002c125802b80e2006c01f800f177a00dc01f81d308a60b742178ebd27f201fc0208c46801710bc01f800b03a6114c03f8c4700564fe475e82dd008315c4780858907da31049d18c431892049461e402b801600fc038801b001e00dc5de400b801e00ac008804100d60134034807317961a8412b863f00ca0164031800f018603a400383a90886175420a83e7083e3fdc88e889d001613842728813108a08945dc906106363a2c5db4073805601ca034c071003600ac035806900210136038801b005601ac008800f1f7201340618006809b00ac008863f00ca01c400d806b00b20104031800f074e107c02684e3088e0cb44188883012e2f2c5e8841509362f12026c071003601340084069801e3ee2026c00f1f7d00ae0328071003610bc03480591a96030c003804d1d7a01dc1458151023600ac39c92d908cd0136032806900b2352c0618007083e0e9c13d871500e2006c031800f07ca0fb403a8739014a18fc02685650ad6391486e8109023611dc0cc8adb176e114c16e8d5101f1013639c807100360fb41fb83e51a9601a402c803f02a22c3c6488c7d052e114c9fc82dd1aa215842c484d109861e9c2f5919b192e094c5ff869f04062ab47fb89e9069211e402686771501029620f8071003610bc0078bcf192a320c08d80350aca138c02d934110de18e4941407587da0f94032806900b2352c0618007083e018c217800f0cde19cc2cf863900ea2f3c64a8c83278a11fa03ac66f0b8210bc339933104f601940348d4b01861c54003805900ea01c400d800f03322b6c5e493f9211e15ac26184b920f2) (ReplayFast.packedGroup 6 0x6464584e3001e2f34150800919324f1c0038423074e01745bf83f719f63ea46508d33003615843b280110c7e15ac3578c03029205340db8c1a806f002c00180191916138c0078bcd0542002464c93c7000e108c0ba8453162e2c54144826b243e03d400d808d1902089c08d85650292110403787cf1e02217420593128033002c00182a100122e0c64c401787e64a9a004c00b00060a8400483531915002600580030542005c6498009269a3202004c00b00060a8422982dd002e324c0b58b17162a033c17a8057001e2f340bb84270bde002442887d1108a09b4003817503ee419c037847f20c23114113859f2692300a004c0030016005c649800f179a109c2f782a104da001c0fb8019193e4b3c0248009221a4c440a48c1b002213948d087fd082500660058003054209b4003845305ba05ac58b8b15019e0bd402b8021001e2f34041826b1f6a3284046801f002a15a40a4816718361fd41ff8c0308ee42b47c98fcf017e0d1497640178bde002c00182a108a6019c29c8017193e09ac90f8fb5011a32040248441017a001c0fb801910a20f642e98fe90d22102c9dd83808033002c001800f179a0a8400b8c9f243e320405e80070bde07dc22083a91f6a014400f845304d60234271842705ba017458b8b15108a2164833906123fa18e46228c0308ee0dac025401789c6003c0058003179a109c15080171902175400c801120fe22740d38d1319410066001800b18ae002c001800f179a17bc00b8c81000e07dc1d484e3084e0a8422982dd162e2c5483f8fa510a2210c967906708fe41848fe8049188a167c601847722a208f48cb82c90031005e22384e3001e002c0018bcd084e0a8422982dd162a015475c906b22a2094c0088fa3000e0e9c7088c4523ba4bdc03c4003801e000c01b804d0082005c90f906b00b2094c008803f17922f2c5e7804f1f46001a027c4470d32138c0318425074e4f442e99420807f013401b8017243e016421280110082000c005803f1936324422384e31f46001c0ba83a7019a163408d801a807f00dc0268017002208cc90f805900063e8c00380cd00fa168c00d83e5023611ac72b8589192a1ccc6514017808201340078017178e0164644806b18f5005e00b8041006e114c0278b1119362c4c135803f00ea310a01fc071001e01040278bcb002e31fc22083a9007e138c21280330b1a0042027c071002e00dc02d807700f6013c6418c47285608ec2d280070e66069c651404f80f6005c02d8077008200dc22982dd04d64bb41138073009d01ee00b805b00ee01c42718425008200dc22982dd0016003c56d8ad7178a2f3c5de83a9088209ac2d292ed044e1ccc5e891490556085418c807b005a163c0088169051901ee01b845305ba0104135800f15b62b5c8a482ab042a0c2c8c88eef011a3ed40288bbd000605ec0b9807b176e0c440d3800680f704a404a4077806e114c16e800f021200fc56d8ad7179e09ac7da808d003e005403b801b0232043c5db8ba9177101de01b8fb5002a007c229826b011a0b74020800f15ae2b6c0a98f6917720e6c08982ab176e4644391403f806e09ec0058a2102360a8c08e802d007e2c6c0438c0480b7005c01b827b001601dc02d8a2102360a8c08e802d019a00fc0038b1b053e301203bc017006e114c0078adb15ae2f3c1358075847a1e9a02dc011046601cc02d800680e701c403e942b0b460f9439991ed190901c600b80410006003c5e48c7d19223254035d42b009f02f40034017808200dc026845305ba000c0078679002e17ac0278bc918fa324414b942b000e01ac64b929917fe188c008406b809a10ac001804119221a640078bc9002e109401b90e70b1e006c08d80c7188208f453982330021013e027805b87e610ac75e8036809f013400b8041000e013c03e822307ca47b40ad404f84f61c5400384470c76010401b84530016003c56c8adb15aa2f2c5e280990baa0f9c2fe80010d0e013c11382530f4e2ef2020cb7f009a00dc9e38007074e09ec38a845305ba000c007804115b62f245e88bc709c6158c02d8bcf0c76111c3b2869b0a42005402a8051178a0fdc67d8fa91a66006c06f89d704f22b045dc80eb176d016e007804d00822f1c5e8873f00062f242718adb006e4f1c00383a708de09ec38a921f01ea2f1400882270882049c2cf85a903a22ef2020c27b009a00dc9e38715000e114c03e83e51d7a102c02d804100b20bac1358051011a035428d4041802218f402d8037009a4f1c003807d07ca11ac2b080cd0036002c0ba805d001e11bc001811b0082490439f87cf192e328c941921f1909016e01b804d278e001c03e83e508d61584066801b001605d4007846f0006005c08d801100ba0e9c02092410e7e1f3c9d48c96809b0d4c01bc03700f601340fd403780b600dc09b80ef03d601ac038828b0d3201d410780730baa07ec2c18ab32432179455886c303aa004a03acfa300d501ce001815109c600dc09b807105161a64223806b001e06640088233041e0ea42ea83590026011c11e821914e501c603580ab00b501b6247800680d7016c00781990016001c97e80b480b7000c0a8800f0332002c07e804d03f61cfc2b1806b000e05d40af801b0236016a035c0fd009a07ec01b8137001e066494c81470c460502026c06b009a096400781990852)))) (q (q (ReplayFast.packedGroup 6 0x111c011801b0ad62efa011c00f0332114c011800900b211dc001858b00b62ee40a9812302e1016e000800f1792138c56d8199083e0e9c030931f013a411420187e70162052439f80d9071e2f42025c0250c7611dc00480590002002c007804b1792111c02d802d033204d400480590002003c5e484e3083e0e9c23b800300922ee403084030e7e08145e8405b8002003c5e4841f074e410443780579f4a2efa025c025004e1a7431d847700120164000800b006a08e401b83771eda0f9439f8c97012e504401640258012016400080030016003c025802517920544027c11b05460124016404b8212002402c80030016003c020804d176e0464089802d00962ee2026c0590082042400182a30b6a012e0a9858b02e101060078199023a051a012c44700120164271802708ee009420f83a70016003c02081eb01de06640e9805d0472046c151910f005a02842cf85a3013e05540ec81368083111c004805909c6009c34e863b083e0e9c0078041177e028c11681d717a2168c22a404988a60bb48bf8153246901060048059083e0e9c23b800b00ba00d408d82a324d600b4421906d077e10249854027801211dc00080030016003c631828115f62f0457c8c6718d2114c31d8447004e01640208049000e0d1c01b8c390212046c90b8043005a02840a98155013e039c0df4049800610ac0008c6309c6003c5e0800b18ce10a402e828124520fcc00d925b0aca21bc42e92832456317a020c0010006318c0058c67001e2f042148281181e0a8c01b800708564a645fb809d219600e201bc4e3088e18ec214805d074e00d412a93a908061f64421806f0cb20f0a013c02707ca000c9538280804f11dc001800b18ce0024634863b0002318c223848f000e009c00d800f178247f442687d9006e124c5fb40378006002c633800f178210a401e8266804f0e9c00780031782002c6338429050200046318e81015e303c1f2931f0dbd002600484770006009c0558007008200dc1408b7f23da0f940c5403788ee002401380ab000e00f4024801b25fa00da024c02308a250ec205808b23da45d488f83e5209e0ddc084839e808302ac003872b0b1200f400582a119164bc48f6840907ca4ca41bb8037054600b48368c02804f002423b8003001611440118027054207ac14080fd047201040fd842d091e299424984910906001c09b81471f42168c38c8ff11ae1010600582a100060a0411c800102a2025c25b851f005a21e43ec81df0b4600fe67d8136804f11440138007085649b2013c009007a009c00d84770002000c2118035006e0f94953803f18c6318408d934324b500fe0048027016d00f6001800b007a315c11c8c4a807b000c00582330456319a01bc00306ee046c08b85cf012e31840958bf6804f008c2288009001645d4971858b011633ec0038175006e41d48a2802702a64ef2013ccfb08a24b8c003800b001205d40138037a66e00da013c027085a002c004845125c605d40038cfb0116162c8ba802308ee000c0079075217a03cc1c9810902f20b54192803d1d3e108c005837700de35c45cf87d70aba00fc0fb8c80807f000c2d1863d18ca32748108c88804f002422892e3000e108c005817519f6022c2c5917500ce008c23b8003001e017c032930b077e21343ec803720ea0924079839302f2009c01ec2270586151201bc00300162c5c5898b0315ee513c57d402788460ddc056810915c642f200cc0030016025c633400988ee0004001800b001e2f345e48bc10012001c0138bc7084a02ac5e884b70d520062013c06d0013003c0018bc100162f3400486a90d4e11545e8401f801e002c5e6842100062f040008bc917a212dc00cc73f10ee157424440098002003c5e48009178e138c0058bcd08420e9c0018bc1033200649448bc508822dfc5e8873f0be50066000800f179200245e384e300162f3421083b7074e000c5e0819908ee2f2c2d1801f00322f44013801b0aca2ac43798f1928422efc28e8bc4804f003c5e38ad715b6066483a821108d603cc0a4815307ca394c5db401f801e16245e88019801e000c5e080011792002c5e6851f045a2efa004c00f00162f342108003178211dc532849317960e942d193b307850006007800300022f040cc8009269a09b45e28007177e007c5e78019004e2f1c010cb831795007e004826d000e1084007800103324d345e2800317822b5c56d844f16ae022c5e585a307ce4324a278f9120ca224c1d28253177a211c046846d077a430400f84771f25006600780010332015c010934d178a0ea413680070ae2000c5e08009179e18ec221802717962dfc5e8816d007a2ee2000c00900060d0400c83f7000100660da80570042000c00880090852015c010800300164724216842b000e05d40ab8c6b18c2046c39f856900de4d143ea801d1d9643cc23d920b17ed000600c80072532000200cc0010012015c010800300324d340ab8c6518be168c1f3830502123e142e7401980ae00840018011812e0a02000c0570042025c00080090852015c010800318ca0a045fb934d022e099c62f87d30faa211c76592e9000e0fcc8fa80ab18c231ac0ed871c80030024001815718ca31a4140934d18be0004034400980ae0084001800b18ce003c06e40038016000c0048c9900222d5c64940118016000c01b8c9f088e) (ReplayFast.packedGroup 6 0x138c99484d307ca1584235401f8042007c1a98024804333ec010401f8042007c00b803d0002047480187d51d9600d462984a5005500d600b801f007a400c3ea8ecb26520f943e7811d08f6008421183a700ba18f401a9411006e49ac2529283190a483465140378002000c631823f192d00d600f8017007a400c3ea8ecb00364a5c01b4021803e005c2118353007a000401a80210036099c3eb87d50aba3b2c01d8c89252e324201dc353002e00f4001804a806b0d4c00b803d18a24acc62a4021803e005c01a842306a600f4001863d007601bc3eb87cf0fa6157475088470042010402a8eb922fe0524022804b8b4643247288c60808b32248178c188043005c211835300ba00049748021191101060018c5f219231fa01dc01f002e00d41a98003001e04747f892171912054ca278eb918f5007e00b803506a600f4001800b17fa2fdc5fa863d003e00ec600944f1da22fec44c80550fb2025c920802d22fe0a8a01dc00317ee005c67d80b6803f000c5fb800b0d4e300400f8cfb0059007e001801f17ed00e631d8af2806f00040018c63003f025c00bc00f002e2f4400f915f178d007e007801717a2007c5db800b179a2efc31e8003178208b45bf81a717961dbc0034029a5c6001a00bc00f003e2edc0058bcd177e18f40018bc1045a018c0008bc9002e2f1c212873f2042223c44a92831d962f147ca80550232044c016917f1771005e00b80af07ca10b4007801f176e002c5e68bbf0c7a000c5e0822d24522e0c00393931795005e007801f176e002c5e68bbf0c7a000c5e0822d00022f2400d80291772029c86d8bcf0ff615745328bcb002e34bc0034029885a002427781311e35007e007800b179a2efc31e8003178208b4031800117922b5c56d845300124a6400383a7084200a45e384e3003e01540298bc508824a0c4478ed520422f2c5e8858911663f5c389840b215a23041b79415179d00a6007800b179a4a640038421074e2efc31e8003178208b4031800117920024216857d00522f3c34e844702864562014c00f02562ee42be800b179a4a640038421177e00a431e8003178200045e48adb14ca2f2c864888f27562f141f6807909561784040401f801e002c5e69299000e10845df863d00062f040318001179200dc5e590c9111e4a0c5e283ed053600040078bc900162f340018bc1177e08b40038bcb0b462f44399873f00c60e9c21090c9111e4ea45e786a7003e13f456b8adb00120cc41dd80b9177a008c98385ab003500de000800f1792138c0058bcd2532001c21083a7177e000c5e083f7006e2f3c051869d088e035c5e891110ba61c4c9f34037801e2efc94c800700022f242718037177a0fdc0058bcd084218f40018bc1045a018c56b8adb001207bc86f8bc52506223c8108bd127063f5c20588c1215900de007800b179a10841d3863d00c6000c5e08001179200ec9aa9387179e20c486f8441178900a6007800b179a18f40318003178200045e48015005e010c0228bbd000e0e9c2109355270e02e45e78bcb21be2f142208a651062138c5e3402788560fd402283c8804b000c0078e16804703cc83a4021a506324200cc00318d218ec215800922660fd461c91b3079208ec2cf8045009a2fdc00c8ce08027002c001801280331a6c0884013804a319a004c0210026009c0058097005a4c34009800b004e0084025800708ee006411c8039012e00b42c291fd1086108c0ba842d004600240008151051618ec34e802927561ce401b40398042009c00c82390096001c211800b02ea004c21680230752002400083e7007205441458137088218ec34e857d0926051c18a825909de05bc44e8b7f02160a4c0a0403987ca00840098039004d0066010804b000e108c0058175002610b423b82a100820efc1f292930032006a020c00b0026124c60182a10042012c0038423109a1f6401e80408097123c00940418042004c00580ad04ce3a040164039815e02da011c021004e02dc011820f261a004a011c013001611340118fa7005900de96082588047008404b80268043004c0078091001e004c249848f000e0e940cc8009179e002c5e680270d6a0082009c00f0046001c009803725322eda01bc00f002600245e7847700b2002c5e68027006e006c0008bc90aca138c21281990046001c08c851110ee21bc441885d07e600e45e283a900ad00e622394210a4a174c12986d4806f003c00981990046021400340138016002402c8013023600b40118007085648a424a80408027009c05b8023000e10ac005801324520a82009c0370046001c21580270c761a7411c9229092a0fcc0a38ce10b3e3f2c67d8012806f002401180070856009c005828b004b025c01c40238012016401384770002002c007841f0046327c64a8bcf006a08e404b802d004a35c403785a30faa326c765826505f50096145800f179e0164001811d05460124602402380120164001800b001e008c5e682a1004a013c007800b00462f3401e800b0046003c5e6802708ee0ddc04b83e5231a00b2012c00b0046002402c8c031abe003c0058bcd0002324c02e841f074e49ac3e7803d2005008e1db800900b2009c23b8001001e18ec34e802500960b541d28023047200dc72b8f6d19221ce439f8c970b12023a011c00f00960e94012863b001201640008bc9176e)) (q (ReplayFast.packedGroup 5 0x7400d811b0142109c01e80670002002c0078fdb0116014c2368197005e010c03782510f9e239404b8c6318963e94634401f814202240469269002a014415a83711f9e06fa00ec4530092421c0a9811f01ce41d2006c005002e00642138013007a0174000800300161c143808b17266e2c3c57d8af70c7a2c0c941888f2042025c58f802d0b1e054c176811f03560ca429f4005802e0064213803d00ba0004001800b05464cbc00e8b17266e2c3c57d8af70c7a2c0c1d4844125061634431888f000a05d440d9021001a10ac3b38b1f11862c6a00ec0190002005c15180130006002c00e8c531896303404b802d026a007c2b1820518b5007e57a800b18ae000c625800118a600640098017007a002400f8c5b0e7e1aa4a2193450b3e3ecc003401f826a163c1cc81ab140606bc0ae8295050a3df44f881e31401007600c80170546004c0048021003e4edc00980170032109c001800b003a319c58a8c450572008c64f401d8016004c00b801d0c7a005c01e8013026a003c001800b04a2239400c842700ba1f5c3e7881925064ea4012936f188e2bc40114025802e00f4007800300160944129906b13fa317a00fc01700320a8c000800b1926009462082fd003e1f5a012c013004200249db4021802e0004001801b001a03ea00fc0010006318c0058c93002e00642138033270e0094003400d8036005c00c82a30026000c005809718ce00343e7801da4824a640ba400d8006002c633863d0032006c00e8017084e00f402e8ea11da64a0c85c8c5f001a4d3c87e401986a601645858b070026000c00780231c2d004e1a98003001e007c003842b002648a470b4013802e004c214801f000e0d4c00080030042013400c8bf717fe2fd460284e3006a0ae45f940198026008401c8353002e013400f8007085600f4004803120061f5c2ae83f3079246cc023859f19c20064374803718b10066009801f000e0d4c00b8453000600641688c68806f15743749363188d00860098017007a00040018021006e047480187d70faa157476584a518c617c46294037802e004c214801f000e00040018bf717fe2fd4271803517e64fb401980b91801008600f8007004202ac603403580022ffc0018bf70856002402385bd237e479c600859f17f600ae35383a908820d62010c01f000e00840558c5a8043007c00380ab00410096000800318c610ac00480b926ce32442cf83f5078d0086009863d002e00f480187cf0fae10a400f80070856017400480010006325c635928307e632141e491b308c6011c2cf817f1891004e00f80070856004c00b401f86a6005c01e80010016007c6498c8b1806) (q (ReplayFast.packedGroup 4 0xb400380fd0d5200440fd842d0b0a45349ec82590e72198444793ab0165004600580050542000c140800701fa0034016863d001e066411c805d085200040a89021111e4a0c956820e800f002c006802d000a0a8431e800f0332000c140823900ba10a40008151001246dc0fd8007028e400c3e79283041e11340148005001e066400582a100060a0411c90030fae157476a803e800f002c006802d0732001400491b703f60044091800102a2138c0078199054210a40018281260e004c0e98251000e05d405c8ec9206204da008c001000a0544271800b005a163c150863d001e06640018281047210a41518011028e004c0038175074e01bc2c687d7088e11042ae828b041e3b541a881368027000c002828100020544007819900160a84004842b25be009c800820f026e167c0154011801e00140cc8259001600b41508003050208e402e842900020544801809d1f361f3c0a49283041e003c002819900160a8400182810472400c3e987e90b1e06b41e880d9079a001a006c005001e000c0088198800b004c0028129002600140508009001a3f3c06082b3003d003600c80170006004c002800d003a006c08d8427007a002c00a802f008611b403782530fae206404b828718cd007e002800908a6004c006801f02ca058c00c80170006) (ReplayFast.packedGroup 0 0x140a0800b000a0a8431e800f0332000c1408239085200040a88009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35427 : (runProg 6 (evenMask 217) (s35427,get4 s35427 0) p35427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h68 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,Z5108,Z1016,Z1016⟩,⟨(R u37 Z1885 37),(R (R Z6760 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2657,Z7477,Z2657,Z2657⟩⟩,⟨⟨(R u8 Z310 8),Z3755,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u8 Z1207 8),(R Z5643 u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2141 u44 44),(R (R Z6853 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2815,Z7765,Z2815,Z2815⟩⟩,⟨⟨Z666,Z4188,Z666,Z666⟩,⟨(R u27 Z1399 27),(R (R Z5994 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2335,Z7056,Z2335,Z2335⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z780,Z4528,Z780,Z780⟩,⟨(R Z1627 u30 30),(R Z6416 u85 85),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u108 Z2474 108),Z7228,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1066,Z5230,Z1066,Z1066⟩,⟨(R u37 Z1911 37),(R (R Z6779 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2681,Z7525,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z437 65),Z3822,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1232,Z5776,Z1232,Z1232⟩,⟨Z2168,(R (R Z6882 u4 4) u68 68),Z2168,Z2168⟩,Z2866⟩,⟨⟨Z699,Z4272,Z699,Z699⟩,⟨(R u94 Z1476 94),Z6034,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2366,Z7091,Z2366,Z2366⟩,(R u57 Z3112 57)⟩,⟨⟨Z819,(R Z4608 u120 120),Z819,Z819⟩,⟨Z1652,Z6658,Z1652,Z1652⟩,⟨Z2544,Z7289,Z2544,Z2544⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z5376,Z1134,Z1134⟩,⟨(R u37 Z1969 37),(R (R Z6801 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2729 101),(R Z7594 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z510,Z3866,Z510,Z510⟩,⟨Z1331,Z5854,Z1331,Z1331⟩,⟨(R u108 Z2259 108),Z6934,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z715,(R Z4356 u120 120),Z715,Z715⟩,⟨(R u94 Z1541 94),(R Z6120 u85 85),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2395,Z7133,Z2395,Z2395⟩,Z3175⟩,⟨⟨Z898,(R Z4680 u120 120),Z898,Z898⟩,⟨Z1735,(R (R Z6719 u4 4) u68 68),Z1735,Z1735⟩,⟨Z2585,Z7358,Z2585,Z2585⟩,Z3319⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3668,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1173,(R Z5413 u120 120),Z1173,Z1173⟩,⟨(R u104 Z2048 104),(R (R Z6823 u4 4) u68 68),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨Z2777,Z7649,Z2777,Z2777⟩⟩,⟨⟨Z592,Z4120,Z592,Z592⟩,⟨(R u91 Z1382 91),(R (R Z5962 u4 4) u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2276,Z6979,Z2276,Z2276⟩,(R u57 Z2955 57)⟩,⟨⟨Z760,Z4436,Z760,Z760⟩,⟨(R u27 Z1564 27),(R Z6298 u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z7197,Z2435,Z2435⟩,Z3205⟩,⟨⟨(R u27 Z954 27),Z4731,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1814,(R (R Z6739 u4 4) u68 68),Z1814,Z1814⟩,⟨Z2632,(R Z7422 u85 85),Z2632,Z2632⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3509,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1028,Z5177,Z1028,Z1028⟩,⟨(R u101 Z1891 101),(R (R Z6764 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2661,Z7483,Z2661,Z2661⟩⟩,⟨⟨(R Z348 u72 72),Z3787,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1211 8),Z5736,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2148,(R (R Z6870 u4 4) u68 68),Z2148,Z2148⟩,⟨Z2830,Z7835,Z2830,Z2830⟩⟩,⟨⟨Z671,Z4212,Z671,Z671⟩,⟨(R u91 Z1421 91),(R (R Z6007 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2343,Z7068,Z2343,Z2343⟩,Z3074⟩,⟨⟨(R u8 Z786 8),Z4544,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u94 Z1634 94),(R Z6442 u85 85),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z7248,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1096,(R Z5294 u120 120),Z1096,Z1096⟩,⟨(R u37 Z1915 37),(R (R Z6784 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2688,Z7554,Z2688,Z2688⟩⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨(R (R Z1251 u72 72) u120 120),Z5796,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2197 108),Z6898,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z2874⟩,⟨⟨(R u94 Z703 94),Z4296,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1528 94),Z6042,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2371,(R Z7097 u85 85),Z2371,Z2371⟩,(R u121 Z3137 121)⟩,⟨⟨Z826,Z4628,Z826,Z826⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6694,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2560,(R Z7307 u85 85),Z2560,Z2560⟩,Z3293⟩⟩,⟨⟨⟨Z88,Z3637,Z88,Z88⟩,⟨(R u94 Z1138 94),(R Z5393 u120 120),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u37 Z1973 37),(R (R Z6805 u4 4) u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2740 101),(R Z7601 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z531 27),Z3880,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1350 94),(R Z5863 u120 120),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2263 108),Z6942,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z724,Z4376,Z724,Z724⟩,⟨(R u94 Z1545 94),Z6158,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2404,Z7159,Z2404,Z2404⟩,Z3192⟩,⟨⟨Z913,Z4692,Z913,Z913⟩,⟨Z1760,(R (R Z6726 u4 4) u68 68),Z1760,Z1760⟩,⟨Z2589,Z7397,Z2589,Z2589⟩,Z3331⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3716,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1183,Z5472,Z1183,Z1183⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R Z6827 u4 4) u68 68),(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨Z2796,Z7658,Z2796,Z2796⟩⟩,⟨⟨(R u108 Z604 108),Z4136,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1387 91),(R (R Z5969 u4 4) u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),Z6998,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z766,(R Z4456 u120 120),Z766,Z766⟩,⟨(R u91 Z1580 91),Z6314,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2451,(R Z7202 u85 85),Z2451,Z2451⟩,Z3240⟩,⟨⟨(R u91 Z977 91),(R Z5047 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R Z6745 u4 4) u68 68),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨Z2644,Z7432,Z2644,Z2644⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1037,(R Z5189 u120 120),Z1037,Z1037⟩,⟨(R u101 Z1896 101),(R (R Z6769 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2665,(R Z7495 u85 85),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z355 8),Z3811,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1216,(R Z5747 u120 120),Z1216,Z1216⟩,⟨(R u108 Z2155 108),(R (R Z6874 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2854 u120 120),Z7849,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z676,Z4244,Z676,Z676⟩,⟨(R u91 Z1425 91),(R (R Z6014 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2351,Z7077,Z2351,Z2351⟩,(R u108 Z3094 108)⟩,⟨⟨(R u8 Z795 8),Z4563,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1643 94),Z6534,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2490 57),Z7255,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3275⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,Z5322,Z1102,Z1102⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z6790 u4 4) u68 68),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R Z2695 u120 120),Z7563,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z481,Z3841,Z481,Z481⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5839 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2205 108),Z6905,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u94 Z707 94),Z4308,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1533 94),Z6078,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2378,(R Z7103 u85 85),Z2378,Z2378⟩,(R u121 Z3144 121)⟩,⟨⟨Z830,Z4644,Z830,Z830⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6710,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2574,(R Z7326 u85 85),Z2574,Z2574⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u85 85),Z5401,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2762,(R Z7622 u85 85),Z2762,Z2762⟩⟩,⟨⟨(R u91 Z554 91),Z4060,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),(R Z5871 u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2267 108),Z6947,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z2946⟩,⟨⟨Z739,Z4400,Z739,Z739⟩,⟨(R u94 Z1549 94),Z6180,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2415,Z7173,Z2415,Z2415⟩,(R u94 Z3197 94)⟩,⟨⟨Z931,Z4708,Z931,Z931⟩,⟨Z1765,(R (R Z6730 u4 4) u68 68),Z1765,Z1765⟩,⟨Z2593,Z7405,Z2593,Z2593⟩,Z3373⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3743,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1195 u85 85),Z5493,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2093 121),(R (R Z6843 u4 4) u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2802 u120 120),Z7737,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨(R u91 Z1391 91),(R (R Z5974 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z7037,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z772,Z4480,Z772,Z772⟩,⟨(R u91 Z1590 91),Z6342,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7213,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3258⟩,⟨⟨Z989,Z5081,Z989,Z989⟩,⟨(R u108 Z1852 108),(R (R Z6749 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2648,Z7449,Z2648,Z2648⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1041 u68 68),(R Z5204 u120 120),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1901 101),(R (R Z6775 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2673,(R Z7500 u85 85),Z2673,Z2673⟩⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u40 40),Z3817,(R (R u8 (R Z378 u4 4) 8) u40 40),(R (R u8 (R Z378 u4 4) 8) u40 40)⟩,⟨(R u8 Z1220 8),Z5751,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2160,(R (R Z6878 u4 4) u68 68),Z2160,Z2160⟩,Z2860⟩,⟨⟨Z684,Z4259,Z684,Z684⟩,⟨(R u91 Z1429 91),(R (R Z6022 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2355,Z7083,Z2355,Z2355⟩,(R u108 Z3098 108)⟩,⟨⟨Z807,Z4588,Z807,Z807⟩,⟨(R u94 Z1648 94),Z6558,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u121 Z2525 121),Z7283,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3279⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R Z5336 u120 120),Z1111,Z1111⟩,⟨(R u101 Z1939 101),(R (R Z6794 u4 4) u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2700,(R Z7572 u85 85),Z2700,Z2700⟩⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5849 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2254 108),Z6917,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u94 Z711 94),Z4332,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1537 94),Z6096,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2382,Z7113,Z2382,Z2382⟩,Z3158⟩,⟨⟨(R Z878 u85 85),Z4664,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1726,(R (R Z6715 u4 4) u68 68),Z1726,Z1726⟩,⟨Z2580,Z7333,Z2580,Z2580⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1158,Z5405,Z1158,Z1158⟩,⟨(R u101 Z1997 101),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2771,(R Z7632 u85 85),Z2771,Z2771⟩⟩,⟨⟨Z565,Z4096,Z565,Z565⟩,⟨(R u91 Z1378 91),(R (R Z5955 u4 4) u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2271 108),(R Z6961 u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z755,Z4412,Z755,Z755⟩,⟨Z1553,Z6226,Z1553,Z1553⟩,⟨Z2431,Z7190,Z2431,Z2431⟩,Z3201⟩,⟨⟨Z935,(R Z4719 u120 120),Z935,Z935⟩,⟨Z1788,(R (R Z6734 u4 4) u68 68),Z1788,Z1788⟩,⟨Z2619,Z7409,Z2619,Z2619⟩,Z3380⟩⟩,⟨⟨⟨Z298,Z3749,Z298,Z298⟩,⟨(R Z1200 u85 85),Z5567,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2134,(R (R Z6847 u4 4) u68 68),Z2134,Z2134⟩,⟨Z2806,Z7761,Z2806,Z2806⟩⟩,⟨⟨Z640,(R Z4175 u120 120),Z640,Z640⟩,⟨(R u27 Z1395 27),(R (R Z5982 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z7041,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z776,Z4512,Z776,Z776⟩,⟨(R u91 Z1597 91),Z6364,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u104 Z2470 104),(R Z7222 u85 85),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3263⟩,⟨⟨(R Z1012 u4 4),Z5088,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1875 37),(R (R Z6754 u4 4) u68 68),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2652,Z7455,Z2652,Z2652⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,Z5141,Z1019,Z1019⟩,⟨(R u37 Z1888 37),(R (R Z6761 u4 4) u68 68),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2658,Z7478,Z2658,Z2658⟩⟩,⟨⟨Z326,Z3756,Z326,Z326⟩,⟨Z1208,(R Z5648 u120 120),Z1208,Z1208⟩,⟨(R u108 Z2144 108),(R (R Z6854 u4 4) u68 68),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2824,Z7766,Z2824,Z2824⟩⟩,⟨⟨Z668,Z4192,Z668,Z668⟩,⟨(R u27 Z1400 27),(R (R Z5996 u4 4) u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2339,Z7063,Z2339,Z2339⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u8 Z782 8),Z4532,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R Z1628 u30 30),(R Z6430 u85 85),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u104 Z2475 104),Z7229,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1067,(R Z5231 u120 120),Z1067,Z1067⟩,⟨(R u37 Z1912 37),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2682,Z7526,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1238,(R Z5779 u120 120),Z1238,Z1238⟩,⟨Z2170,(R (R Z6883 u4 4) u68 68),Z2170,Z2170⟩,Z2868⟩,⟨⟨(R u94 Z700 94),Z4280,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1483 94),Z6036,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2367,Z7092,Z2367,Z2367⟩,(R u57 Z3118 57)⟩,⟨⟨Z822,Z4612,Z822,Z822⟩,⟨Z1657,Z6666,Z1657,Z1657⟩,⟨Z2553,Z7292,Z2553,Z2553⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1135 94),Z5377,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1970 37),(R (R Z6802 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2732 101),(R Z7595 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z511,Z3868,Z511,Z511⟩,⟨(R u94 Z1344 94),(R Z5857 u120 120),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2260 108),Z6936,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u94 Z716 94),Z4360,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1542 94),Z6130,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2398,Z7134,Z2398,Z2398⟩,(R Z3180 u30 30)⟩,⟨⟨Z901,Z4684,Z901,Z901⟩,⟨Z1737,(R (R Z6721 u4 4) u68 68),Z1737,Z1737⟩,⟨Z2586,Z7388,Z2586,Z2586⟩,Z3325⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3670,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1180,(R Z5414 u120 120),Z1180,Z1180⟩,⟨(R (R u104 Z2058 104) u120 120),(R (R Z6824 u4 4) u68 68),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨Z2778,Z7650,Z2778,Z2778⟩⟩,⟨⟨(R u108 Z595 108),Z4128,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1383 91),(R (R Z5964 u4 4) u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2278 37),Z6980,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z761,Z4440,Z761,Z761⟩,⟨(R u27 Z1565 27),(R Z6300 u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,Z7198,Z2438,Z2438⟩,Z3211⟩,⟨⟨(R u91 Z967 91),Z4732,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1817,(R (R Z6742 u4 4) u68 68),Z1817,Z1817⟩,⟨Z2639,Z7424,Z2639,Z2639⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3510,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1030,(R Z5179 u120 120),Z1030,Z1030⟩,⟨(R u101 Z1892 101),(R (R Z6765 u4 4) u68 68),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2662,Z7488,Z2662,Z2662⟩⟩,⟨⟨(R Z349 u72 72),Z3789,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1212,Z5737,Z1212,Z1212⟩,⟨Z2150,(R (R Z6871 u4 4) u68 68),Z2150,Z2150⟩,⟨Z2832,Z7838,Z2832,Z2832⟩⟩,⟨⟨Z672,Z4220,Z672,Z672⟩,⟨(R u91 Z1422 91),(R (R Z6008 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R Z7069 u85 85),Z2345,Z2345⟩,(R Z3076 u44 44)⟩,⟨⟨Z789,Z4548,Z789,Z789⟩,⟨(R u94 Z1635 94),(R Z6444 u85 85),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u108 (R u104 Z2479 104) 108),Z7251,(R u108 (R u104 Z2479 104) 108),(R u108 (R u104 Z2479 104) 108)⟩,Z3272⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,Z5297,Z1098,Z1098⟩,⟨(R u104 (R u101 Z1932 101) 104),(R (R Z6787 u4 4) u68 68),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2689,Z7555,Z2689,Z2689⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5798 u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2198 108),Z6901,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2877⟩,⟨⟨Z704,(R Z4299 u120 120),Z704,Z704⟩,⟨(R u94 Z1529 94),Z6062,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2374,(R Z7098 u85 85),Z2374,Z2374⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z827 u72 72),Z4632,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6696,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2568,Z7308,Z2568,Z2568⟩,Z3294⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1139 94),Z5398,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u37 Z1974 37),(R (R (R Z6806 u4 4) u68 68) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2753,(R Z7618 u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z544 91),Z3881,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1351 94),(R Z5865 u120 120),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2264 108),Z6944,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z2943 121)⟩,⟨⟨Z726,Z4380,Z726,Z726⟩,⟨(R u94 Z1546 94),Z6162,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨Z2406,Z7163,Z2406,Z2406⟩,(R u94 Z3193 94)⟩,⟨⟨Z922,(R Z4696 u120 120),Z922,Z922⟩,⟨Z1761,(R (R Z6727 u4 4) u68 68),Z1761,Z1761⟩,⟨Z2590,(R Z7398 u85 85),Z2590,Z2590⟩,Z3339⟩⟩,⟨⟨⟨Z247,Z3721,Z247,Z247⟩,⟨Z1184,Z5481,Z1184,Z1184⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R Z6828 u4 4) u68 68),(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨Z2797,Z7675,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z607 108),Z4140,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1388 91),(R (R Z5970 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z7025,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z768,Z4460,Z768,Z768⟩,⟨(R u91 Z1584 91),Z6326,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),Z7203,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3245⟩,⟨⟨(R u91 Z979 91),(R Z5053 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 Z1845 104),(R (R Z6746 u4 4) u68 68),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2645,Z7444,Z2645,Z2645⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1038 u68 68),Z5190,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1897 101),(R (R Z6770 u4 4) u68 68),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2666,(R Z7496 u85 85),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z356 8),Z3813,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1217 8),(R Z5748 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u108 Z2156 108),(R (R Z6875 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R Z2855 u120 120)⟩,⟨⟨Z678,Z4248,Z678,Z678⟩,⟨(R u91 Z1426 91),(R (R Z6016 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2352,Z7080,Z2352,Z2352⟩,(R u108 Z3095 108)⟩,⟨⟨(R u8 Z797 8),(R Z4576 u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1644 94),Z6536,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u121 Z2516 121),Z7263,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5323 u120 120),Z1105,Z1105⟩,⟨(R u101 Z1936 101),(R (R Z6791 u4 4) u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2696 u120 120),Z7565,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5843 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2222,Z6907,Z2222,Z2222⟩,(R u121 Z2930 121)⟩,⟨⟨Z708,Z4312,Z708,Z708⟩,⟨(R u94 Z1534 94),Z6082,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2379,(R Z7105 u85 85),Z2379,Z2379⟩,(R u121 Z3149 121)⟩,⟨⟨(R u1 Z836 1),Z4652,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6712,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2577,(R Z7328 u85 85),Z2577,Z2577⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,Z5402,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2764,(R Z7623 u85 85),Z2764,Z2764⟩⟩,⟨⟨(R u91 Z557 91),Z4072,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1364 27),Z5872,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2268 108),Z6949,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z752,Z4404,Z752,Z752⟩,⟨(R u94 Z1550 94),Z6194,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2418,Z7178,Z2418,Z2418⟩,Z3198⟩,⟨⟨Z932,(R Z4712 u120 120),Z932,Z932⟩,⟨Z1773,(R (R Z6731 u4 4) u68 68),Z1773,Z1773⟩,⟨Z2594,Z7406,Z2594,Z2594⟩,Z3375⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3745,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1196 u85 85),(R Z5499 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z6844 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2803 u120 120),Z7739,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z621,Z4163,Z621,Z621⟩,⟨(R u91 Z1392 91),(R (R Z5976 u4 4) u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z7038,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z773,(R Z4500 u120 120),Z773,Z773⟩,⟨(R u91 Z1591 91),Z6346,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2467 108),Z7214,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3259⟩,⟨⟨Z1002,Z5082,Z1002,Z1002⟩,⟨(R u108 (R u104 Z1855 104) 108),(R (R Z6750 u4 4) u68 68),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2649,Z7450,Z2649,Z2649⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1044,Z5214,Z1044,Z1044⟩,⟨(R u101 Z1904 101),(R (R Z6776 u4 4) u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2675,Z7502,Z2675,Z2675⟩⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,⟨(R u8 Z1221 8),Z5752,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2161,(R (R Z6879 u4 4) u68 68),Z2161,Z2161⟩,Z2861⟩,⟨⟨Z686,Z4260,Z686,Z686⟩,⟨Z1447,(R (R Z6024 u4 4) u68 68),Z1447,Z1447⟩,⟨Z2356,Z7085,Z2356,Z2356⟩,Z3100⟩,⟨⟨Z809,Z4592,Z809,Z809⟩,⟨Z1649,Z6562,Z1649,Z1649⟩,⟨(R u121 Z2529 121),Z7285,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3280⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5338,Z1114,Z1114⟩,⟨(R u101 Z1940 101),(R (R Z6796 u4 4) u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2703 37),(R Z7575 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,⟨Z1307,Z5850,Z1307,Z1307⟩,⟨(R u108 Z2255 108),Z6920,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z712,Z4336,Z712,Z712⟩,⟨(R u94 Z1538 94),Z6098,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2388,Z7116,Z2388,Z2388⟩,Z3161⟩,⟨⟨Z883,Z4668,Z883,Z883⟩,⟨Z1727,(R (R Z6716 u4 4) u68 68),Z1727,Z1727⟩,⟨Z2582,Z7334,Z2582,Z2582⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3663,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1164,(R Z5408 u120 120),Z1164,Z1164⟩,⟨(R u101 Z1998 101),(R (R (R Z6817 u4 4) u68 68) u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2774,Z7643,Z2774,Z2774⟩⟩,⟨⟨(R Z588 u44 44),(R Z4108 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),(R (R Z5956 u4 4) u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2272 108),(R Z6967 u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 Z2951 57)⟩,⟨⟨Z757,Z4416,Z757,Z757⟩,⟨(R u27 Z1554 27),Z6254,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2432,Z7192,Z2432,Z2432⟩,(R u94 Z3202 94)⟩,⟨⟨Z936,(R Z4720 u120 120),Z936,Z936⟩,⟨Z1791,(R (R (R Z6735 u4 4) u68 68) u85 85),Z1791,Z1791⟩,⟨Z2621,Z7410,Z2621,Z2621⟩,Z3382⟩⟩,⟨⟨⟨Z300,Z3750,Z300,Z300⟩,⟨Z1201,(R Z5568 u120 120),Z1201,Z1201⟩,⟨Z2135,(R (R Z6850 u4 4) u68 68),Z2135,Z2135⟩,⟨Z2807,Z7762,Z2807,Z2807⟩⟩,⟨⟨Z643,(R Z4176 u120 120),Z643,Z643⟩,⟨(R u27 Z1396 27),(R (R Z5984 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z7049,Z2325,Z2325⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z777,Z4516,Z777,Z777⟩,⟨(R u91 Z1598 91),(R Z6410 u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2471,(R Z7223 u85 85),Z2471,Z2471⟩,Z3264⟩,⟨⟨(R Z1013 u4 4),Z5092,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1876 37),(R (R Z6755 u4 4) u68 68),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2653,Z7460,Z2653,Z2653⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1022,(R Z5174 u120 120),Z1022,Z1022⟩,⟨(R u101 Z1889 101),(R (R Z6762 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2659,Z7480,Z2659,Z2659⟩⟩,⟨⟨Z343,Z3757,Z343,Z343⟩,⟨(R u8 Z1209 8),(R Z5734 u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2145 108),(R (R Z6855 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2827,Z7767,Z2827,Z2827⟩⟩,⟨⟨Z669,Z4204,Z669,Z669⟩,⟨(R u27 Z1402 27),(R (R Z6005 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,Z7064,Z2341,Z2341⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z784,Z4536,Z784,Z784⟩,⟨(R Z1630 u30 30),(R Z6434 u85 85),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u104 Z2476 104),Z7232,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3269⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1068,Z5234,Z1068,Z1068⟩,⟨(R u37 Z1913 37),(R (R Z6781 u4 4) u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2683,Z7528,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z450 65),Z3824,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1248 u72 72),(R Z5783 u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2193 u44 44),Z6885,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z2870⟩,⟨⟨Z701,Z4288,Z701,Z701⟩,⟨(R Z1499 u85 85),Z6038,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2368,Z7094,Z2368,Z2368⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z824 u72 72),Z4616,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1659,Z6676,Z1659,Z1659⟩,⟨Z2554,(R Z7294 u85 85),Z2554,Z2554⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 Z1136 94),(R Z5378 u120 120),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1971 37),(R (R Z6803 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2734 101),(R Z7599 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z518 27),Z3874,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1345 94),(R Z5858 u120 120),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2261 108),Z6937,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u94 Z717 94),Z4364,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1543 94),Z6132,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2401,Z7135,Z2401,Z2401⟩,(R Z3181 u30 30)⟩,⟨⟨Z906,Z4688,Z906,Z906⟩,⟨Z1752,(R (R Z6722 u4 4) u68 68),Z1752,Z1752⟩,⟨Z2587,Z7390,Z2587,Z2587⟩,Z3326⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3713,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1181,(R Z5460 u120 120),Z1181,Z1181⟩,⟨(R u104 (R Z2059 u72 72) 104),(R (R Z6825 u4 4) u68 68),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨Z2779,Z7651,Z2779,Z2779⟩⟩,⟨⟨(R u108 Z598 108),Z4131,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1384 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2285 37),Z6995,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z764,Z4444,Z764,Z764⟩,⟨(R u27 Z1566 27),Z6304,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2439,Z7200,Z2439,Z2439⟩,Z3219⟩,⟨⟨(R u91 Z971 91),Z5041,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,(R (R Z6743 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2641,Z7428,Z2641,Z2641⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3512,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1033,Z5180,Z1033,Z1033⟩,⟨(R u101 Z1894 101),(R (R (R Z6766 u4 4) u68 68) u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2663,(R Z7489 u85 85),Z2663,Z2663⟩⟩,⟨⟨(R Z350 u72 72),Z3799,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1213 8),(R Z5739 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2152,(R (R Z6872 u4 4) u68 68),Z2152,Z2152⟩,⟨Z2850,Z7839,Z2850,Z2850⟩⟩,⟨⟨Z673,Z4232,Z673,Z673⟩,⟨(R u91 Z1423 91),(R (R Z6010 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,Z7070,Z2348,Z2348⟩,(R Z3077 u44 44)⟩,⟨⟨(R u8 Z791 8),Z4552,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1641,Z6454,Z1641,Z1641⟩,⟨(R u108 Z2480 108),Z7253,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3273⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1099,(R Z5299 u120 120),Z1099,Z1099⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z6788 u4 4) u68 68),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2693,Z7556,Z2693,Z2693⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5807 u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2201 108),Z6902,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z2881⟩,⟨⟨(R u94 Z705 94),(R Z4300 u120 120),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1530 94),Z6064,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2376,(R Z7101 u85 85),Z2376,Z2376⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z828 u72 72),(R Z4636 u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6698,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2571,Z7318,Z2571,Z2571⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,(R Z5399 u120 120),Z1140,Z1140⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R (R Z6808 u4 4) u68 68) u85 85),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2755,(R Z7619 u85 85),Z2755,Z2755⟩⟩,⟨⟨(R u91 Z548 91),Z3888,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1352 94),(R Z5869 u120 120),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2265 108),Z6945,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2944 121)⟩,⟨⟨Z728,Z4384,Z728,Z728⟩,⟨(R u94 Z1547 94),Z6166,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2412,Z7167,Z2412,Z2412⟩,(R u94 Z3194 94)⟩,⟨⟨Z925,Z4700,Z925,Z925⟩,⟨Z1762,(R (R Z6728 u4 4) u68 68),Z1762,Z1762⟩,⟨Z2591,Z7399,Z2591,Z2591⟩,Z3341⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3722,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1193,Z5487,Z1193,Z1193⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R Z6839 u4 4) u68 68),(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨(R Z2800 u120 120),Z7678,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u108 Z610 108),Z4144,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1389 91),(R (R Z5971 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z7032,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z770,Z4464,Z770,Z770⟩,⟨(R u91 Z1585 91),Z6330,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2463 104),Z7205,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3246⟩,⟨⟨(R u91 Z980 91),Z5057,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z6747 u4 4) u68 68),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2646,Z7447,Z2646,Z2646⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u68 68),Z5191,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1898 101),(R (R Z6773 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2667,(R Z7497 u85 85),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z361 8),Z3814,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1218 8),(R Z5749 u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2158 108),(R (R Z6876 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z2856 u120 120)⟩,⟨⟨Z680,Z4252,Z680,Z680⟩,⟨(R u91 Z1427 91),(R (R Z6018 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2353,Z7081,Z2353,Z2353⟩,Z3096⟩,⟨⟨Z804,Z4580,Z804,Z804⟩,⟨(R u94 Z1646 94),Z6554,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2519 121),Z7279,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5326,Z1107,Z1107⟩,⟨(R u101 Z1937 101),(R (R Z6792 u4 4) u68 68),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2698 u120 120),Z7566,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z485,Z3858,Z485,Z485⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5847 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2250 108),Z6911,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u94 Z709 94),Z4320,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1535 94),Z6090,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2380,Z7108,Z2380,Z2380⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z859 65),Z4656,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6713 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2578,(R Z7330 u85 85),Z2578,Z2578⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1151,Z5403,Z1151,Z1151⟩,⟨(R u101 Z1995 101),(R (R (R Z6814 u4 4) u68 68) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2766,(R Z7628 u85 85),Z2766,Z2766⟩⟩,⟨⟨(R u91 Z558 91),Z4080,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1371 27),(R (R Z5953 u4 4) u68 68),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2269 108),Z6956,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z753,(R Z4407 u120 120),Z753,Z753⟩,⟨(R u94 Z1551 94),Z6196,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2429,Z7182,Z2429,Z2429⟩,(R u94 Z3199 94)⟩,⟨⟨Z933,(R Z4716 u120 120),Z933,Z933⟩,⟨Z1786,(R (R Z6732 u4 4) u68 68),Z1786,Z1786⟩,⟨Z2600,Z7407,Z2600,Z2600⟩,Z3376⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3746,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1197 u85 85),(R Z5503 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2112,(R (R Z6845 u4 4) u68 68),Z2112,Z2112⟩,⟨Z2804,Z7755,Z2804,Z2804⟩⟩,⟨⟨Z624,Z4164,Z624,Z624⟩,⟨(R u91 Z1393 91),(R (R (R Z5978 u4 4) u68 68) u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z7039,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z774,Z4504,Z774,Z774⟩,⟨(R u91 Z1592 91),Z6348,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2468 108),(R Z7215 u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3260⟩,⟨⟨Z1004,(R Z5084 u120 120),Z1004,Z1004⟩,⟨(R u104 Z1856 104),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2650,Z7451,Z2650,Z2650⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1060,Z5215,Z1060,Z1060⟩,⟨Z1905,(R (R Z6777 u4 4) u68 68),Z1905,Z1905⟩,⟨Z2676,Z7506,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z411 1),Z3820,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1228,Z5774,Z1228,Z1228⟩,⟨Z2162,(R (R Z6880 u4 4) u68 68),Z2162,Z2162⟩,Z2863⟩,⟨⟨Z689,Z4264,Z689,Z689⟩,⟨(R Z1469 u30 30),(R (R Z6026 u4 4) u68 68),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2358,Z7089,Z2358,Z2358⟩,Z3105⟩,⟨⟨Z810,Z4596,Z810,Z810⟩,⟨Z1650,Z6564,Z1650,Z1650⟩,⟨Z2537,Z7286,Z2537,Z2537⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1132 94),(R Z5359 u120 120),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1941 101),(R (R Z6797 u4 4) u68 68),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 Z2710 37),(R Z7576 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z508,Z3862,Z508,Z508⟩,⟨(R Z1329 u30 30),Z5851,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2256 108),Z6922,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u94 Z713 94),Z4344,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1539 94),Z6110,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2389,Z7128,Z2389,Z2389⟩,Z3166⟩,⟨⟨Z894,Z4672,Z894,Z894⟩,⟨Z1733,(R (R Z6717 u4 4) u68 68),Z1733,Z1733⟩,⟨Z2583,Z7340,Z2583,Z2583⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3665,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1169,Z5409,Z1169,Z1169⟩,⟨(R u101 Z1999 101),(R (R Z6819 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2775,Z7646,Z2775,Z2775⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4112,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1380 91),(R (R Z5958 u4 4) u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2274 108),(R Z6968 u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u57 Z2952 57)⟩,⟨⟨Z758,Z4420,Z758,Z758⟩,⟨(R u27 Z1558 27),Z6256,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2433,Z7193,Z2433,Z2433⟩,(R u94 Z3203 94)⟩,⟨⟨(R u27 Z941 27),Z4724,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1812,(R (R Z6736 u4 4) u68 68),Z1812,Z1812⟩,⟨Z2626,(R Z7418 u85 85),Z2626,Z2626⟩,Z3384⟩⟩,⟨⟨⟨(R u8 Z306 8),Z3752,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1202,Z5571,Z1202,Z1202⟩,⟨(R Z2138 u44 44),(R (R Z6851 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2811,Z7763,Z2811,Z2811⟩⟩,⟨⟨Z647,Z4180,Z647,Z647⟩,⟨(R u27 Z1397 27),(R (R Z5990 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,Z7054,Z2329,Z2329⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z778,Z4520,Z778,Z778⟩,⟨Z1606,(R Z6412 u85 85),Z1606,Z1606⟩,⟨(R u108 (R u104 Z2472 104) 108),(R Z7225 u85 85),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3265⟩,⟨⟨(R Z1014 u4 4),(R Z5098 u120 120),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1882 37),(R (R Z6758 u4 4) u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2654,Z7474,Z2654,Z2654⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3508,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1026,Z5176,Z1026,Z1026⟩,⟨(R u101 Z1890 101),(R (R Z6763 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2660,Z7482,Z2660,Z2660⟩⟩,⟨⟨(R Z347 u72 72),Z3763,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1210,Z5735,Z1210,Z1210⟩,⟨(R u108 Z2147 108),(R (R Z6869 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2829,Z7793,Z2829,Z2829⟩⟩,⟨⟨Z670,Z4208,Z670,Z670⟩,⟨(R u27 Z1403 27),(R (R Z6006 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2342,Z7067,Z2342,Z2342⟩,Z3052⟩,⟨⟨(R u8 Z785 8),(R Z4540 u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1632 u30 30),(R Z6436 u85 85),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2477,Z7235,Z2477,Z2477⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z5293,Z1095,Z1095⟩,⟨(R u37 Z1914 37),(R (R Z6783 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2687,Z7529,Z2687,Z2687⟩⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5784 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2194 u44 44),Z6889,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z2872⟩,⟨⟨Z702,Z4292,Z702,Z702⟩,⟨(R u94 Z1527 94),Z6040,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2369,(R Z7095 u85 85),Z2369,Z2369⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z825 u72 72),Z4620,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6690,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2557,Z7301,Z2557,Z2557⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1137,Z5379,Z1137,Z1137⟩,⟨(R u37 Z1972 37),(R (R Z6804 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2738 101),(R Z7600 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3875,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1347,(R Z5859 u120 120),Z1347,Z1347⟩,⟨(R u108 Z2262 108),Z6940,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z719,Z4368,Z719,Z719⟩,⟨(R u94 Z1544 94),Z6150,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2403,Z7141,Z2403,Z2403⟩,(R u94 Z3188 94)⟩,⟨⟨Z908,Z4691,Z908,Z908⟩,⟨Z1759,(R (R Z6725 u4 4) u68 68),Z1759,Z1759⟩,⟨Z2588,Z7391,Z2588,Z2588⟩,Z3327⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3715,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1182,(R Z5469 u120 120),Z1182,Z1182⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R Z6826 u4 4) u68 68),(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨Z2784,Z7654,Z2784,Z2784⟩⟩,⟨⟨Z603,Z4132,Z603,Z603⟩,⟨(R u91 Z1385 91),(R (R Z5968 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),Z6997,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z765,Z4448,Z765,Z765⟩,⟨(R u27 Z1571 27),Z6310,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2445,Z7201,Z2445,Z2445⟩,Z3233⟩,⟨⟨(R u91 Z973 91),(R Z5043 u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1821,(R (R Z6744 u4 4) u68 68),Z1821,Z1821⟩,⟨Z2642,Z7431,Z2642,Z2642⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3515,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1036 u68 68),(R Z5187 u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1895 101),(R (R Z6767 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2664,(R Z7491 u85 85),Z2664,Z2664⟩⟩,⟨⟨Z352,Z3810,Z352,Z352⟩,⟨(R u8 Z1215 8),(R Z5743 u120 120),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2154 108),(R (R Z6873 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2853 u120 120),Z7845,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z675,(R Z4240 u120 120),Z675,Z675⟩,⟨(R u91 Z1424 91),(R (R Z6012 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2350,Z7072,Z2350,Z2350⟩,(R u108 Z3092 108)⟩,⟨⟨(R u8 Z794 8),Z4556,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1642,Z6456,Z1642,Z1642⟩,⟨(R u104 Z2481 104),Z7254,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3274⟩⟩,⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨Z1101,(R Z5309 u120 120),Z1101,Z1101⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6789 u4 4) u68 68),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R Z2694 u120 120),Z7562,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5834 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2203 108),(R Z6904 u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z2884 u40 40)⟩,⟨⟨Z706,Z4304,Z706,Z706⟩,⟨(R u94 Z1531 94),Z6066,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2377,(R Z7102 u85 85),Z2377,Z2377⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z829 u72 72),Z4640,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6700,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2573,(R Z7323 u85 85),Z2573,Z2573⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1141 94),Z5400,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2760,(R Z7621 u85 85),Z2760,Z2760⟩⟩,⟨⟨(R u91 Z550 91),Z4052,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1357,(R Z5870 u120 120),Z1357,Z1357⟩,⟨(R u108 Z2266 108),(R Z6946 u85 85),(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z733,Z4388,Z733,Z733⟩,⟨(R u94 Z1548 94),Z6178,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2414,Z7168,Z2414,Z2414⟩,Z3195⟩,⟨⟨Z930,Z4704,Z930,Z930⟩,⟨Z1763,(R (R Z6729 u4 4) u68 68),Z1763,Z1763⟩,⟨Z2592,Z7401,Z2592,Z2592⟩,Z3372⟩⟩,⟨⟨⟨Z272,Z3742,Z272,Z272⟩,⟨Z1194,(R Z5490 u120 120),Z1194,Z1194⟩,⟨(R u57 Z2067 57),(R (R Z6842 u4 4) u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2801 u120 120),Z7683,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z4148,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1390 91),(R (R Z5972 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),Z7034,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z771,Z4468,Z771,Z771⟩,⟨(R u91 Z1586 91),Z6338,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2465,Z7212,Z2465,Z2465⟩,Z3257⟩,⟨⟨Z985,Z5066,Z985,Z985⟩,⟨(R u104 Z1850 104),(R (R Z6748 u4 4) u68 68),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2647,Z7448,Z2647,Z2647⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u68 68),Z5192,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1899 101),(R (R Z6774 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2670,(R Z7498 u85 85),Z2670,Z2670⟩⟩,⟨⟨(R u8 Z367 8),Z3816,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1219,Z5750,Z1219,Z1219⟩,⟨(R u108 Z2159 108),(R (R Z6877 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z2857 u120 120)⟩,⟨⟨Z682,Z4256,Z682,Z682⟩,⟨(R u91 Z1428 91),(R (R Z6020 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2354,(R Z7082 u85 85),Z2354,Z2354⟩,(R u108 Z3097 108)⟩,⟨⟨Z806,Z4584,Z806,Z806⟩,⟨(R u94 Z1647 94),Z6556,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u121 Z2523 121),Z7280,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3278⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z5333,Z1108,Z1108⟩,⟨(R u101 Z1938 101),(R (R (R Z6793 u4 4) u68 68) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2699 u120 120),(R Z7568 u85 85),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5848 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2252 108),Z6914,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z710,Z4328,Z710,Z710⟩,⟨(R u94 Z1536 94),Z6094,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2381,Z7112,Z2381,Z2381⟩,Z3155⟩,⟨⟨(R u65 Z866 65),(R Z4660 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,(R (R Z6714 u4 4) u68 68),Z1712,Z1712⟩,⟨Z2579,(R Z7331 u85 85),Z2579,Z2579⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3653,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1152,(R Z5404 u120 120),Z1152,Z1152⟩,⟨(R u101 Z1996 101),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2768,(R Z7629 u85 85),Z2768,Z2768⟩⟩,⟨⟨Z560,Z4088,Z560,Z560⟩,⟨(R u27 Z1377 27),(R (R Z5954 u4 4) u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2270 108),(R Z6959 u85 85),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z754,(R Z4408 u120 120),Z754,Z754⟩,⟨(R u94 Z1552 94),Z6218,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2430,Z7188,Z2430,Z2430⟩,(R u94 Z3200 94)⟩,⟨⟨Z934,(R Z4717 u120 120),Z934,Z934⟩,⟨Z1787,(R (R Z6733 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2616,Z7408,Z2616,Z2616⟩,Z3378⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3747,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1198 u85 85),(R Z5505 u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2117,(R (R Z6846 u4 4) u68 68),Z2117,Z2117⟩,⟨(R Z2805 u120 120),Z7759,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z628,Z4172,Z628,Z628⟩,⟨Z1394,(R (R (R Z5980 u4 4) u68 68) u85 85),Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R Z7040 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z775,Z4508,Z775,Z775⟩,⟨(R u91 Z1596 91),Z6362,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u104 Z2469 104),(R Z7217 u85 85),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3262⟩,⟨⟨Z1011,Z5085,Z1011,Z1011⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z6752 u4 4) u68 68),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2651,Z7452,Z2651,Z2651⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1065,Z5221,Z1065,Z1065⟩,⟨(R u37 Z1910 37),(R (R Z6778 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2677,Z7509,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1229,(R Z5775 u120 120),Z1229,Z1229⟩,⟨Z2163,(R (R Z6881 u4 4) u68 68),Z2163,Z2163⟩,Z2864⟩,⟨⟨Z698,Z4268,Z698,Z698⟩,⟨(R Z1470 u30 30),(R (R Z6028 u4 4) u68 68),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2362,Z7090,Z2362,Z2362⟩,(R u57 Z3106 57)⟩,⟨⟨Z813,Z4604,Z813,Z813⟩,⟨Z1651,Z6588,Z1651,Z1651⟩,⟨Z2541,Z7288,Z2541,Z2541⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z5366,Z1133,Z1133⟩,⟨Z1958,(R (R Z6800 u4 4) u68 68),Z1958,Z1958⟩,⟨(R u37 Z2716 37),(R Z7593 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z509,Z3864,Z509,Z509⟩,⟨(R Z1330 u30 30),(R Z5853 u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2257 108),Z6926,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u94 Z714 94),Z4348,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1540 94),(R Z6118 u85 85),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2392,Z7132,Z2392,Z2392⟩,Z3172⟩,⟨⟨Z896,Z4676,Z896,Z896⟩,⟨Z1734,(R (R (R Z6718 u4 4) u68 68) u85 85),Z1734,Z1734⟩,⟨Z2584,Z7357,Z2584,Z2584⟩,Z3317⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3666,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1170,(R Z5412 u120 120),Z1170,Z1170⟩,⟨(R u101 Z2000 101),(R (R Z6820 u4 4) u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2776,Z7648,Z2776,Z2776⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4116,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z5960 u4 4) u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2275 108),Z6972,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z759,Z4428,Z759,Z759⟩,⟨(R u27 Z1559 27),Z6280,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2434,Z7196,Z2434,Z2434⟩,(R u94 Z3204 94)⟩,⟨⟨(R u27 Z945 27),Z4728,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1813,(R (R Z6738 u4 4) u68 68),Z1813,Z1813⟩,⟨Z2627,(R Z7421 u85 85),Z2627,Z2627⟩,Z3385⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3754,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u8 Z1204 8),(R Z5583 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2140 u44 44),(R (R Z6852 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2813,Z7764,Z2813,Z2813⟩⟩,⟨⟨Z665,Z4184,Z665,Z665⟩,⟨(R u27 Z1398 27),(R (R Z5992 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2332,(R Z7055 u85 85),Z2332,Z2332⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u8 Z779 8),Z4524,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1626,(R Z6414 u85 85),Z1626,Z1626⟩,⟨(R u108 Z2473 108),(R Z7226 u85 85),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3266⟩,⟨⟨(R Z1015 u4 4),Z5100,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1883 37),(R (R Z6759 u4 4) u68 68),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2656,Z7475,Z2656,Z2656⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35427 ok35427)
