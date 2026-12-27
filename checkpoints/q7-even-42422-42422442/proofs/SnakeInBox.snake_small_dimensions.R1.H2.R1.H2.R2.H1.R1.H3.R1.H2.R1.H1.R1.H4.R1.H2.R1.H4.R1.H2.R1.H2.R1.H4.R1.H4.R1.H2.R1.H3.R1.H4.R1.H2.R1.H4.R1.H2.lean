import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s36721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 936852081955274794) (lf 57349)) (node (lf 4362477613) (lf 7084261376612771282968) (lf 4362477613) (lf 4362477613)) (node (lf 128107668971721) (lf 7600959372857044434988) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315726417) (lf 1004403883784994864) (lf 7315726417) (lf 7315726417))) (node (node (lf 44533509398543) (lf 95668786282536) (lf 1044939574134423602) (lf 44533509398543)) (node (lf 104465954168982) (lf 7600896311467144855576) (lf 104465954168982) (lf 104465954168982)) (node (lf 44535523123217) (lf 8265096203806836424750) (lf 44535523123217) (lf 44535523123217)) (node (lf 17249034477) (lf 7674701293364533772296) (lf 17249034477) (lf 17249034477))) (node (node (lf 1548437) (lf 136352327729216) (lf 9003083094431732973676) (lf 1548437)) (node (lf 35738221977645) (lf 837756396002246686) (lf 35738221977645) (lf 35738221977645)) (node (lf 5973385289) (lf 7527172402059630149686) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 7010591491709087449108) (lf 3375377) (lf 3375377))) (node (node (lf 127555698237576) (lf 6862972500923845558288) (lf 127555698237576) (lf 127555698237576)) (node (lf 70922862583865) (lf 954855485616848936) (lf 70922862583865) (lf 70922862583865)) (node (lf 7315726437) (lf 8265060189303468556360) (lf 7315726437) (lf 7315726437)) (node (lf 3473729) (lf 1062953972912341028) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134925950981) (lf 3473791) (lf 828759092217921584) (lf 40134925950981)) (node (lf 7084346957107568115856) (lf 7822176175558769311768) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1679437) (lf 9371900847131911159852) (lf 1679437) (lf 1679437)) (node (lf 66528306159701) (lf 1153049056546455635) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 936845489248256136) (lf 113261241024556) (lf 9445579743632896262200) (lf 936845489248256136)) (node (lf 66524279136281) (lf 9150485864056349065240) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709085573321) (lf 900822184887795764) (lf 123709085573321) (lf 123709085573321)) (node (lf 115457138711704186634747998) (lf 1044913185855193102) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 4362330129) (lf 684626311687372816) (lf 4362330129) (lf 4362330129)) (node (lf 35738356211759) (lf 7084387480700872769566) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711885001) (lf 7527136375461634375738) (lf 16711885001) (lf 16711885001)) (node (lf 3522847) (lf 103358119854116) (lf 3522847) (lf 3522847))) (node (node (lf 59926672416805) (lf 1116971880478572560) (lf 59926672416805) (lf 59926672416805)) (node (lf 141300197728433) (lf 7822284270745919422504) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121032805) (lf 9371954907919625748556) (lf 8121032805) (lf 8121032805)) (node (lf 3440973) (lf 140746078634022) (lf 3440973) (lf 3440973)))) (node (node (node (lf 900812294652559497) (lf 123154966773776) (lf 7010609521500759752752) (lf 900812294652559497)) (node (lf 64325255864371) (lf 6715398552731947221016) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027432133) (lf 7527091332868290822190) (lf 14027432133) (lf 14027432133)) (node (lf 139654621749430) (lf 846751500763185160) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 3691192343) (lf 12214255668) (lf 8560145037491505184828) (lf 3691192343)) (node (lf 136901614297257) (lf 9372062965723380514840) (lf 136901614297257) (lf 136901614297257)) (node (lf 64327135043605) (lf 954873077803057204) (lf 64327135043605) (lf 64327135043605)) (node (lf 8658083961) (lf 9445579720543152078862) (lf 8658083961) (lf 8658083961))) (node (node (lf 10773348927599370608644) (lf 6862900443329807499280) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115691405487) (lf 7822320294045380313118) (lf 106115691405487) (lf 106115691405487)) (node (lf 1728667) (lf 9371864826031473524794) (lf 1728667) (lf 1728667)) (node (lf 3195179) (lf 828759092217905188) (lf 3195179) (lf 3195179))) (node (node (lf 61026049810471) (lf 9371783738148436525072) (lf 61026049810471) (lf 61026049810471)) (node (lf 116561924391109) (lf 9371954888128416448552) (lf 116561924391109) (lf 116561924391109)) (node (lf 7315742797) (lf 116008006533134) (lf 7315742797) (lf 7315742797)) (node (lf 3408215) (lf 1044938474622779430) (lf 3408215) (lf 3408215)))) (node (node (node (lf 81605370723245044590043146) (lf 139648178307096) (lf 9445795912016963928112) (lf 81605370723245044590043146)) (node (lf 64324987297813) (lf 954846689523826712) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858267791) (lf 8265006131814288850990) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905641238745) (lf 9445525674049088651272) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 101715094446217) (lf 123157516910646) (lf 9003074060844199149628) (lf 101715094446217)) (node (lf 34638576115755) (lf 7527046288075924013086) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038938879508502) (lf 1117015860944044084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17249018049) (lf 81367216242708) (lf 17249018049) (lf 17249018049))) (node (node (lf 57727112241161) (lf 7822176171160722800656) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551833775) (lf 9150359772062875484200) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 7600977398250670227520) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 140746078699556) (lf 3408183) (lf 3408183))) (node (node (lf 130853696299150) (lf 9150503874056812068880) (lf 130853696299150) (lf 130853696299150)) (node (lf 40136939708425) (lf 1116987273641361452) (lf 40136939708425) (lf 40136939708425)) (node (lf 17047609550) (lf 116011093688358) (lf 17047609550) (lf 17047609550)) (node (lf 3309923) (lf 1098975073886666794) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 9518817189505810874372) (lf 3424633) (lf 1098981670956531754) (lf 9518817189505810874372)) (node (lf 4362477585) (lf 7822131139562495524888) (lf 4362477585) (lf 4362477585)) (node (lf 7969930299079227113608) (lf 9371846803936382615596) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8657903697) (lf 1044951123838697520) (lf 8657903697) (lf 8657903697))) (node (node (lf 5436219409) (lf 105564391079976) (lf 1153035862406725682) (lf 5436219409)) (node (lf 1107989974287310998) (lf 9371783742546483036184) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53331750395977) (lf 9371954891426951331886) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846266557) (lf 8560226073697495678984) (lf 16846266557) (lf 16846266557))) (node (node (lf 4228112399) (lf 139651667968076) (lf 4228112399) (lf 4228112399)) (node (lf 12953559227) (lf 927828389891833886) (lf 12953559227) (lf 12953559227)) (node (lf 8120967257) (lf 9371846809433940754486) (lf 8120967257) (lf 8120967257)) (node (lf 3277077) (lf 7010609506107596963860) (lf 3277077) (lf 3277077))) (node (node (lf 10994520702001000833034) (lf 7822203192758487072784) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 4362575921) (lf 6863008542915004121128) (lf 4362575921) (lf 4362575921)) (node (lf 7315693637) (lf 9150512912042392404040) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 1153035862406725668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 86871082516496) (lf 1044931877552930864) (lf 40134926082057)) (node (lf 864788446912512144) (lf 6420241640352802766872) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 100344827939109294114947140) (lf 819750793317351470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528305913909) (lf 7674485120582419595272) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 139649520484396) (lf 9002866893062316474424) (lf 1220629)) (node (lf 31339638497305) (lf 8265060162915189489688) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709085556881) (lf 1008908577555300404) (lf 123709085556881) (lf 123709085556881)) (node (lf 115457101795695841518534718) (lf 8560081961807954444302) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509764625) (lf 7379382255796850196496) (lf 6509764625) (lf 6509764625)) (node (lf 69823350956063) (lf 7822257243650597011486) (lf 69823350956063) (lf 69823350956063)) (node (lf 761931) (lf 9150449853951027707962) (lf 761931) (lf 761931)) (node (lf 3227941) (lf 96760244813860) (lf 3227941) (lf 3227941))) (node (node (lf 130304812916909) (lf 7527091316375616405520) (lf 130304812916909) (lf 130304812916909)) (node (lf 1153027620231151800) (lf 7527172394363048755240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500509225) (lf 9371900865823608832078) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359055) (lf 1044931877552914470) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1679533) (lf 86871619387416) (lf 8707709976285125509168) (lf 1679533)) (node (lf 29140480991253) (lf 7527055291976643887128) (lf 29140480991253) (lf 29140480991253)) (node (lf 1695823) (lf 9150404811357684154414) (lf 1695823) (lf 1695823)) (node (lf 70926621024313) (lf 1152996279987781640) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282224791) (lf 13422362676) (lf 7674728343549600366652) (lf 12282224791)) (node (lf 136902151184537) (lf 6862945487022662680606) (lf 136902151184537) (lf 136902151184537)) (node (lf 102762974708232082422267924) (lf 927853678659469364) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8658083905) (lf 9445777878926756741134) (lf 8658083905) (lf 8658083905))) (node (node (lf 10847144907794660253702) (lf 7600770206279531741200) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 106115691372703) (lf 8265060166213724373022) (lf 106115691372703) (lf 106115691372703)) (node (lf 1126021966727823514) (lf 8265096210403906191418) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3359023) (lf 1044931877552914468) (lf 3359023) (lf 3359023))) (node (node (lf 34637770711055) (lf 7822284257551779889168) (lf 34637770711055) (lf 34637770711055)) (node (lf 14228750533) (lf 6862972516317008347180) (lf 14228750533) (lf 14228750533)) (node (lf 15906480301) (lf 950356288330924052) (lf 15906480301) (lf 15906480301)) (node (lf 3391835) (lf 1044939574134423590) (lf 3391835) (lf 3391835)))) (node (node (node (lf 113811198713999) (lf 10603626526) (lf 1062950674377408562) (lf 113811198713999)) (node (lf 1499191) (lf 6863008534118911098904) (lf 1499191) (lf 1499191)) (node (lf 131405532684431) (lf 7600959373956556062766) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445854497302812360920) (lf 6936804508817045258248) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972861642219094152) (lf 109963645616186) (lf 7674728344649111994430) (lf 972861642219094152)) (node (lf 94905178124558541550665754) (lf 9150359766565317345310) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 7527109351664846848054) (lf 2023641) (lf 2023641)) (node (lf 3227907) (lf 792714901633499156) (lf 3227907) (lf 3227907))) (node (node (lf 31338833158153) (lf 6420241635954756255760) (lf 31338833158153) (lf 31338833158153)) (node (lf 9371810785588751548590) (lf 7084333443002902364200) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 141302345441489) (lf 9371864829330008408128) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522871) (lf 1062950674377408548) (lf 3522871) (lf 3522871))) (node (node (lf 26941189365801) (lf 9371873810140984098832) (lf 26941189365801) (lf 26941189365801)) (node (lf 57729259970569) (lf 7527091331768779194412) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017433774) (lf 116010825220138) (lf 139654017433774) (lf 139654017433774)) (node (lf 3391851) (lf 104457765797930) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 4630683653) (lf 3539321) (lf 1071961172301299754) (lf 4630683653)) (node (lf 97318524526737) (lf 6420223625954293252120) (lf 97318524526737) (lf 97318524526737)) (node (lf 8560262142083443753096) (lf 9150503889449974857772) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577380159482921549904) (lf 950363987328352312) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 14026940559) (lf 95669054717996) (lf 1153051255569743922) (lf 14026940559)) (node (lf 31339772813353) (lf 7822284261949826400280) (lf 31339772813353) (lf 31339772813353)) (node (lf 5436448785) (lf 900819985864507444) (lf 5436448785) (lf 5436448785)) (node (lf 16443613373) (lf 9445669789237164769288) (lf 16443613373) (lf 16443613373))) (node (node (lf 999886538786652302) (lf 1144030862041055299) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559213) (lf 1144001175226843166) (lf 12953559213) (lf 12953559213)) (node (lf 8120901657) (lf 7822347328837284118582) (lf 8120901657) (lf 8120901657)) (node (lf 3424537) (lf 8560145015501272629268) (lf 3424537) (lf 3424537))) (node (node (lf 1417261) (lf 819734300642934800) (lf 1417261) (lf 1417261)) (node (lf 96718788228421268288241712) (lf 7084387486198430908456) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6778560549) (lf 9371900862525073948744) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 1099008059235991588) (lf 3293511) (lf 3293511)))) (node (node (node (lf 79791760605869319544422404) (lf 95667175669776) (lf 1153018270220435504) (lf 79791760605869319544422404)) (node (lf 32439284424723) (lf 7379472332187444281368) (lf 32439284424723) (lf 32439284424723)) (node (lf 12249124504285802504260) (lf 918829986595897390) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16645005524) (lf 792708304429416456) (lf 16645005524) (lf 16645005524))) (node (node (lf 46732801155093) (lf 105564793733166) (lf 9445669815625443835960) (lf 46732801155093)) (node (lf 66524816023593) (lf 8265069170114444247064) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008921229322190992) (lf 918839882200645684) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140204578824383) (lf 6936804512115580141582) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 29140078370853) (lf 8264825971336519286800) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576082975) (lf 7379562407478526738462) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007691) (lf 7822320309438543102010) (lf 1007691) (lf 1007691)) (node (lf 3162407) (lf 104457765732388) (lf 3162407) (lf 3162407))) (node (node (lf 26941189349415) (lf 9371765723749927010320) (lf 26941189349415) (lf 26941189349415)) (node (lf 565315) (lf 9371846801737359360040) (lf 565315) (lf 565315)) (node (lf 16644907176) (lf 9150593983432754987092) (lf 16644907176) (lf 16644907176)) (node (lf 3490127) (lf 104457765797926) (lf 3490127) (lf 3490127)))) (node (node (node (lf 25840603766799) (lf 10200973336) (lf 7231979457584931782704) (lf 25840603766799)) (node (lf 33538930286613) (lf 9150368770466037219352) (lf 33538930286613) (lf 33538930286613)) (node (lf 100949364644900102929465414) (lf 7600896323561772761134) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 113643491687329514818043960) (lf 936823494652805128) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1677893641) (lf 14227767348) (lf 8560226102284798001212) (lf 1677893641)) (node (lf 1116998273120780440) (lf 8264898036627138740254) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1098997070630109332) (lf 1144026463994478644) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926620958785) (lf 828743699055018004) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 26940786663461) (lf 6420223621556246741008) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117023) (lf 9150512888952648220702) (lf 140200686117023) (lf 140200686117023)) (node (lf 794719) (lf 9371954898024021098554) (lf 794719) (lf 794719)) (node (lf 3162419) (lf 101158828261412) (lf 3162419) (lf 3162419))) (node (node (lf 91277957943850287122169870) (lf 7527172381168909221904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 4899528711) (lf 7822203208151649861676) (lf 4899528711) (lf 4899528711)) (node (lf 7449960527) (lf 14160314404) (lf 7449960527) (lf 7449960527)) (node (lf 3408225) (lf 96760379080746) (lf 3408225) (lf 3408225)))) (node (node (node (lf 113261375783055) (lf 109961766567966) (lf 855787287454646322) (lf 113261375783055)) (node (lf 30239992635415) (lf 7600878297068635340824) (lf 30239992635415) (lf 30239992635415)) (node (lf 8781650092566125265038) (lf 9371846805035894243374) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9445854496202495295672) (lf 8707691939896383438856) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 123157785346106) (lf 9445804926912800079934) (lf 1269787)) (node (lf 137451705696443) (lf 6862972508620426952734) (lf 137451705696443) (lf 137451705696443)) (node (lf 1728663) (lf 9371783759039157452854) (lf 1728663) (lf 1728663)) (node (lf 3326211) (lf 8707655917696434176020) (lf 3326211) (lf 3326211))) (node (node (lf 89464347826477860678582280) (lf 7379472327789397770256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9371806279240076607646) (lf 9150368779262130241576) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140752589668560) (lf 8265096213702441074752) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440955) (lf 855787287454646308) (lf 3440955) (lf 3440955))) (node (node (lf 26941189333009) (lf 9371954874934276915216) (lf 26941189333009) (lf 26941189333009)) (node (lf 99135754527527676485861384) (lf 9371765739143089799212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976881) (lf 116012436029482) (lf 7449976881) (lf 7449976881)) (node (lf 3342701) (lf 134148203626538) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 2617368583) (lf 3359103) (lf 1153049056546455594) (lf 2617368583)) (node (lf 106114751766697) (lf 7084306412609045069848) (lf 106114751766697) (lf 106114751766697)) (node (lf 5167996939) (lf 9150512896649229615148) (lf 5167996939) (lf 5167996939)) (node (lf 13577380159482652917808) (lf 1153024867290570812) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 11879456905) (lf 837764093187670060) (lf 8560136028093227171896) (lf 11879456905)) (node (lf 35737953558553) (lf 7527172385566955733016) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510223377) (lf 1008906378532012084) (lf 6510223377) (lf 6510223377)) (node (lf 137455329968316) (lf 846754799298052110) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 8191210140077751713934) (lf 5829855753602429288464) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244535) (lf 7822239229252087496734) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 9150593966940080570422) (lf 14564368537) (lf 14564368537)) (node (lf 3359007) (lf 2818883620) (lf 3359007) (lf 3359007))) (node (node (lf 33538124898341) (lf 918813493921480720) (lf 33538124898341) (lf 33538124898341)) (node (lf 106115691389105) (lf 8264979106917989695528) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798631) (lf 9150512914241415659596) (lf 7986798631) (lf 7986798631)) (node (lf 3424585) (lf 96760244813862) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261243017) (lf 105562780467216) (lf 8560118009296671146032) (lf 110512261243017)) (node (lf 11289920815357093109778) (lf 8264916047727113371672) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130305886871749) (lf 1116988373152989230) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523800631) (lf 1071931485487136776) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295441557) (lf 116559910174766) (lf 9445795916415010439224) (lf 14295441557)) (node (lf 106115288719529) (lf 9150539907251877609496) (lf 106115288719529) (lf 106115288719529)) (node (lf 696403) (lf 1116998268757737524) (lf 696403) (lf 696403)) (node (lf 9445881521099197104318) (lf 7674692289463813898254) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773132750418941878276) (lf 6346391609265000529936) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 69823216672815) (lf 8265006123018195828766) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056415) (lf 7600977394952135344186) (lf 2056415) (lf 2056415)) (node (lf 3309863) (lf 130849266024484) (lf 3309863) (lf 3309863))) (node (node (lf 26941189316623) (lf 7600896307069098344464) (lf 26941189316623) (lf 26941189316623)) (node (lf 97926681079912863791333380) (lf 8265069178910537269288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960491) (lf 14160748586) (lf 7449960491) (lf 7449960491)) (node (lf 3473749) (lf 855785088431357990) (lf 3473749) (lf 3473749)))) (node (node (node (lf 43432789794823) (lf 112160387203096) (lf 9002947953457562779696) (lf 43432789794823)) (node (lf 64325255864341) (lf 864774695634239512) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644899552838074382) (lf 9371783754641110941742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 136905775554745) (lf 6936768480020026228744) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5973155865) (lf 102266795671606) (lf 8707908141265799938108) (lf 5973155865)) (node (lf 34638710399027) (lf 774706000816341022) (lf 34638710399027) (lf 34638710399027)) (node (lf 729111) (lf 1144027563506122804) (lf 729111) (lf 729111)) (node (lf 17249067201) (lf 1098959680723779604) (lf 17249067201) (lf 17249067201))) (node (node (lf 26940786663433) (lf 7084306408210998558736) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015911243935) (lf 9371900839435329765406) (lf 105015911243935) (lf 105015911243935)) (node (lf 1843423) (lf 7822320312737077985344) (lf 1843423) (lf 1843423)) (node (lf 3391797) (lf 127550328553508) (lf 3391797) (lf 3391797))) (node (node (lf 131403519221903) (lf 9150485859658302554128) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893181639) (lf 900814488306352172) (lf 13893181639) (lf 13893181639)) (node (lf 8523735087) (lf 122608163455012) (lf 8523735087) (lf 8523735087)) (node (lf 3514795) (lf 882802288551657514) (lf 3514795) (lf 3514795)))) (node (node (node (lf 26939175854089) (lf 123155906297886) (lf 1071960072789655602) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 9371765728147973521432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750412365) (lf 7822347324439237607470) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089211) (lf 8560136001704948105224) (lf 2089211) (lf 2089211))) (node (node (lf 12550660251) (lf 112163071557696) (lf 9003074065242245660740) (lf 12550660251)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 7822284278442500816950) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 855765297222008852) (lf 3547567) (lf 3547567))) (node (node (lf 128105521160329) (lf 9150359758868735950864) (lf 128105521160329) (lf 128105521160329)) (node (lf 4362592317) (lf 864783491727261736) (lf 4362592317) (lf 4362592317)) (node (lf 942181) (lf 9371954901322555981888) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1062952873400696868) (lf 3350935) (lf 3350935))) (node (node (lf 3288719377) (lf 6420178589958019465240) (lf 3288719377) (lf 3288719377)) (node (lf 128107132035269) (lf 8264979109117012951084) (lf 128107132035269) (lf 128107132035269)) (node (lf 8657952849) (lf 134154579509290) (lf 8657952849) (lf 8657952849)) (node (lf 3441009) (lf 1062950674377408554) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 1044938474622779434) (lf 548869)) (node (lf 3288702993) (lf 7379409281792660979736) (lf 3288702993) (lf 3288702993)) (node (lf 128107132035209) (lf 7822320301741961707564) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726385) (lf 950362887279837232) (lf 7315726385) (lf 7315726385))) (node (node (lf 3288473609) (lf 11274715176) (lf 1062953972912341042) (lf 3288473609)) (node (lf 135252682408119) (lf 7822257240352062128152) (lf 135252682408119) (lf 135252682408119)) (node (lf 6510223439) (lf 9150539919346505515054) (lf 6510223439) (lf 6510223439)) (node (lf 17249034429) (lf 8707718961494147710984) (lf 17249034429) (lf 17249034429))) (node (node (lf 12617728148) (lf 139650862661696) (lf 9445831973799331790956) (lf 12617728148)) (node (lf 1423172670715232300) (lf 864777994169122846) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 8120901717) (lf 7822320307239519846454) (lf 8120901717) (lf 8120901717)) (node (lf 3457297) (lf 8707691946493453205524) (lf 3457297) (lf 3457297))) (node (node (lf 1044936280432255112) (lf 7084333429808762830864) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 4362592305) (lf 1008898681950601256) (lf 4362592305) (lf 4362592305)) (node (lf 7852597349) (lf 9150503904843137646664) (lf 7852597349) (lf 7852597349)) (node (lf 3506497) (lf 1153025966801928228) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 846773490995839024) (lf 22541666230281)) (node (lf 864788446912544936) (lf 8264898033328603856920) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 44535388921925) (lf 9150593961442522431532) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528306159669) (lf 1153052355081388115) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3422724115) (lf 116559775957036) (lf 7674701319752812838968) (lf 3422724115)) (node (lf 35737953542185) (lf 9371846792941266337816) (lf 35737953542185) (lf 35737953542185)) (node (lf 114912858284177) (lf 918836583665713204) (lf 114912858284177) (lf 114912858284177)) (node (lf 115457138711704186634616894) (lf 1152999578522697742) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509813777) (lf 6715299469142098378768) (lf 6509813777) (lf 6509813777)) (node (lf 35738356211743) (lf 7379535385880762466334) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564270233) (lf 7600923351756606799930) (lf 14564270233) (lf 14564270233)) (node (lf 3293473) (lf 127550328455204) (lf 3293473) (lf 3293473))) (node (node (lf 59927477755949) (lf 1143993478645448720) (lf 59927477755949) (lf 59927477755949)) (node (lf 141300197695665) (lf 8265006128515753967656) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032777) (lf 9372062994310682837068) (lf 8121032777) (lf 8121032777)) (node (lf 3457357) (lf 96760379080742) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2885804043) (lf 1008885487811190800) (lf 7231970450385677025328) (lf 2885804043)) (node (lf 33538661834789) (lf 6862972505321892069400) (lf 33538661834789) (lf 33538661834789)) (node (lf 15906513101) (lf 7600878309163263246382) (lf 15906513101) (lf 15906513101)) (node (lf 2039929) (lf 936823494652772360) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 12482723892) (lf 8707718990081450033212) (lf 3691241495)) (node (lf 136901614297241) (lf 6420223629252828135454) (lf 136901614297241) (lf 136901614297241)) (node (lf 102762974726248130400632900) (lf 1008916274136809524) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70927023808609) (lf 8560145012202737745934) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 30239724216359) (lf 7084261372214724771856) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405471) (lf 8265042151815214858270) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 7822347331036307374138) (lf 2056395) (lf 2056395)) (node (lf 3244331) (lf 846773490995822628) (lf 3244331) (lf 3244331))) (node (node (lf 34637770743823) (lf 7379562399781945344016) (lf 34637770743823) (lf 34637770743823)) (node (lf 116561924391109) (lf 9372062974519473537064) (lf 116561924391109) (lf 116561924391109)) (node (lf 7315693645) (lf 950362884998135822) (lf 7315693645) (lf 7315693645)) (node (lf 3424599) (lf 1062952873400696870) (lf 3424599) (lf 3424599)))) (node (node (node (lf 81605370723245044590043142) (lf 92369580261406) (lf 846777889042399282) (lf 81605370723245044590043142)) (node (lf 93089501971846011145191444) (lf 1008889885857579032) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131405666967695) (lf 9150449847353957941294) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905641238713) (lf 828737101985366024) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119309428007061) (lf 136351656640566) (lf 9445795918614033694780) (lf 119309428007061)) (node (lf 32439015923739) (lf 7600833264370896437278) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777875) (lf 1144037459110920244) (lf 1777875) (lf 1777875)) (node (lf 17248821441) (lf 828743699055067156) (lf 17248821441) (lf 17248821441))) (node (node (lf 31339370061861) (lf 8264898028930557345808) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200551833759) (lf 783718697629237288) (lf 140200551833759) (lf 140200551833759)) (node (lf 8657838173) (lf 7822338327135587500096) (lf 8657838173) (lf 8657838173)) (node (lf 3424567) (lf 846777889042399268) (lf 3424567) (lf 3424567))) (node (node (lf 1071961176731410574) (lf 9371864802941729341456) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 57729259986953) (lf 1144008871808237612) (lf 57729259986953) (lf 57729259986953)) (node (lf 17047609518) (lf 122608163455014) (lf 17047609518) (lf 17047609518)) (node (lf 3342691) (lf 1153018270220419114) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 1153024867290284074) (lf 2483101701)) (node (lf 91880723694654925561987088) (lf 8264852997332330070040) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8560226109437932765320) (lf 7600977387255553949740) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8657903665) (lf 1071972721602969648) (lf 8657903665) (lf 8657903665))) (node (node (lf 10035389090457605750792) (lf 123156577386536) (lf 1062977062656868402) (lf 10035389090457605750792)) (node (lf 135252682399894) (lf 7379562404179991855128) (lf 135252682399894) (lf 135252682399894)) (node (lf 5436448841) (lf 9372062977818008420398) (lf 5436448841) (lf 5436448841)) (node (lf 17248985325) (lf 8707800026287440527368) (lf 17248985325) (lf 17248985325))) (node (node (lf 86441664369572064459407374) (lf 123159127523406) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685107373) (lf 954849988058710046) (lf 12685107373) (lf 12685107373)) (node (lf 6510288921) (lf 8265060179407863906358) (lf 6510288921) (lf 6510288921)) (node (lf 3293461) (lf 8707709960891962720276) (lf 3293461) (lf 3293461))) (node (node (lf 10994736881380318609451) (lf 8264925050528321617936) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 4362543153) (lf 7822239234749645635624) (lf 4362543153) (lf 4362543153)) (node (lf 7315693605) (lf 9371873840927309676616) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 1071984262045827108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79790579942186610048679940) (lf 92368640737296) (lf 1062946276330848304) (lf 79790579942186610048679940)) (node (lf 864788446778294416) (lf 774702702281457688) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12249052440094493458500) (lf 837765192095268910) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13724918087124272316468) (lf 7674512142180183867400) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 46730922074131) (lf 11677368366) (lf 9445615772429915291704) (lf 46730922074131)) (node (lf 66524279119913) (lf 9150503878454858579992) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709085524113) (lf 1116994970222805044) (lf 123709085524113) (lf 123709085524113)) (node (lf 141304358985975) (lf 9445525677347623534606) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 6510092313) (lf 7526956208386795044880) (lf 6510092313) (lf 6510092313)) (node (lf 34638576148527) (lf 8264979101420431556638) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007709) (lf 9371810782835944980538) (lf 1007709) (lf 1007709)) (node (lf 3260709) (lf 3355787300) (lf 3260709) (lf 3260709))) (node (node (lf 15906250925) (lf 7822239221555506102288) (lf 15906250925) (lf 15906250925)) (node (lf 1153027620231151792) (lf 7600959370658021179432) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 108807751456828358694338600) (lf 9150593980134220103758) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408207) (lf 1153018270220419110) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13691617424) (lf 94568200896536) (lf 8781496952580097933360) (lf 13691617424)) (node (lf 64324987412517) (lf 7600842268271616311320) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806791) (lf 9371765740242601426990) (lf 61028331806791) (lf 61028331806791)) (node (lf 113643749955258445950943320) (lf 792708304429465608) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 100066162573463) (lf 109955995164724) (lf 8560172059089269456956) (lf 100066162573463)) (node (lf 136901614182553) (lf 7379454321087469649950) (lf 136901614182553) (lf 136901614182553)) (node (lf 134704470204565) (lf 954875276826345524) (lf 134704470204565) (lf 134704470204565)) (node (lf 70927023611969) (lf 81366679322644) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10847144912192706764806) (lf 8264852992934283558928) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 140200686117047) (lf 9150503881753393463326) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 9150539925943575281722) (lf 6510321749) (lf 6510321749)) (node (lf 3457327) (lf 1062946276330831908) (lf 3457327) (lf 3457327))) (node (node (lf 61027123585063) (lf 8265006115321614434320) (lf 61027123585063) (lf 61027123585063)) (node (lf 1630279) (lf 7379481350381815316524) (lf 1630279) (lf 1630279)) (node (lf 15906472108) (lf 116008409251860) (lf 15906472108) (lf 15906472108)) (node (lf 3490139) (lf 1071984262045827110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 113811198828687) (lf 100066161770526) (lf 1071957873766367282) (lf 113811198828687)) (node (lf 31339772796967) (lf 7084369463003828371480) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125297862) (lf 7822320302841473335342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9445854497302812360888) (lf 7010591485112017682440) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 972878684850667668) (lf 112162668904506) (lf 8560172060188781084734) (lf 972878684850667668)) (node (lf 94905178124558541550600218) (lf 9371720695450234617886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777815) (lf 7822257256844736544822) (lf 1777815) (lf 1777815)) (node (lf 3252619) (lf 6789194534027151147028) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999397) (lf 774698304234946576) (lf 57728185999397) (lf 57728185999397)) (node (lf 9371810785588751548574) (lf 7379481348182792060968) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1153045214564909264) (lf 7822347334334842257472) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277113) (lf 1071957873766367268) (lf 3277113) (lf 3277113))) (node (node (lf 35737416622125) (lf 8265096187314162008080) (lf 35737416622125) (lf 35737416622125)) (node (lf 57729796874249) (lf 7600878308063751618604) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976937) (lf 116011093688362) (lf 7449976937) (lf 7449976937)) (node (lf 3457387) (lf 127550328553514) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 1153025966801928234) (lf 4630814725)) (node (lf 106114751783081) (lf 756688303771942936) (lf 106114751783081) (lf 106114751783081)) (node (lf 1663051) (lf 9371864818334892130348) (lf 1663051) (lf 1663051)) (node (lf 13577380159482921549872) (lf 950373883201585212) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 97316511015049) (lf 11543150636) (lf 1153055653616320562) (lf 97316511015049)) (node (lf 31339772813337) (lf 8265006119719660945432) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510223433) (lf 918834384642424884) (lf 6510223433) (lf 6510223433)) (node (lf 140754267570412) (lf 8781695088973470040072) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 999903581552459926) (lf 136354475212896) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581245) (lf 6863008537417445982238) (lf 1581245) (lf 1581245)) (node (lf 15101272277) (lf 9150512902146787754038) (lf 15101272277) (lf 15101272277)) (node (lf 3473689) (lf 8707718968091217477652) (lf 3473689) (lf 3473689))) (node (node (lf 26941055131685) (lf 837748699420852240) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691421881) (lf 7379535391378320605224) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274567) (lf 9371954905720602493000) (lf 7047274567) (lf 7047274567)) (node (lf 3342663) (lf 1153051255569743908) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92919001391241) (lf 9664102416) (lf 6936804530807277813808) (lf 92919001391241)) (node (lf 11289668611578937106450) (lf 7527046284777389129752) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 114912724082885) (lf 927837185984856110) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 846751500763168776) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 109962840309806) (lf 8707908139066776682552) (lf 10182836929063844724740)) (node (lf 66524816023577) (lf 9150512885654113337368) (lf 66524816023577) (lf 66524816023577)) (node (lf 1008921229322158224) (lf 927847081589604404) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 140204310388927) (lf 7674674275065304383502) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 24741763391493) (lf 9150269686876188377104) (lf 24741763391493) (lf 24741763391493)) (node (lf 69823216705583) (lf 7527136360068471586846) (lf 69823216705583) (lf 69823216705583)) (node (lf 614427) (lf 8265042167208377647162) (lf 614427) (lf 614427)) (node (lf 3211559) (lf 114354578341924) (lf 3211559) (lf 3211559))) (node (node (lf 26941189349391) (lf 7084387473004291375120) (lf 26941189349391) (lf 26941189349391)) (node (lf 581699) (lf 7600977385056530694184) (lf 581699) (lf 581699)) (node (lf 15638003880) (lf 9371954912317672259668) (lf 15638003880) (lf 15638003880)) (node (lf 3539279) (lf 127550328553510) (lf 3539279) (lf 3539279)))) (node (node (node (lf 43432789811215) (lf 100065759117336) (lf 7674701315354766327856) (lf 43432789811215)) (node (lf 64325524332597) (lf 9371729699350954491928) (lf 64325524332597) (lf 64325524332597)) (node (lf 100948774286038799349235726) (lf 7822257252446690033710) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 113643749955258445145505848) (lf 1152996279987814408) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3825410069) (lf 15033172020) (lf 8707800054874742849596) (lf 3825410069)) (node (lf 1116994424628641944) (lf 9150341752166807830558) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 778329) (lf 954876376337989684) (lf 778329) (lf 778329)) (node (lf 8657838145) (lf 846758097832935444) (lf 8657838145) (lf 8657838145))) (node (node (lf 31338833174565) (lf 756683905725431824) (lf 31338833174565) (lf 31338833174565)) (node (lf 105015911309487) (lf 9371873817837565493278) (lf 105015911309487) (lf 105015911309487)) (node (lf 778319) (lf 9372062984415078187066) (lf 778319) (lf 778319)) (node (lf 3227955) (lf 103358119952420) (lf 3227955) (lf 3227955))) (node (node (lf 91277957943850287122137102) (lf 7600959357463881646096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6912860231) (lf 8264925065921484406828) (lf 6912860231) (lf 6912860231)) (node (lf 8523735143) (lf 116010288283684) (lf 8523735143) (lf 8523735143)) (node (lf 3440993) (lf 828759092217905194) (lf 3440993) (lf 3440993)))) (node (node (node (lf 927837191354318991) (lf 112160789856286) (lf 936852081955274802) (lf 927837191354318991)) (node (lf 65424633258023) (lf 7822239225953552613400) (lf 65424633258023) (lf 65424633258023)) (node (lf 8781650092016033906830) (lf 8265060175009817395246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056315) (lf 8781478916191355863048) (lf 2056315) (lf 2056315))) (node (node (lf 3959676955) (lf 136351925076026) (lf 8707800059272789360708) (lf 3959676955)) (node (lf 1126004373065261210) (lf 7084333437505344225310) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1826967) (lf 7379562420672666271798) (lf 1826967) (lf 1826967)) (node (lf 3350935) (lf 9445525680646158417940) (lf 3350935) (lf 3350935))) (node (node (lf 101716705222793) (lf 7527046280379342618640) (lf 101716705222793) (lf 101716705222793)) (node (lf 1581121) (lf 9371729708147047514152) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 9150539929242110165056) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473723) (lf 882808885621522468) (lf 3473723) (lf 3473723))) (node (node (lf 3288719401) (lf 9372062961325334003728) (lf 3288719401) (lf 3288719401)) (node (lf 114912455614661) (lf 7379535393577343860780) (lf 114912455614661) (lf 114912455614661)) (node (lf 8657952873) (lf 127557509644330) (lf 8657952873) (lf 8657952873)) (node (lf 3285391) (lf 140746078699562) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 4764852231) (lf 3383707) (lf 1099008059235991594) (lf 4764852231)) (node (lf 97318390276241) (lf 7379454317788934766616) (lf 97318390276241) (lf 97318390276241)) (node (lf 7181295691) (lf 9371873825534146887724) (lf 7181295691) (lf 7181295691)) (node (lf 13577380158383141290032) (lf 1153044112770859068) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 14026940553) (lf 105564659515436) (lf 8707709980683172020280) (lf 14026940553)) (node (lf 66524816023607) (lf 7600959361861928157208) (lf 66524816023607) (lf 66524816023607)) (node (lf 114912858317001) (lf 1116992771199516724) (lf 114912858317001) (lf 114912858317001)) (node (lf 140753864851644) (lf 855761998687010830) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 2080579601) (lf 6198790635077291409424) (lf 2080579601) (lf 2080579601)) (node (lf 35738356244527) (lf 8264961087021922041886) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272265) (lf 9371954895824997842998) (lf 15101272265) (lf 15101272265)) (node (lf 3440927) (lf 96760244781092) (lf 3440927) (lf 3440927))) (node (node (lf 59926403964965) (lf 927820693310439440) (lf 59926403964965) (lf 59926403964965)) (node (lf 141300197744825) (lf 9371783751342576058408) (lf 141300197744825) (lf 141300197744825)) (node (lf 6912794663) (lf 8265096220299510841420) (lf 6912794663) (lf 6912794663)) (node (lf 3457353) (lf 3355787302) (lf 3457353) (lf 3457353)))) (node (node (node (lf 92369178460297) (lf 112159850332176) (lf 8707691961886615994416) (lf 92369178460297)) (node (lf 33538930286643) (lf 9150359763266782461976) (lf 33538930286643) (lf 33538930286643)) (node (lf 13758980293) (lf 1144009971319865390) (lf 13758980293) (lf 13758980293)) (node (lf 17114800375) (lf 1152996279987765256) (lf 17114800375) (lf 17114800375))) (node (node (lf 14228324501) (lf 123156980039726) (lf 9445804923614265196600) (lf 14228324501)) (node (lf 106115288719513) (lf 9371900836136794882072) (lf 106115288719513) (lf 106115288719513)) (node (lf 679955) (lf 1144019866924613684) (lf 679955) (lf 679955)) (node (lf 9445881518900173848766) (lf 8560136005003482988558) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10773348927599370633253) (lf 6420178585559972954128) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 69823216672799) (lf 9150449838557864919070) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 7822338323837052616762) (lf 1826971) (lf 1826971)) (node (lf 3326247) (lf 134148203560996) (lf 3326247) (lf 3326247))) (node (node (lf 61026184060967) (lf 7822257235954015617040) (lf 61026184060967) (lf 61026184060967)) (node (lf 97926681115941660810297348) (lf 8265096200508301541416) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181262891) (lf 116007603879944) (lf 7181262891) (lf 7181262891)) (node (lf 3490133) (lf 1153022668266995750) (lf 3490133) (lf 3490133)))) (node (node (node (lf 43433863667727) (lf 123155503644696) (lf 9003056039848619868208) (lf 43433863667727)) (node (lf 33538661720085) (lf 900803493190074392) (lf 33538661720085) (lf 33538661720085)) (node (lf 131405666967755) (lf 7379562416274619760686) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905775456441) (lf 7674638242969750470664) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84628054252196339615170568) (lf 105565330604086) (lf 8781695117560772362300) (lf 84628054252196339615170568)) (node (lf 34638710399019) (lf 6715389548831227346974) (lf 34638710399019) (lf 34638710399019)) (node (lf 974919) (lf 1008922871206674484) (lf 974919) (lf 974919)) (node (lf 141304358969537) (lf 1153002877057531924) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 57727649128487) (lf 7379454313390888255504) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200551866543) (lf 9150593953745941037086) (lf 140200551866543) (lf 140200551866543)) (node (lf 1827023) (lf 8265042170506912530496) (lf 1827023) (lf 1827023)) (node (lf 3424565) (lf 129749620244516) (lf 3424565) (lf 3424565))) (node (node (lf 131404458745999) (lf 9371846788543219826704) (lf 131404458745999) (lf 131404458745999)) (node (lf 13826064583) (lf 918828887084269612) (lf 13826064583) (lf 13826064583)) (node (lf 7449731119) (lf 134154579509284) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 936845484885409834) (lf 3539297) (lf 3539297)))) (node (node (node (lf 44531361898505) (lf 136350046027806) (lf 1098981670956531762) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 7084387477402337886232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436465229) (lf 8265069182209072152622) (lf 5436465229) (lf 5436465229)) (node (lf 2056379) (lf 8707709954294892953608) (lf 2056379) (lf 2056379))) (node (node (lf 1269909) (lf 113262583201856) (lf 9445777915210640457808) (lf 1269909)) (node (lf 35738222026805) (lf 9150368773764572102686) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798002143725928598) (lf 8265006136212335362102) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3293449) (lf 1098959680723894292) (lf 3293449) (lf 3293449))) (node (node (lf 101166882300040) (lf 9371720687753653223440) (lf 101166882300040) (lf 101166882300040)) (node (lf 70922862583869) (lf 900812289283096616) (lf 70922862583869) (lf 70922862583869)) (node (lf 876647) (lf 9372062987713613070400) (lf 876647) (lf 876647)) (node (lf 3375425) (lf 1071960072789655588) (lf 3375425) (lf 3375425))) (node (node (lf 35737416605737) (lf 711652307498156056) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912455598217) (lf 9150422824656682041388) (lf 114912455598217) (lf 114912455598217)) (node (lf 8657952817) (lf 140751649374250) (lf 8657952817) (lf 8657952817)) (node (lf 3457393) (lf 1153022668266995754) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 1062952873400696874) (lf 90119)) (node (lf 4362477609) (lf 7526983234382605828120) (lf 4362477609) (lf 4362477609)) (node (lf 128107668906121) (lf 8265042159511796252716) (lf 128107668906121) (lf 128107668906121)) (node (lf 8657936465) (lf 1004406082808283184) (lf 8657936465) (lf 8657936465))) (node (node (lf 5435957257) (lf 100066832859176) (lf 1153025966801928242) (lf 5435957257)) (node (lf 1107989974287310998) (lf 8264979098121896673304) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53331750412305) (lf 9371900848231422787630) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332141) (lf 7674728314962298044424) (lf 16846332141) (lf 16846332141))) (node (node (lf 1302559) (lf 116561923440716) (lf 9445831974898843418734) (lf 1302559)) (node (lf 106115557187757) (lf 900806791724957726) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973385241) (lf 8265042165009354391606) (lf 5973385241) (lf 5973385241)) (node (lf 3522833) (lf 9002839851673342902292) (lf 3522833) (lf 3522833))) (node (node (lf 1044936280432255112) (lf 7379481334988652527632) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 4362575929) (lf 1116985074618105896) (lf 4362575929) (lf 4362575929)) (node (lf 7047258181) (lf 9371864833728054919240) (lf 7047258181) (lf 7047258181)) (node (lf 3522881) (lf 1062963868517138468) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 855780690384797744) (lf 40133852274697)) (node (lf 797232803100295312) (lf 9150341748868272947224) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 59928551710789) (lf 9371954890327439704108) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528306045013) (lf 6789041405042750504968) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3422740499) (lf 123156845821996) (lf 8560145035292481929272) (lf 3422740499)) (node (lf 35737953542169) (lf 7600977376260437671960) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709085573265) (lf 927843783054671924) (lf 123709085573265) (lf 123709085573265)) (node (lf 115457138711704186097745982) (lf 6789194530728616263694) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6510092319) (lf 6862873421732043227152) (lf 6510092319) (lf 6510092319)) (node (lf 69823350956087) (lf 7527109338470707314718) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711884953) (lf 7822284280641524072506) (lf 16711884953) (lf 16711884953)) (node (lf 3178789) (lf 130849265991716) (lf 3178789) (lf 3178789))) (node (node (lf 59927477723173) (lf 6863008529720864587792) (lf 59927477723173) (lf 59927477723173)) (node (lf 869299194305118384) (lf 9150449844055423057960) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032745) (lf 8265096221399022469198) (lf 8121032745) (lf 8121032745)) (node (lf 3490125) (lf 846773490995822630) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1417361) (lf 136349106503696) (lf 7674692308155511570480) (lf 1417361)) (node (lf 33538661834773) (lf 7084333434206809341976) (lf 33538661834773) (lf 33538661834773)) (node (lf 15906480325) (lf 7822239238048180518958) (lf 15906480325) (lf 15906480325)) (node (lf 70926621122665) (lf 1044909887320277000) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10671562903) (lf 12885426228) (lf 8781505966376422457404) (lf 10671562903)) (node (lf 106115288604825) (lf 756691602306826270) (lf 106115288604825) (lf 106115288604825)) (node (lf 102762089264516544363790356) (lf 1117002666804314164) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70927023808577) (lf 9445588727742406836238) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10846928735012546469894) (lf 7379409277394614468624) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 140200686117051) (lf 9150485867354883948574) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 8265069188806141919290) (lf 1663131) (lf 1663131)) (node (lf 3260715) (lf 855780690384781348) (lf 3260715) (lf 3260715))) (node (node (lf 61027123585067) (lf 7527136352371890192400) (lf 61027123585067) (lf 61027123585067)) (node (lf 13691846853) (lf 783720896652492844) (lf 13691846853) (lf 13691846853)) (node (lf 7315497005) (lf 116008409137172) (lf 7315497005) (lf 7315497005)) (node (lf 3473751) (lf 1071960072789655590) (lf 3473751) (lf 3473751)))) (node (node (node (lf 96217938927759) (lf 94568603549726) (lf 855785088431358002) (lf 96217938927759)) (node (lf 93091568025198314593337364) (lf 1116976278525083672) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 113813078204559) (lf 9371810776238875213870) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303956185273) (lf 936823494652870664) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119309428007049) (lf 139650191573046) (lf 9445804925813288452156) (lf 119309428007049)) (node (lf 94902964506261946789871642) (lf 7822194193255813709854) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827033) (lf 1144050653250650164) (lf 1827033) (lf 1827033)) (node (lf 141303956119745) (lf 846758097832984596) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 26940786647049) (lf 9150341744470226436112) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551768223) (lf 6715398561528040243240) (lf 140200551768223) (lf 140200551768223)) (node (lf 8657838161) (lf 8265060184905422045248) (lf 8657838161) (lf 8657838161)) (node (lf 3473719) (lf 855785088431357988) (lf 3473719) (lf 3473719))) (node (node (lf 130854635823246) (lf 7822347307946563190800) (lf 130854635823246) (lf 130854635823246)) (node (lf 57729796874309) (lf 6863008545114027376684) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040706222) (lf 116010288283690) (lf 16040706222) (lf 16040706222)) (node (lf 3178857) (lf 101158828261418) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 4630585349) (lf 3473785) (lf 1044939574134423594) (lf 4630585349)) (node (lf 97318524526761) (lf 9150296712871999160344) (lf 97318524526761) (lf 97318524526761)) (node (lf 8560262138234951729288) (lf 7822338316140471222316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047094321) (lf 1098994319367241776) (lf 7047094321) (lf 7047094321))) (node (node (lf 9731956873) (lf 136350717116456) (lf 1153049056546455602) (lf 9731956873)) (node (lf 1515577) (lf 7527136356769936703512) (lf 1515577) (lf 1515577)) (node (lf 6510223437) (lf 837769590141796404) (lf 6510223437) (lf 6510223437)) (node (lf 17248985277) (lf 8781587002582412951560) (lf 17248985277) (lf 17248985277))) (node (node (lf 105014032031887) (lf 123159530176596) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548475) (lf 1008893184392462366) (lf 1548475) (lf 1548475)) (node (lf 8120901705) (lf 9150503894947532996662) (lf 8120901705) (lf 8120901705)) (node (lf 3375385) (lf 9002857866071852417044) (lf 3375385) (lf 3375385))) (node (node (lf 10994736874783114616842) (lf 9150368766067990708240) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8657575993) (lf 8264961092519480180776) (lf 8657575993) (lf 8657575993)) (node (lf 7852564549) (lf 8265096218100487585864) (lf 7852564549) (lf 7852564549)) (node (lf 3293509) (lf 1153049056546455588) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760533807327459983364) (lf 94567664025616) (lf 1071953475719807024) (lf 79791760533807327459983364)) (node (lf 32439284441139) (lf 6715389545532692463640) (lf 32439284441139) (lf 32439284441139)) (node (lf 12249124497688531386436) (lf 864786790262145070) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13724904574675183108148) (lf 8707529810309797806088) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801122323) (lf 100067235512366) (lf 8560226100085774745656) (lf 46732801122323)) (node (lf 66524279119897) (lf 9371864807339775852568) (lf 66524279119897) (lf 66524279119897)) (node (lf 1008921229322191048) (lf 1144016568389681204) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141304358887615) (lf 828740400520249358) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6510092305) (lf 7600743184681767469072) (lf 6510092305) (lf 6510092305)) (node (lf 34638576148511) (lf 9150422816960100646942) (lf 34638576148511) (lf 34638576148511)) (node (lf 680011) (lf 7527172404258653405242) (lf 680011) (lf 680011)) (node (lf 3309861) (lf 101158828195876) (lf 3309861) (lf 3309861))) (node (node (lf 129754989985965) (lf 8264961079325340647440) (lf 129754989985965) (lf 129754989985965)) (node (lf 1153027620231119024) (lf 7822320299542938452008) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835670185) (lf 9371954909019137376334) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440975) (lf 101158828261414) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1171471) (lf 774702703288090648) (lf 9002857881465015205936) (lf 1171471)) (node (lf 64324987412501) (lf 7822203197156533583896) (lf 64324987412501) (lf 64324987412501)) (node (lf 61028331806735) (lf 7379535394676855488558) (lf 61028331806735) (lf 61028331806735)) (node (lf 113643749955258445950943288) (lf 74770146476040) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1253401) (lf 13690830900) (lf 8707746011679214305340) (lf 1253401)) (node (lf 864792845495894168) (lf 7527028273677414498334) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1098997070630109380) (lf 1008918473160097844) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8658034785) (lf 792714901499183124) (lf 8658034785) (lf 8658034785))) (node (node (lf 10847144912193109417990) (lf 9150296708473952649232) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115691307167) (lf 9371864810638310735902) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510321741) (lf 9371900854828492554298) (lf 6510321741) (lf 6510321741)) (node (lf 3211569) (lf 1098975073886666788) (lf 3211569) (lf 3211569))) (node (node (lf 61026049777679) (lf 9150449830861283524624) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302198343) (lf 7527055302971760164908) (lf 5302198343) (lf 5302198343)) (node (lf 1957999) (lf 81370236207124) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 1153049056546455590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 95668115996815) (lf 102265185058846) (lf 1098979471933243442) (lf 95668115996815)) (node (lf 34638441930791) (lf 7379517368183718068248) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191291231262545068174) (lf 8265042160611307880494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445854497302812229816) (lf 7674674271766769500168) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878684850667656) (lf 113262180548666) (lf 9445669818923978719294) (lf 972878684850667656)) (node (lf 94905178124557991190806554) (lf 783713200071098398) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728711) (lf 8264979114614571089974) (lf 1728711) (lf 1728711)) (node (lf 3293443) (lf 6936768486617095995412) (lf 3293443) (lf 3293443))) (node (node (lf 57727112224777) (lf 6715389541134645952528) (lf 57727112224777) (lf 57727112224777)) (node (lf 9371810785588751483038) (lf 7822203205952626606120) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123709958062288) (lf 9150512907644345892928) (lf 123709958062288) (lf 123709958062288)) (node (lf 3359035) (lf 1098979471933243428) (lf 3359035) (lf 3359035))) (node (node (lf 26941189365777) (lf 9371900831738748370960) (lf 26941189365777) (lf 26941189365777)) (node (lf 99135754527527676485877828) (lf 8264961094718503436332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8657952877) (lf 116011227922474) (lf 8657952877) (lf 8657952877)) (node (lf 3195245) (lf 129749620244522) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1006706695) (lf 3219847) (lf 1153029265336860714) (lf 1006706695)) (node (lf 97318524493969) (lf 6715371531134182948888) (lf 97318524493969) (lf 97318524493969)) (node (lf 5302231115) (lf 7822347323339725979692) (lf 5302231115) (lf 5302231115)) (node (lf 13577299093589848621104) (lf 1153024867290472508) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 114908697059465) (lf 100067101294636) (lf 7010609525898806263864) (lf 114908697059465)) (node (lf 66524279136309) (lf 9150449835259330035736) (lf 66524279136309) (lf 66524279136309)) (node (lf 53331750363153) (lf 927841584031383604) (lf 53331750363153) (lf 53331750363153)) (node (lf 140754267570364) (lf 9445777875628221857800) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 999903581552459918) (lf 139653010145376) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548461) (lf 7084369466302363254814) (lf 1548461) (lf 1548461)) (node (lf 14564368585) (lf 8265096208204882935862) (lf 14564368585) (lf 14564368585)) (node (lf 3490073) (lf 9445777882225291624468) (lf 3490073) (lf 3490073))) (node (node (lf 33538393350187) (lf 864770297587728400) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691421873) (lf 7527109343968265453608) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274535) (lf 9372062992111659581512) (lf 7047274535) (lf 7047274535)) (node (lf 3375433) (lf 1153052355081388068) (lf 3375433) (lf 3375433)))) (node (node (node (lf 110511187435657) (lf 100065222246416) (lf 7010591507102250238000) (lf 110511187435657)) (node (lf 11289920815357227335731) (lf 7600833261072361553944) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 130306155323595) (lf 954858784151732270) (lf 130306155323595) (lf 130306155323595)) (node (lf 8523817079) (lf 936823494652755976) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981059645083369476) (lf 112161863598126) (lf 9445777902016500924472) (lf 10182981059645083369476)) (node (lf 66524279021593) (lf 9371873814539030609944) (lf 66524279021593) (lf 66524279021593)) (node (lf 1008921229187940496) (lf 954868679756480564) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445881521099734106334) (lf 8707691943194918322190) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 9371630615761105649680) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705567) (lf 7600923336363444011038) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 9150485882748046737466) (lf 1007643) (lf 1007643)) (node (lf 3227943) (lf 127550328487972) (lf 3227943) (lf 3227943))) (node (node (lf 61026184060971) (lf 7379535378184181071888) (lf 61026184060971) (lf 61026184060971)) (node (lf 1613893) (lf 8265060171711282511912) (lf 1613893) (lf 1613893)) (node (lf 136355079848104) (lf 9372062998708729348180) (lf 136355079848104) (lf 136355079848104)) (node (lf 3375445) (lf 140746078699558) (lf 3375445) (lf 3375445)))) (node (node (node (lf 43433863553039) (lf 102264782405656) (lf 8560145030894435418160) (lf 43433863553039)) (node (lf 31339638464533) (lf 819738698689445912) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 8264979110216524578862) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 113643749955257345633878072) (lf 792708304563732488) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31337759285257) (lf 16643981364) (lf 8781587031169715273788) (lf 31337759285257)) (node (lf 1116998273120665752) (lf 9371702681051725103134) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 729159) (lf 1008919572671742004) (lf 729159) (lf 729159)) (node (lf 17249067257) (lf 855765297221894164) (lf 17249067257) (lf 17249067257))) (node (node (lf 22542605918217) (lf 6715371526736136437776) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911309471) (lf 8265096195010743402526) (lf 105015911309471) (lf 105015911309471)) (node (lf 1040479) (lf 7527172407557188288576) (lf 1040479) (lf 1040479)) (node (lf 3277107) (lf 104457765797924) (lf 3277107) (lf 3277107))) (node (node (lf 105015240155279) (lf 7822320286348798918672) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302181895) (lf 9150368781461153497132) (lf 5302181895) (lf 5302181895)) (node (lf 7449927759) (lf 14160379940) (lf 7449927759) (lf 7449927759)) (node (lf 3473761) (lf 846773490995822634) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1187857) (lf 113260301500446) (lf 1044938474622779442) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 8264961083723387158552) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1712209) (lf 9150503890549486485550) (lf 1712209) (lf 1712209)) (node (lf 8523833451) (lf 9445561702846107680776) (lf 8523833451) (lf 8523833451))) (node (node (lf 1302683) (lf 139650460008506) (lf 9445669822222513602628) (lf 1302683)) (node (lf 1126004373065261210) (lf 7379481342685233922078) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 2023623) (lf 7527136373262611120182) (lf 2023623) (lf 2023623)) (node (lf 3482023) (lf 828743699055132692) (lf 3482023) (lf 3482023))) (node (node (lf 128105521225897) (lf 7600833256674315042832) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738356260921) (lf 819747494782468136) (lf 35738356260921) (lf 35738356260921)) (node (lf 843877) (lf 9371900858127027437632) (lf 843877) (lf 843877)) (node (lf 3522875) (lf 936852081955274788) (lf 3522875) (lf 3522875))) (node (node (lf 35737416622097) (lf 6198817661073102192664) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107132035271) (lf 7527109346167288709164) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944145) (lf 129756532932650) (lf 7449944145) (lf 7449944145)) (node (lf 3375473) (lf 846777889042399274) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 4765048839) (lf 3408255) (lf 1153051255569743914) (lf 4765048839)) (node (lf 106114751766673) (lf 7527028270378879615000) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893214411) (lf 8265096202707324796972) (lf 13893214411) (lf 13893214411)) (node (lf 7852679219) (lf 1044951125180874820) (lf 7852679219) (lf 7852679219))) (node (node (lf 14027202705) (lf 109962706092076) (lf 8781496956978144444472) (lf 14027202705)) (node (lf 31339772715033) (lf 7822320290746845429784) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709085573325) (lf 1144014369366392884) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089087) (lf 846754799298068494) (lf 2089087) (lf 2089087))) (node (node (lf 4362330137) (lf 6346364587667236257808) (lf 4362330137) (lf 4362330137)) (node (lf 35738356244511) (lf 9150404802561591132190) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711950553) (lf 9372062982216054931510) (lf 16711950553) (lf 16711950553)) (node (lf 3473695) (lf 3355754532) (lf 3473695) (lf 3473695))) (node (node (lf 59927477723179) (lf 954842291477315600) (lf 59927477723179) (lf 59927477723179)) (node (lf 141300197744817) (lf 7379562412976084877352) (lf 141300197744817) (lf 141300197744817)) (node (lf 1908841) (lf 9371900864724097204300) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 101158828195878) (lf 3375437) (lf 3375437)))) (node (node (node (lf 109961364504713) (lf 113259361976336) (lf 8781478938181588418608) (lf 109961364504713)) (node (lf 31339638579237) (lf 9371720692151699734552) (lf 31339638579237) (lf 31339638579237)) (node (lf 15906480331) (lf 6863008546213539004462) (lf 15906480331) (lf 15906480331)) (node (lf 16712130743) (lf 792708304429432840) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 136351119769646) (lf 9445831945212029468728) (lf 1237015)) (node (lf 136902151184567) (lf 9150593950447406153752) (lf 136902151184567) (lf 136902151184567)) (node (lf 1745107) (lf 918844280247222324) (lf 1745107) (lf 1745107)) (node (lf 9408965512754617893054) (lf 8707709957593427836942) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348923201055662084) (lf 711647909451644944) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 69823216607263) (lf 9371810767442782191646) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728715) (lf 8265060181606887161914) (lf 1728715) (lf 1728715)) (node (lf 3522857) (lf 140746078634020) (lf 3522857) (lf 3522857))) (node (node (lf 34637770743847) (lf 8264979093723850162192) (lf 34637770743847) (lf 34637770743847)) (node (lf 97926681115943859833552900) (lf 9371900844932887904296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 109412288176133265261412394) (lf 950373879711924232) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3539285) (lf 855787287454646310) (lf 3539285) (lf 3539285)))) (node (node (node (lf 81604190059559036492267526) (lf 1008889885857701912) (lf 9445777897618454413360) (lf 81604190059559036492267526)) (node (lf 64325524299813) (lf 918817891967991832) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858300559) (lf 7527136368864564609070) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303956283625) (lf 8560081958509419560968) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122774184073) (lf 109963377180726) (lf 9445777904215524180028) (lf 84122774184073)) (node (lf 33539064487979) (lf 6862963501421172195358) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 1117009263874179124) (lf 581655) (lf 581655)) (node (lf 141304358772929) (lf 81367216209940) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31338833174537) (lf 7527028265980833103888) (lf 31338833174537) (lf 31338833174537)) (node (lf 140200551866527) (lf 9371954882630858309662) (lf 140200551866527) (lf 140200551866527)) (node (lf 2089183) (lf 9150485886046581620800) (lf 2089183) (lf 2089183)) (node (lf 3506485) (lf 130849266090020) (lf 3506485) (lf 3506485))) (node (node (lf 104465417232526) (lf 7600977371862391160848) (lf 104465417232526) (lf 104465417232526)) (node (lf 1646665) (lf 954857684640104492) (lf 1646665) (lf 1646665)) (node (lf 69826438094895) (lf 14160314406) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195235) (lf 1062946276330831914) (lf 3195235) (lf 3195235)))) (node (node (node (lf 3288473615) (lf 139648580960286) (lf 1153024867290284082) (lf 3288473615)) (node (lf 105015777091735) (lf 7379535382582227583000) (lf 105015777091735) (lf 105015777091735)) (node (lf 53331750412361) (lf 9150512897748741242926) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114816699) (lf 8781496930589865377800) (lf 17114816699) (lf 17114816699))) (node (node (lf 12684845205) (lf 116561118134336) (lf 9445795942803289505896) (lf 12684845205)) (node (lf 35738222026797) (lf 9371729702649489375262) (lf 35738222026797) (lf 35738222026797)) (node (lf 1777753) (lf 9150449851752004452406) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 1153002877057646612) (lf 3326217) (lf 3326217))) (node (node (lf 127555698294953) (lf 783705503489703952) (lf 127555698294953) (lf 127555698294953)) (node (lf 35738356228145) (lf 918826688061014056) (lf 35738356228145) (lf 35738356228145)) (node (lf 942183) (lf 7600977402648716738632) (lf 942183) (lf 942183)) (node (lf 3408193) (lf 1098981670956531748) (lf 3408193) (lf 3408193))) (node (node (lf 3288703017) (lf 6715326495137909162008) (lf 3288703017) (lf 3288703017)) (node (lf 128107668906181) (lf 9371783753541599313964) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449747505) (lf 116010288300080) (lf 7449747505) (lf 7449747505)) (node (lf 3482023) (lf 855787287454646314) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 1071960072789655594) (lf 155655)) (node (lf 3288670225) (lf 7600770210677578252312) (lf 3288670225) (lf 3288670225)) (node (lf 8560262142083443769540) (lf 9150485875051465343020) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315529777) (lf 950363986791481392) (lf 7315529777) (lf 7315529777))) (node (node (lf 44533509398537) (lf 102265856147496) (lf 1098992666072973362) (lf 44533509398537)) (node (lf 135252279746710) (lf 9150422813661565763608) (lf 135252279746710) (lf 135252279746710)) (node (lf 5436465169) (lf 9150593962542034059310) (lf 5436465169) (lf 5436465169)) (node (lf 16846332093) (lf 8560172030501967134728) (lf 16846332093) (lf 16846332093))) (node (node (lf 2080563215) (lf 123158993305676) (lf 2080563215) (lf 2080563215)) (node (lf 12953559227) (lf 918821190502875166) (lf 12953559227) (lf 12953559227)) (node (lf 6510288969) (lf 9150485880549023481910) (lf 6510288969) (lf 6510288969)) (node (lf 3358995) (lf 9445561709443177447444) (lf 3358995) (lf 3358995))) (node (node (lf 32438747504683) (lf 7527055287578597376016) (lf 32438747504683) (lf 32438747504683)) (node (lf 70922862567481) (lf 1144006672784982056) (lf 70922862567481) (lf 70922862567481)) (node (lf 7047258149) (lf 7822347338732888768584) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 1098992666072973348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 83572547584016) (lf 936845484885426224) (lf 40134926016521)) (node (lf 864788446912544912) (lf 9371702677753190219800) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 59928820162629) (lf 9372062976718496792620) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528306044981) (lf 6936615357632695353352) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 82814444134824463330082835) (lf 136350985551916) (lf 8707718987882426777656) (lf 82814444134824463330082835)) (node (lf 66524816023605) (lf 7822338305145354944536) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709085556937) (lf 954865381221548084) (lf 123709085556937) (lf 123709085556937)) (node (lf 115457138711701987074490430) (lf 6936768483318561112078) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4362280977) (lf 7084234350616960499728) (lf 4362280977) (lf 4362280977)) (node (lf 69823350956079) (lf 7600896314765679738910) (lf 69823350956079) (lf 69823350956079)) (node (lf 778333) (lf 8265006138411358617658) (lf 778333) (lf 778333)) (node (lf 3195173) (lf 140746078601252) (lf 3195173) (lf 3195173))) (node (node (lf 12685025453) (lf 7084369458605781860368) (lf 12685025453) (lf 12685025453)) (node (lf 9445602264933595545776) (lf 9371810772940340330536) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047028777) (lf 9150539936938691559502) (lf 7047028777) (lf 7047028777)) (node (lf 3539277) (lf 855780690384781350) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1679505) (lf 139647641436176) (lf 8560136023695180660784) (lf 1679505)) (node (lf 64325524299827) (lf 7379481339386699038744) (lf 64325524299827) (lf 64325524299827)) (node (lf 1062963875027697860) (lf 8264961095818015064110) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 66528306077753) (lf 1071931485487153160) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 105557613084724) (lf 9445588753031174275132) (lf 12282175639)) (node (lf 136902151184553) (lf 6715371534432717832222) (lf 136902151184553) (lf 136902151184553)) (node (lf 102762974726248130400632852) (lf 1144024264971190324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8658083937) (lf 8781695092272004923406) (lf 8658083937) (lf 8658083937))) (node (node (lf 10847144912193109426215) (lf 7526983229984559317008) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 106115691372719) (lf 9371846796239801221150) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056347) (lf 9150512904345811009594) (lf 2056347) (lf 2056347)) (node (lf 3309867) (lf 936845484885409828) (lf 3309867) (lf 3309867))) (node (node (lf 61026049810447) (lf 7600923328666862616592) (lf 61026049810447) (lf 61026049810447)) (node (lf 14228717765) (lf 6715398563727063498796) (lf 14228717765) (lf 14228717765)) (node (lf 13429720636300764741676) (lf 116008409186324) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3490135) (lf 1153024867290284070) (lf 3490135) (lf 3490135)))) (node (node (node (lf 113810124972175) (lf 95668115193886) (lf 936849882931986482) (lf 113810124972175)) (node (lf 93091568007182266614972436) (lf 1143997876691959832) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131405532717199) (lf 7527172397661583638574) (lf 131405532717199) (lf 131405532717199)) (node (lf 136904835801273) (lf 1044909887320375304) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 828746454143238280) (lf 105565599039546) (lf 9445831947411052724284) (lf 828746454143238280)) (node (lf 94905178124558541550665770) (lf 8264916051025648255006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777863) (lf 7084387493895012302902) (lf 1777863) (lf 1777863)) (node (lf 1157564758855778496) (lf 1062930883167993876) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 57727649128485) (lf 9371702673355143708688) (lf 57727649128485) (lf 57727649128485)) (node (lf 7084410014100092207262) (lf 6862972514117985091624) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 106390194929471084095537232) (lf 9150503900445091135552) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3506487) (lf 1044936275599491108) (lf 3506487) (lf 3506487))) (node (node (lf 1450033) (lf 8265069165716397735952) (lf 1450033) (lf 1450033)) (node (lf 44535120437257) (lf 7379517379178834346028) (lf 44535120437257) (lf 44535120437257)) (node (lf 139654017433774) (lf 14160379946) (lf 139654017433774) (lf 139654017433774)) (node (lf 3342697) (lf 103358119952426) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 2483200005) (lf 3506553) (lf 1062953972912341034) (lf 2483200005)) (node (lf 106114751783085) (lf 9371657641756916432920) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560262142083443769480) (lf 8265060173910305767468) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8657707057) (lf 140751649374258) (lf 8657707057) (lf 8657707057))) (node (node (lf 11879456911) (lf 139649252048936) (lf 1071986461069115442) (lf 11879456911)) (node (lf 35737953558581) (lf 7600923333064909127704) (lf 35737953558581) (lf 35737953558581)) (node (lf 53331750395921) (lf 864791188308672564) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248919741) (lf 9002947931467330224136) (lf 17248919741) (lf 17248919741))) (node (node (lf 105014031999119) (lf 139652204838996) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559213) (lf 1116979577059967006) (lf 12953559213) (lf 12953559213)) (node (lf 5973286937) (lf 9371864823832450269238) (lf 5973286937) (lf 5973286937)) (node (lf 3408153) (lf 9445579723841686962196) (lf 3408153) (lf 3408153))) (node (node (lf 10994736881380318601226) (lf 9371729694952907980816) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8657575985) (lf 9371765736944066543656) (lf 8657575985) (lf 8657575985)) (node (lf 7852564517) (lf 9150539933640156676168) (lf 7852564517) (lf 7852564517)) (node (lf 3342661) (lf 1071986461069115428) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605864921497911300) (lf 774698305241579536) (lf 1098975073886683184) (lf 79791760605864921497911300)) (node (lf 32439150206995) (lf 6862963498122637312024) (lf 32439150206995) (lf 32439150206995)) (node (lf 12249124504285802504266) (lf 900815587817979950) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16712114389) (lf 74769341120520) (lf 16712114389) (lf 16712114389))) (node (node (lf 46730922074117) (lf 102266258800686) (lf 8707800052675719594040) (lf 46730922074117)) (node (lf 35737953443865) (lf 7822347312344609701912) (lf 35737953443865) (lf 35737953443865)) (node (lf 941365585509941392) (lf 900825483422728244) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140204578889919) (lf 855761998687125518) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1297089473536000016) (lf 7822104113566684741648) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 69823216705591) (lf 9371783745845017919518) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007699) (lf 7600959380553625829434) (lf 1007699) (lf 1007699)) (node (lf 3326245) (lf 103358119886884) (lf 3326245) (lf 3326245))) (node (node (lf 1433647) (lf 9150404794865009737744) (lf 1433647) (lf 1433647)) (node (lf 1153027620096901296) (lf 8265042157312772997160) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16644907208) (lf 9372062995410194464846) (lf 16644907208) (lf 16644907208)) (node (lf 3457359) (lf 103358119952422) (lf 3457359) (lf 3457359)))) (node (node (node (lf 43431850270727) (lf 95667712540696) (lf 9445579739234849751088) (lf 43431850270727)) (node (lf 33538930286629) (lf 8264925054926368129048) (lf 33538930286629) (lf 33538930286629)) (node (lf 61028197523471) (lf 7527109347266800336942) (lf 61028197523471) (lf 61028197523471)) (node (lf 113643749955258445950812216) (lf 846751500763217928) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1677910025) (lf 13825065012) (lf 9445615774628938547260) (lf 1677910025)) (node (lf 1116998273120780456) (lf 7822176178857304195102) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 972894631594852500) (lf 1117004865827602484) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8658034753) (lf 81367216193556) (lf 8658034753) (lf 8658034753))) (node (node (lf 1384489) (lf 9371657637358869921808) (lf 1384489) (lf 1384489)) (node (lf 140200686117039) (lf 7822347315643144585246) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820749) (lf 9150593969139103825978) (lf 6241820749) (lf 6241820749)) (node (lf 3244337) (lf 1153018270220419108) (lf 3244337) (lf 3244337))) (node (node (lf 91276186993368266130636814) (lf 9371810759746200797200) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 6912811079) (lf 7600842279266732589100) (lf 6912811079) (lf 6912811079)) (node (lf 8523735147) (lf 1153037513016737812) (lf 8523735147) (lf 8523735147)) (node (lf 3375457) (lf 1153052355081388070) (lf 3375457) (lf 3375457)))) (node (node (node (lf 113260302041231) (lf 105563719991326) (lf 1153022668266995762) (lf 113260302041231)) (node (lf 34638307680295) (lf 7527091320773662916632) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781650092566125297806) (lf 9150485876150976970798) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445854497302006923448) (lf 8560117987306438590472) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 972878684850651272) (lf 116560715481146) (lf 9445777905315035807806) (lf 972878684850651272)) (node (lf 104466222637210) (lf 6715398556030482104350) (lf 104466222637210) (lf 104466222637210)) (node (lf 2023635) (lf 9150422830154240180278) (lf 2023635) (lf 2023635)) (node (lf 3318163) (lf 8560081965106489327636) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128457) (lf 6862963493724590800912) (lf 57727649128457) (lf 57727649128457)) (node (lf 9371810785588483047582) (lf 8264925063722461151272) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140752589668568) (lf 9371873836529263165504) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391803) (lf 1153022668266995748) (lf 3391803) (lf 3391803))) (node (node (lf 3288719405) (lf 9150593946049359642640) (lf 3288719405) (lf 3288719405)) (node (lf 99135754527527676485877768) (lf 9150404810258172526636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976913) (lf 116011630624810) (lf 7449976913) (lf 7449976913)) (node (lf 3244397) (lf 130849266090026) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 2617319431) (lf 3416479) (lf 1153035862406725674) (lf 2617319431)) (node (lf 106114751783057) (lf 6862945483724127797272) (lf 106114751783057) (lf 106114751783057)) (node (lf 7181279307) (lf 8265069181109560524844) (lf 7181279307) (lf 7181279307)) (node (lf 13577380159482921353264) (lf 1153037515701092412) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 114910844559503) (lf 102266124582956) (lf 7674692312553558081592) (lf 114910844559503)) (node (lf 35737953558569) (lf 9371810764144247308312) (lf 35737953558569) (lf 35737953558569)) (node (lf 5436416017) (lf 954863182198259764) (lf 5436416017) (lf 5436416017)) (node (lf 140754267504828) (lf 666610813532012558) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 999903581552427150) (lf 139654620758136) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 7527091324072197799966) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 9371900852629469298742) (lf 16711885013) (lf 16711885013)) (node (lf 3522841) (lf 9445831925420820168724) (lf 3522841) (lf 3522841))) (node (node (lf 59926672416811) (lf 900799095143563280) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197744829) (lf 7822257249148155150376) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449927719) (lf 8265069198701746569292) (lf 7449927719) (lf 7449927719)) (node (lf 3408201) (lf 1153055653616320548) (lf 3408201) (lf 3408201)))) (node (node (node (lf 110512261177481) (lf 102264245534736) (lf 7674674293757002055728) (lf 110512261177481)) (node (lf 11289920813158069854226) (lf 7822194189957278826520) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14027432139) (lf 1008901980485484590) (lf 14027432139) (lf 14027432139)) (node (lf 8121147447) (lf 1044909887320260616) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981059645284720644) (lf 113261375242286) (lf 9003074058645175894072) (lf 10182981059645284720644)) (node (lf 94298575369917379513745432) (lf 8265096191712208519192) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728595) (lf 1008911876090232884) (lf 1728595) (lf 1728595)) (node (lf 9445881521099733975230) (lf 7010609502809062080526) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894308389) (lf 6198817656675055681552) (lf 55528894308389) (lf 55528894308389)) (node (lf 34638307647519) (lf 7822284265248361283614) (lf 34638307647519) (lf 34638307647519)) (node (lf 104576584825608356753915930) (lf 9371846811632964010042) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260711) (lf 129749620178980) (lf 3260711) (lf 3260711))) (node (node (lf 34637904994343) (lf 7527109330774125920272) (lf 34637904994343) (lf 34637904994343)) (node (lf 46734412161093) (lf 9371864816135868874792) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742763) (lf 9372063005305799114848) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 846777889042399270) (lf 3391829) (lf 3391829)))) (node (node (node (lf 43432789794827) (lf 105563317338136) (lf 8707718983484380266544) (lf 43432789794827)) (node (lf 64325255864357) (lf 837753097467363352) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 9150422825756193669166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905775554793) (lf 6789194527430081380360) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3825410057) (lf 17046683700) (lf 9445669817824467091516) (lf 3825410057)) (node (lf 1531963) (lf 6420241643651337650206) (lf 1531963) (lf 1531963)) (node (lf 974937) (lf 1117005965339246644) (lf 974937) (lf 974937)) (node (lf 17249067233) (lf 1062930883167944724) (lf 17249067233) (lf 17249067233))) (node (node (lf 57727112241189) (lf 6862945479326081286160) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866551) (lf 9150539910550412492830) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 7600959383852160712768) (lf 778271) (lf 778271)) (node (lf 3375413) (lf 114354578407460) (lf 3375413) (lf 3375413))) (node (node (lf 131404458762415) (lf 8265042144118633463824) (lf 131404458762415) (lf 131404458762415)) (node (lf 98531217785703672605851654) (lf 9371729710346070769708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735119) (lf 116011093688356) (lf 8523735119) (lf 8523735119)) (node (lf 3490145) (lf 855780690384781354) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1140973577) (lf 116558836432926) (lf 1062952873400696882) (lf 1140973577)) (node (lf 93696104730989123407855654) (lf 9150404799263056248856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 44535523156041) (lf 9371864819434403758126) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523833403) (lf 7674692286165279014920) (lf 8523833403) (lf 8523833403))) (node (node (lf 1532059) (lf 109964048269376) (lf 9445777908613570691140) (lf 1532059)) (node (lf 137451571470490) (lf 7822203200455068467230) (lf 137451571470490) (lf 137451571470490)) (node (lf 1630359) (lf 7600923349557583544374) (lf 1630359) (lf 1630359)) (node (lf 3514795) (lf 846758097833050132) (lf 3514795) (lf 3514795))) (node (node (lf 128104984289417) (lf 8264916043329066860560) (lf 128104984289417) (lf 128104984289417)) (node (lf 35738356260913) (lf 837761893560385576) (lf 35738356260913) (lf 35738356260913)) (node (lf 876645) (lf 9150593972437638709312) (lf 876645) (lf 876645)) (node (lf 3309885) (lf 1044938474622779428) (lf 3309885) (lf 3309885))) (node (node (lf 4362477615) (lf 6346391613663047041048) (lf 4362477615) (lf 4362477615)) (node (lf 128106595147913) (lf 7600896322462261133356) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944113) (lf 130856044576810) (lf 7449944113) (lf 7449944113)) (node (lf 3408241) (lf 855785088431357994) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1122313) (lf 3441023) (lf 1153052355081388074) (lf 1122313)) (node (lf 106114751733905) (lf 7600815246673852039192) (lf 106114751733905) (lf 106114751733905)) (node (lf 13826097355) (lf 9150539918246993887276) (lf 13826097355) (lf 13826097355)) (node (lf 2007157) (lf 1153029265336983620) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559497) (lf 112161729380396) (lf 9002857885863061717048) (lf 114910844559497)) (node (lf 66524279136297) (lf 8265042148516679974936) (lf 66524279136297) (lf 66524279136297)) (node (lf 114912858316945) (lf 864793387331960884) (lf 114912858316945) (lf 114912858316945)) (node (lf 70927023726655) (lf 846754799298101262) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 6509813785) (lf 6420151563962208682000) (lf 6509813785) (lf 6509813785)) (node (lf 69823350956091) (lf 9371765731446508404766) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272217) (lf 7379562422871689527354) (lf 15101272217) (lf 15101272217)) (node (lf 3490079) (lf 101158828163108) (lf 3490079) (lf 3490079))) (node (node (lf 33538393350181) (lf 1008885487811067920) (lf 33538393350181) (lf 33538393350181)) (node (lf 106115557171377) (lf 7600923341861002149928) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032807) (lf 9150593979034708475980) (lf 8121032807) (lf 8121032807)) (node (lf 3391821) (lf 103358119886886) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109962438246537) (lf 116557896908816) (lf 9445561724836340236336) (lf 109962438246537)) (node (lf 31339638579221) (lf 783709901536215064) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323589) (lf 7379517380278345973806) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114783927) (lf 74770146443272) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080579607) (lf 139649654702126) (lf 7674701321951836094524) (lf 2080579607)) (node (lf 101717107875993) (lf 9371954879332323426328) (lf 101717107875993) (lf 101717107875993)) (node (lf 1744981) (lf 927851479636181044) (lf 1744981) (lf 1744981)) (node (lf 2105473) (lf 8781496933888400261134) (lf 2105473) (lf 2105473))) (node (node (lf 10773348927599102173188) (lf 6715326490739862650896) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115691405495) (lf 7527172388865490616350) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056403) (lf 9150503897146556252218) (lf 2056403) (lf 2056403)) (node (lf 3162411) (lf 96760379080740) (lf 3162411) (lf 3162411))) (node (node (lf 25841409253391) (lf 9150422809263519252496) (lf 25841409253391) (lf 25841409253391)) (node (lf 117111747322053) (lf 9150593959243499175976) (lf 117111747322053) (lf 117111747322053)) (node (lf 1941613) (lf 1062965519663857672) (lf 1941613) (lf 1941613)) (node (lf 3359063) (lf 936852081955274790) (lf 3359063) (lf 3359063)))) (node (node (node (lf 81605370723237347941498886) (lf 136349643374616) (lf 9003074054247129382960) (lf 81605370723237347941498886)) (node (lf 64325524299797) (lf 927825091356950552) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967751) (lf 7822284274044454305838) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303956283577) (lf 8707655911099364409352) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094462601) (lf 116560447045686) (lf 8781713131959281877052) (lf 101715094462601)) (node (lf 67624059232307) (lf 7379472335485979164702) (lf 67624059232307) (lf 67624059232307)) (node (lf 974871) (lf 1144030862041055284) (lf 974871) (lf 974871)) (node (lf 17249018081) (lf 792714901499232276) (lf 17249018081) (lf 17249018081))) (node (node (lf 57728185999399) (lf 7600815242275805528080) (lf 57728185999399) (lf 57728185999399)) (node (lf 105015642808479) (lf 9372062969021915398174) (lf 105015642808479) (lf 105015642808479)) (node (lf 1826975) (lf 9371846814931498893376) (lf 1826975) (lf 1826975)) (node (lf 3359031) (lf 134148203626532) (lf 3359031) (lf 3359031))) (node (node (lf 130854635831471) (lf 8265060158517142978576) (lf 130854635831471) (lf 130854635831471)) (node (lf 57729259987013) (lf 1008900880973856812) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773255855) (lf 116010288283686) (lf 140203773255855) (lf 140203773255855)) (node (lf 3228003) (lf 1071953475719790634) (lf 3228003) (lf 3228003)))) (node (node (node (lf 5435957263) (lf 94569274638376) (lf 936853181466918962) (lf 5435957263)) (node (lf 135802505339063) (lf 7527109335172172431384) (lf 135802505339063) (lf 135802505339063)) (node (lf 5436465225) (lf 9371873826633658515502) (lf 5436465225) (lf 5436465225)) (node (lf 17249034485) (lf 9445579717244617195528) (lf 17249034485) (lf 17249034485))) (node (node (lf 1548443) (lf 123158187999296) (lf 9445804950002544263272) (lf 1548443)) (node (lf 33539064504365) (lf 819741997224329246) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288981) (lf 9371810780636921724982) (lf 6510288981) (lf 6510288981)) (node (lf 3293455) (lf 6936804515414115024916) (lf 3293455) (lf 3293455))) (node (node (lf 127555161366664) (lf 6715398548333900709904) (lf 127555161366664) (lf 127555161366664)) (node (lf 4362592313) (lf 927833887449972776) (lf 4362592313) (lf 4362592313)) (node (lf 13060808272824844976194) (lf 7822338331533634011208) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3440961) (lf 1153024867290284068) (lf 3440961) (lf 3440961))) (node (node (lf 35737416605713) (lf 6862900447727854010392) (lf 35737416605713) (lf 35737416605713)) (node (lf 128106595131529) (lf 7527172396562072010796) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657936489) (lf 950360688256548912) (lf 8657936489) (lf 8657936489)) (node (lf 3506545) (lf 882808885621522474) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p36721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6438a41339cca38d412191511ced000e0028e5b1c6a054473280031d0209bc09981af02721c9440987310ea20514003823280bb010c02e413380063a040998e64800b000c7408e65000a04ce1708e50800b390c7288e6502663a3c30e8e350496000c74081af04de08d43aa87f30e6e1d1409a8e2903b23a342dc8597000904d6021801922fe063a099c1350266000c74081af1cca38d472882e11c8606241378743100604da0c4c0031d0239941708e35026a04cc2c58e8b035e062209bc5790aea1cd43a98147026e08d209ac0031d0206bc732857b1c8609bc09a8e8d03b208c47288e291d160b8400c814d0e6620543a081898312451a09ac5b91ca104ce0018e811cca04cc09a826f1c8504d60018e81035e399471a81351d1a07647288e431c520b842ca801900863a240c7874310061cd40a2814f02a619c42d841358b2e390a099c1331d1608c409a8e8c8463000c74081af1cca38d40ec8e511c8638a4118826f00321d0c375814c826b04cc74580031d0206bc7328e35026a20543a08e5104630b840cd9148826b04cc74581350bda3a4209ac73300063a0471a81351d1208c473691071c8508c632e81750b6104d609985eb1d1504ce8b68e350d2239dc09981991ca104ce7328e350486000c74082d9035e050439288130e7e062c7284005829a00140c74003835e38d42bb814f1ca2000c0c9819b033204d472d8e8b1cee07540eb83951c8638a4746815302ae006402185b90b2e39b47448133031e1d0c40187350fbe053413491651cca3a3c11c861d0afd04ce71a8e510006066c74581931cb615dc72181571d12075c74685970b72075471480430032066473b8135026606bc73286911d1e187411c857f0fc61de439d86f1029a08c400442399b7a0ec47428445078a0f241fe810109a1000e2bb8e350006200c3a1915b1c55000e2bb814f035e399471a87290e6a1f7c11c914d03aa075c7218e291d1a054c0ab80190b72165c7368e89029a0e64134800322ca3a3a001c24b0c3a000c0a051658cc60b3a8a6c5771c6a38ae72d81511c8508e63a985771cca38d42bc858b0b1e04dc7458e8f229a38ac051823905ba451a8a6ce350b1e3a3c2c58e8b0b2245ac74245779c86399471a8e510aee39dc8a68e8b033645928a6c577229a39da2bbce511cca38d412181990aed45367328e35229a45962bb9151849245422bbce511c6a04e42bb87251c52204c0ed91651d1945367288e651c6a064c72d81d503ae38a474685b90b2e0e1c39887331026205439287dd229a1a44747858f0c3a04fc001c0030afd45367328e3504964532883c26d0b2e441a8adc1d722b606bc0ea818d008638a209cce3522f604e48b78e76a2cb16e48b251878d822dca8c2c5b9038e010c0c6517ba30a38d22bbc019037e15dc0a485750af604ec8bd91808aef1cc43998813102a1c943a0813b0aee46028c2c13b22d204e42c58e8f22da3a2a8c1c1291705460602181bf031945960e0859722c9441e0a981cb028d062671a8199220e0624746804303b238a28bfc57b029945f633d82f4a2f74414392478d8f9a1e328bcd1530e4945de21e8548a2eb10ec2a45173873207541145171876213041dd51078b72441a8b7ce35001e45428b6ce350026003c7428e2b22d7132c8aa51698b1e097409d51678a2a13ea338c6631cd919ae33584e90ce14596398873f22c70524002818ca2c3206c402515f8e861bac1c3515d8cf60bda8adc5b91d1945661358234a2af043c03647ef90061fba8aac445079110e621c85488e2f204c3a846f98df21c5a400c7f310011fc62bf8733102a1f72379c6f30fe1454e4098730a2a3040471546eb8dd61cd28a7c57f0de61f8a8a6c6911d1d452e23483daa29316dc0c551478d2239da385c6ad0dcd1bbe377870aa20b204c39f50ed90061e2a4eec8030e51274e37587df0afd1c66289856c870f00640df81488703206c38c437b86f6125c24589dc86f70dec4ee847b13a50dee24884871af90dd61ba90a3212e0dec85843758702435c1ba90ec87030e041c390be93bb277423f89d0a207005c2ca814896c32d842d38c06a20344042ff85eb2209440688085f32205451649989210c5224ba8a1cd5d15420a9466251399012202c3bf46f7a2722b2c2d28b448deb203440786f50dee1e6c38a83ef09ba036a8a0c7fd0f3544fe2ac851b095615b289eca030b46283289dcb050b462c3a89cc5a70b462b4a71bc15b02a238da89bc0f502211046208860d0c0e42ca208d0390c0240ea205c41109ce102a89ac4cb079144ce29180eca2631f44897c8170f6d44b620a842a8d5f157427d86af0a911ec637b87b0a257156c1ec841d093611b2894c67b224f0c2c17a51258cfa1ae22b5c559094e15aa891c67b0d31448620e844685e30b241628ad281df0b0c29280ec81cf03bc27580e685df0bc42a382eea23f011c88ec0450b95446e07c8112a2330a3c18c9117845a09e288ac22d05f60992889c5110542193a888c0b9221f03a40758033059d4426884910f16b604844f7510f824a04b44a65109967635dc09189cc8a4f149c59d8d77023e2a52293d10916b6047455e44d38972134c29384c6a21b03d4089507f845a41fa885d10d221633f41498cb8a21b2a5453b828f14c9442e15282991935442609581251419441e0e282db0315) (ReplayFast.packedGroup 6 0x15b290cc0f7061a040a90bc215014146fe2b39131098d456e33c86b88ddb1b348ad457f8dda15fa8dec6770d454456034847087af0f5c2bf48178dae205a888c5eb08a1440e405864a9c6f168c1f8481b8c3e444a40bc63f102b19e435b480b89b60fb2404c6790d69200e20a84508ffb1ea422847f38bb20ce435347ed8bae11423f5c5ad08151f963f285aa8fd3173423847e7885211443d4879c8fc3146488847dd8d8246f237ac50f0de91f6631c91be8f9b0a3c88a41338b2204ca3e5c1591c6d1e1e0b0910287730ec41dc43bb87620eea1dec3b10779132625c84c888a7154c22944c78972131a261c4b90985159e2a885668d471554351410b8aae042a352c5550d491a862aa86a08d53155435444598aa6116222bc55308ad11462a9845088ab154c22a47758f0e1dd239ec7870e7914de3ec85368f231f643c84009900600223e1c8150f851e2640a87888e4f205439347c9902a1fb22dec7fd0b791e8e3fe87a28e071ff4381479390161e4a3e2c80b10111d6e405875a8f83205c3e2479f902e1f023bcc8170f3d1d6640b8758814f206c053476d90361db23a4c81b0e911ba63bc86e88f8f1de43f3478f8ef21e3a1ebc7cd07ad1c8e3e687228dff1f3437f46fb8f9a1bea3b5c7f30ed51c263f987088b7b1fac2de47c58fd216f22bfc7e10afd1f0e3ee857e8a6f1f2c29b47c18f9214da270c7c509c11e4e3e184e08f231f1c27047078f8213821ebc79107ad1ba63c983d6814f1c1c05340098dd2002290ac595029545262a89148899b1454266521381ea484606281128d4f155435351138c6e444a746c5591d19478629291e0a3d3148c8f443fd85860ff28b5c55d22d545be2ac916ea26f157c89b51258aba44922b8c5590ae115b62ac856c899f12f4267446d8ab611b22b9c5590ae511be2ad846e88d7156c23544718ab611c2239c55b08e51af62ae86bc8d6b157435a46b98aba1ae2077c0c701dd045e2af81168223157c08841138abe044a35bc55d0d6d1aee2ae86baa39f146c8e751b18cf246c28d1c34b234515ae28d856a8adf156428d856ea41f1afc8a3520d81ea03241af81198abe0462905c317221b157c886520987b2128c2075207882a10a2902c065240703e41ac81158abe0452900d18f0c9d47fe2ae80c906c644328fec679000947ee27c80eaa3f3156c1ec84faa3e30fdc27d51cf8ab247c23f7c2070c311e2e3f7878a8f33473c3cc47a58fb21e928fbc1431f8d47d638783ec8f371ff426d879b07dd47ce8cd8650a3e3129c2b65139a2720e428f7c4930c3147b60c48390a3d7202c3cc51dba3b60fb28f4c0c5006a03a28f3c477181d479632988051033206c2aa88190d45478e33b8555065e18e435151e18c7a0b0c33751df853e477631b8652800b157c1b18004a3b71ea43ca44c589721312723c55f1c8d476626685caa3af15642b751d5876e43da8e9c3cd07dd1d2e3fe874b03a5474630d8809239f202c3fc44d18a2e1342376c0090f9a1bb28e6c61f0ca9472e07391c981d2031c16751c7a2821c4a8e2c6530bae46de8db880c8f771f643dd51c38ab2391e28f856e8e0b1e1c3824e399d2638e40ab8e468f53206c3d451c18046009c51851bd8aaa18d48de51bf867246ba8dec5d90c321a9c8ddc7410fe9134625e84d0a373136426b827a899b12f426651b78c321fee3fe87faa36b13ac27c866ca367169432951b18aba1b5431d86b682730d742ae813889a318bc268511b8abe446a8d7c14304f546b641091ab8ffa1d2a8d4d19b0c9d469e2d183eea34b187c34d4283883a1522140c28109f20a0a8d1c63f0fc5468605c80c70a3203aa3f1c55d0db21f8a378c55f0de1467e2318072a33b00d4899519ba25e201a8ccc6290c9d465e0798279232b0ba43b0876f902e1dba3afc81b0ebd464e1169064a323193c8b0d1610ebd463e3a088048f7f206c3df84e0a31b19e48c5c5cb0d2d46262ae8e5106a213e435b47858f0e1e128bfc8210f5f1ff43d7517b8c6e0a5488b516f8dc615ba8b6c55f06ba446a8b5c6d70add4596286915b8b46194a3b4c555067a1da28a8c33f060e0e928a6c0f50ea5452628384930acd451e2ac851d0add441e31e866c9cdb0c247364e918abe0d0c88d4e8f80d244aa390c7870e413a36254856c9d17151c34a4e8984ba3d82742c2790ec7202c3b1471190161c42740c67b061a1a52736c67b0d2908c629285590461399640c8209103639920c4c189103139963bd83909cb715741a886b70a8e044a728c55d06a24432721c4bd09a113361df84cc9c6b12f426647d78fb21f5a2bcc55d0af138ae2e686189c5308b483e4dbd83ee413a409c63b0aba1b6c1a887e38cf21ada3efc22d20e11ede29280ea8ed317643524755852609e23a9c55f0692032408943fd8a4a0ff23a8c7870ed119c633887b68e33156428e87188e8b1f3c3a0c81b10311cfe2aa8639064a1a8a39bc0b902051cd62aa863906761a8a398c32b21091ca62ac85788e3f08b413247198dca15ba38ac3f10e1f1edc40b87968de30d54064911a8ce3205c40e465d8f6e205c38745798a3a08c22bbc0c501d50ff606380ea84731f6438f42318dbe15ba0c7c7d70fb2203a0c4c81b0ef504e6062911a826f156438c4133802604f2002c63f0d6d000e0028e5b1c6a000c0c98e50800704cc0018e42826b)) (q (ReplayFast.packedGroup 6 0x1d843b3875f1dd21d648978135100a099c99c84c924d64ad42c3800b25d64e7695b83b8a7370b149af933b05720a345958ced2632155c05f8637043e0f7c0238d331a7a00dc2a791f30b3a05fa9ccc04517d94e5e985938ca72b0b149af885aa727064c8115391865a030c9ac80f30ece08e4085538fa61648629c6c3130ebb03d4081471f898e1d7438f538b843e0eaa9c4c46309614e1e20a8454a70b1b0455f53838d8227c29c0c5430d7148e624584150fdb0f343f65111891610548889238a6ff019408a5195845a0cb48ca9358a6fb08641d5537b894a15c29bcc3991daa3c241218ef8a6ef140c2868a9c9cb71b7472d470d8c6e1c329b6c67926d94dd66d485db19094dce1a68065022d396e8eb84e909d6396a953d2a70ca54dc62e686b4a6df146c2558572a497154c1e6924aa3e7140c8f984c6a6db1a541c987e2a6d712a42b8536980d604529acc0c326b14d9e1e68d42a6cb1b8c2b852d3a5a6042a9b1c31307554d8607b830702054d7e98582c706261b8c9af52ad8a9e0edc956535f8206151c9aec6310d294d6e2d18654a6b30cb48bd53578c520f7a809c18720250996263875d04c93fa619581871fd14d560c981a1033e40129a9c199033641229a8d351067a0ccc589535195de0cd461e5349a6920cbc19d8af0a69f1b042ec90f0a69b168c3ee534ba69633bc68e833318914d2e9a48c57065a2bea9a4c33706560ce45975347957e2d7408d89f0a68b18c495f5303a6062d6299dc50926750f7e25c83df0f6a1ef489787bf0df2201c06d83e30ca14d0e6a8811f165d4d060d6804aa67f01a4050532fa65e3462972c54f082a47d42ff9238a4430f34910470d8d824b92269c6a707c3463c32943df8972134c26483e101b61c3437c87bf10220f7a1f0c3e107d21efc4028650a4af120c92b533d8ec6207c8f147458d4e1d142b3533b8a06144455b53398a9e131a1fac40107ea13ea99bc5e103c14cd62a584c68e3f0bfc38f533389161c52998c54f2337466c26352498cee492291bc54f085e48dc263532f963a047c53b532d823e28ea995c6c11a354ca698a86c719c94c9e11689aca64b1b0c98653238246047c4905313a626267a975c1930265439e0cc819f1fc53a2687392eb1d1241f2975c24704963dfa873cf9725d6439a963d2c701b54c862a5849910314c7e4d1812914cd4c7631c88199032159a98dca751636046c4d6531996562a1408d89bca62f07e481353158d9a1b0467153138236298a988c55f0aba0dc2987c6350c6e26c2986c54b24d94bc6060917aa5df4bc4977530b858a02ea976ca6525da2c3a984c503260f18a42a7926ca60b0edc2625303823e2aea980cab91b62047c5ab52ffa4021a8a97eca73023e2c6297dc6350c6e345a97cc64f25ef063c2b352f58c6a18dc53c52f38c6a18dc68d52f1a5e228340918abca5e304a408d8b5aa5df24cc4a6811f13dd4bb608d89a0a5d7090c84947bb86820bd23a8c75110491d763dd875ca5d30cbc8bd52e7a31e478a742ce85103d4b9690091e2a5c700e415f80c72265206640c87cea5c31d048de52df8c8e184a883c2bd220d4b762809238a5b70a5493652d98bb21a9a96bc1f90bb2186296ac5ad09694b4e92c8456a5a319dc19986a2a59f08fc17452cd803e060a965c75f0e194b26189867901ee0d1417a52c7803e102a1efc3df0ca14b1627c8118a4ab0ccc92a52c38d8230920b8c2b50b4a081c0118170a58318d432752bf8db219e41898694a57b084c1d352bb856a169432a52b98b5a19ba95bc78f0e5d4ad631b82950ca14ace2d1850d0c6a155420a83cd0bae11443d687af2546208429786a0a563013408852af87b613ea956c4c3246e10c2955c54f225a48dc26152a98986466c325524f8f5a207c92752a38f8a47ac3c9865307de02f414692a2a54f1e4440752a5852a193a951c01f01d94a861ec846aa53f031c076529d8b4a0aac32a529b8a6210ba94cc7c523d6440a94bc03501cd4a5627484f901d14a4e1e68802a45f152c27f8489076e48ba948c5a923bd4a3e31d866ea51b00cc073528b803e022a944c6d50cf24a1e31d86b49c57013403c8e2b08e54a161db90f2a507031489b528189f203b293fc7af0fa949f606280eca4f70f642585279876a187c71a527789ea11ca93ac363022549ce25e8549099e10ec02552718f5e2084353526f9c861a340814715876e153c38a84c4a4db46a4263526b81820a4c06d52698ef210c2933c555018218e43c888230d414996228917f0d41498e40e912f098d498631f83630d79497e186867b2315494e31a9252a4bb0d7492dc67d0d6d49663d7871ca4af142c05891bea4ab176435252538bae1a82928c4f50cdd493e228924d8a621a82925c4e122820fba924c735231e444a923c0f902311c3e38784c2a48b19dc31a86c30d45119e233841ea3bb0a848ee524387b211b2920c3cd08a544c689884c2a47f1a242a4523d806e14842d69208a47745fc2285239876e131421492378f461ee28dfc54b0c5246fa91ac6b508b61522919c45722fe1a92918c365236148be262912f0fa2159a8fac54f076e47d426245378a6e208a916c51322d548ae22886110f631ec43ff52298a260f142675227879a469a912c11101f20da2911c4eb226d48863c9881f0d51487e8cd84c2a43b1074235521b8a3a) (q (ReplayFast.packedGroup 6 0x3b0c17082d920053b0e86082dd20191ae636c8679062646c435c91a323123b0c4608893272a21a419683ab11aa083c10c88ab0b62220c0a18fc89d87468c8d886d90cf20c4c35c82ef23124ee49dd93bd11c6236441a886b0756083c10c806d115a16c444280510662169476153bd8db20c4c33c91a30d720bbc8d893bb231208b443683ab11e6083c10c88af0b62221c0a183371f9316947e453bb912a08b444b53b986261b649dbd3b7043a0eaa9dbc6d90cf20c4c34b93b1808e172a35cc3130fc613d436c86790d72064434b932f0756085c2e585e5093e1074047846ca65f4ed49d85319a6324cbc094811f12814ed636c83130cf21a5c8d893450fc613bc274855d088a45dc9d9c0fb099d4ec60c8804aa75f264c580812319514eb613382d29e9b0f8c16941e9830e07a279dcf3b1f22065c7a64f1784963c5a97bd2f70ca54eae0b08f1a83d307a479453a9a0623d840d09090a72f03cc9ac832d272d40ae9d493ab2056064c7ad53ab832e066c79f53a99fda3f440d08f2aa74f4e9c1508295147d4e9e52082ad18514e961488f50a743048c596539fa73e4e847af82591d9d4e8612b82551df54e7e8368ef504c23d429cbc7610ede0b929c7c51323ad46f624c848d1255387e203817908110f8e1628851058e4e3c46983e309931b3446a43e3857223049c788d3272e387c094893d008e4e5c1638e1f161e4e3c469850b07c6099c094893d27421f4c3e291dd0b3a1f443bc83b5160e15348de8b05273e00dc9048b09099244b28ded1bd07c54e869cb938f2742234a70fc2c711aa4e3c46981291c3e011c4194e1f87c6387c8dec3dd0789387e9c788d3025218dc1f183b50a160a34419821f1c3e16740bc8653078a201c1fc87790142019c46688cf0a9a12348964e1f843e05fc01b88c887c74e3c469812907c513ce31a91bc87c720cc13383e31c6a133c054938f11a612f416382c505720a3410f8e1f0626235427980caa74715342b344f389e602f430f850b01ea011c9d1864f100a203c3a087d7026a036c00f93a5062e0d4408780a108ea159c295854d0d4633429d2c3ab022a019c20f867f0a914e8e31b88c09c3f0ae4133939711820f8c71a861f271e234c28582c711aa444c402880f0e821f5c70f93a1808e2c1c91dc54d091a159a70fce511d22235c8f188c287c70b1c46a82b904ce4e5c27588c10a2a4e3c469850b0aa20a3470f893d132e443407a8e511d220e4c1cd81031346264c05491e307c6207a70fc63704ce1454275938f11a6142c9cb82c7273e48ec70f87d30f8a44ec8ee4e1f808e2c1c2a684890acd0f8e31b80c10f8a1c448ee80db07d20f8c70f8792a47744347288e91226e4dcc18b8067008e235c45588c3119a233c33b848924754e7e28a88c8a737167497e5397a71e234c162811f10a14e5617788c28e371c743d7871b0aae014c1e687930a5a114a9c7c2672717144c8b753798a6211429afc1170a8a13dc23953438f8a4592992c8210f5e48e2985c64f231e1a8295ac33924754aae3e28652a47717741e6841524761aa2270c7af09c11e861db83cd0a964aac89687a10ef247ac3e883ed0c8a159a133c2c526be0b1c13392b514ca4cec15c8a5514c64c2c90c8a57271a27ec1968a650c6e4c8c53286cd14c2152c0238a5d268a123453393038cee206295ac26726be4ad446952ff8236267a97ec4eb09ee103295ac2672616047c9c6886889932c1c23c8b0884cf4bfc13392b5051a132431480b102520ae498582c526be4cec99293030d7e047c97e82c706264d149c6938b129d4c0e314854b0162131c897880725fa444c9868633023e1f8c98152ff84ce4ad42a584c90c520b149af933b26160ae4146938f26f21afc36c92f50c9e203c3eb8567272a4d0c97f8a79271a0cd44fe5395891a126453f804712494de69c7932504ce4ad42648629058a4d7c99d930b058e0ae41468313268a4e349c583ab04261b34997934325fe4d4453c532f93fe048c4925325a71e0e641cd8393062e099c95a84c90c520b149af933b26160ae41469325265e4bd497f86cd0c9e4d0c4028a8907021d0435386a30b9a14d49c6837113fe030c085804d03c14d0e97a86290c9e20143af874126b2478c9c68a0ea5ff4bd453c8a690d8619dc97f532f858e4d12992c317023e4c941a88129023e02c49978b13127e1b3478782ff008a2b6a997c6290a9602c4263912f100e1b3488953258c5202c497e854b098e1ed43af9303018245ec9c69342a6074e3458f52fd8c6a4c9295ac4c904ce4c2c16382c5057248649c6934525fa4c0c36192b514122a0c980c0c31b994ad6361811f01822ca46e6d1e30ea24ba2264c2c709920b14985935f271a4c02264d30b2432099c9af930b058e0b1415c84c9058e0b14985938d26be4bbc15c8313058e0b1453b8a87045a087c0228a3b05fe408c7a981931fcd1326264938d265d13269c683130162132477b811f045a2cb2264c11f165a0bfc574804525dd099e9af930b058e0b1415c82671a322af46d880b1271a48646a7822d25de0c4c0228c2305fe3bda133d35f121a4c2c90c8629272a02c49cb82b926be0b1499d831327364c2c133931b09920bfc7698ee50326087c7764267816208b41338ee089934e6498d4267851a18dc0588629018208b46e683df1dee053c16d917b26f2) (ReplayFast.packedGroup 6 0x164c00e85830cee15542d281490e661f0c2e085cf082e1f04171879ea91319e41b286b6a8ff122ca3f5487883e1522a42c4a32485520e31a86770bae4992a40c557082a0f341f687950f521efc0838452a8ff153c1db851122ca168c403880d225e450426280d107e151f617e947b84020e428bec30d22f951e628d84a10ad951de07b82f4a8eb14440589306a8e70c3433d80f706a60bcaa38c4eb0ad951be273856ca8db02c48fa546b81920d7c88654698bae11ec30b5467923a04844fb5465882a175c353881f10421f143b187af0ff6114430c861709ba13541e983d50b4a16842e0827904f6193c3f8c61d0fe20522a31c1ff28c30bf41c8545f8aaa1d043df852f28995176252856d09ce13ac23685450221516e2a79304a8b317840ef54578b4a168c50d540786320c7c58f53f7a7ee04840928930a7ef282c0968918a15b14343e291eb0ca6195426d861f0c520fb455d83b51cb9104620890aca72f08b49cb519581e646529b6c6d926d94cce2809332a577144495d46ed8a0e1bb28dfc509237d1c562808714a3eb14048fa5353813e501a3f9c32527ed09de31c87f284b3096413b535183264d4a9a4d35123bb1a749a444bb8a224772053c4bb014d1ba61d986e8a8a31b14a2854298a9650a29bbc51126ed49d60649274a8ab031474854538a3e45baa28c677063e5132a27c5d726f21a92a26c6350d45512e8a484930faa1fec30d5167897a459a8d4d1a90985512623e83cd08a1511e23385488fcf10543f34fa981f2157c7d4544581f204429ebc41527a14dfe07a937ea1c303d49eb4f919f224384129825d1ed1438684d90e104ae3de2806c4e9050d3f2e1a083a49f2342dc7c8824f21c13c9601985b29cbb144c71a4e399cba38e40b0816d1e491b6e164863b0db64f72763c5a31d8d3e2e9cf8f05047a3b62791d38f0c613b1e2eb80531d8d3a4e2a386969cbb3a4c7e581551f1539162a6900c8f9738bc72e87cb1e460594722544383560ebaa20c311043a0ebaa1fd43d1ff206847e9543d8326066c81d543b868e0eaaa1cc67b0d2d4e4e9c98f52a86f0b1c1d74fa98cf61522733c5191ccd39767178e5d1e9205547d4543581f615229d2c0c509f5427607f8548a0d708b49d24f6b8bb23d767ae906b1ed6090c84e506b847a08ec7bd4f5d9eba41ac1279078a8670d041d554319dd23b3c0a88edca85f07bc7ee542da2c24d62a15c19b1fe91e6623f91d30f32186aa14c4ff0acd509e1a982888997132c1e342e786b6496a172c2e70a6a0b92a12c51f22d5508e4d18cbb02422c42a10ca39283f046c4bb52e78a224b9c8ee541d86760cd45f2541b8246249aa0cc5d715c5505ea08894ea82b048c08f8934a827270419689b0a82304a4507540f824625ba7ebc55b0ab23f5a6f1cde30d8e1b04643540da81a27dc0958ae6a81b04740928a388f4314343d0540b805e502637d872ca80f05dc1155405880600fa9d5d3ab2635500e1a383a4a8032cdc1db8b30a7ff0c744e053fd866a339a702c5b70319378e64586cd191137666ec8e0502a2378a9fdc015005d0cde9fd8ad5066e2e3a9fdc33d06722b1a9f6d17927d918ae2c7861d0c554fe61948325063e2c4a9fbc33b065e2c829fac01727c94fce00b814aa7e34f8449b53ef8b7206329f6c019039a4f929f5cb6716e60cd456153e98ab615742f053e781ae00aa9f2c59702914f8e9f08ad113ea04a449b53e1a7c2047c091891aa7c3288c08d8962a7bf0b7498c53dd8a4a19ba13bc25104aa3df213ac27709be09d206ec0dd01954f6e005813ca7b34f6477a825b1ea14f6612282431da14f5e1a6937ea7ab147c74653d38bba1a929e8c3cd08fa114a9e7c6350d821a829e6c21707494f2e2358473012a12d29e4c5170c5e38d29e3c3b7091643ca9e2c3ff078d4ab628092aca787141c23e8566a4ab19dc92a53c19042208c3d787d708a213542b353bd8bae48e431c9270a76f141c2498818a15f0ffc1e250ada15e40dc30190aca76b16942d18baea757248c09189fca6fb4df4148829314494df6532829d17094cbe0a183391f7146261558295055a2852814d029157a0a4c68c5029852a0ab453a4fb38c6a4c2a7cdc20f0bc5399e05c84ce8fc71fec3ea46b986261b649db91b10d7216c47cd87e28d731ae47338f9b86261b649be4e67862619e436c93b523151ae699786b88fc74ed402546b986261ae47d982ef0cf21b648d187e31cce221444391890c16218c19690849ccf059c0ad8f1c8fc70c4c35c82ef0fc6399c79f8f2b1ea63d5478e81bd277622bc10788968fc70c4c17786b923462214443887f0fc60cac7cd8881041e408a3f1d1b1111a1ae43f184e90db24214366916f11153e6e19582db1102083c7e84e679f66055c733816b1f363ec47d7803b1f5a0b6c07093bd27293ece1778f591f6641d48408feb03320b6c0de8897110e22bc0a8820f20511e8624487a09c7b168c5bd4e2f9c7a059c0ad816f1c5d38f69d5816d02ae38f29d5d3ab1c614efe0a98f8ca77b096c76e4b6190fe16945b04e679cce05b40ab8e3e9ccf3ecc0aa8e66a7773d5416d8f2aa01b1424246900ca773055c0ad8f42a0af19e434b4fd7888612c27a2cfd71e8a06648204f81a0ae4ee47c081a31ee14ee60cf81a12185415e7a29057034a4102806c6cd25f13f269dd88929d87)))) (q (q (ReplayFast.packedGroup 6 0x4184871819f1f2540ee2e2909b2076067c7b4559d8a221764985559b8626108488e804510b6234c156959b114a23c417f88d2ab37426c2e288a4ab33190c1d79441043e16c4aa290b51ede3fec85085a5033221faacbc33d0676311a40dd31b263208b440d9559206110b621685290861562eac5810526320cd49a35595a5e6565433b944d103e1f143b1864f26b2144453a5595820a2afc40d8d1aab2732a45fc8b990b8a04c40fe8f4aa0930cd46128ce31782171417f9048ab23563c7c0924997f228e4612924917d9563eac78335065a346aac7cd51067633b2ac6c9bd066a27c2ac5c10526324d1c9f086770b4a51348c7864cab1310842e54f039c5a3c0aac3c6d920ad5616122906eab070914ac0c2dd19514f7e84a906527be3fdaabfd033048a4082abec219035955ee210804aaacf28e45ef887f184a19dc288929d231e51325c5d567056a0a845c5557983f21f72abbc5a5175955d68c79164a35f18dc8d74e3d8b4a38f21fcc3f9078955ce10983a4aae351e420f556f92ce046c513556d88ba1522ab5c219075d55a61079402aacf288414f8a72a01b13ac80655659576289ca5f8aa2aac7156407d85490096129420f5413a8260cd419d89a4aac32aec1db8aa2aabf42cc7b4816d1ce138b606980d71c593ad685381091d6955764cf820717055516aa28a630556288a814c6432052554453155578916555aaadc2a12635556649881f9149d13962728548aaaf12444eb5555aaaa29d414f8a22aaab0a8415a8b8caaa73fe498c4f039e06034473852ff855a4bfa824c1fd209155461508c98aa9f140c2868d8ca783105423c85dd27821a9aaa6c3992141552e07b82f6a59b16749665549a3464c6aa42c4132909551eaa38335067a3152aa3cd5106623222aa2c2ad056a2e0aaa1d00b1fc6067c79e481b865a030c8bd875f10364d1aaa0c55b07b2459aa9fc2ad28e954f64cf947513d5487e2d4854f076e487a1a2c34522494b1e1da84c1258d54ee284854d0c5244c2a9cc187201554de31a9474aa6b04c47bf5533816218a499c553186662062a97c64f01a64ce2a96c9f9025224eaa95c33509e554a6a92893f2a4f047c4915525824604a44fe525b868a496aa91c0c11b9954860339136aa3f0c4ca69551d86a2019c08a527ba5c64722205c40d24f6102a952c637254944c624483b72262159aa8dc46f08e60f6425a55198c6a1d049685263866a18d433b862924c61a8a8fdc0c723f60a1aa8bc0b90c61464614a9190a987148c8ce803509ee52dca61809d02f5545614a9308aa27187c2c1c5190b05544631484c6aa1f0d1c9e6550da2c245eaa85c34f0d71542617f91d9830e0baa057c51523b102ae26280af015652943c984c3082e10641e883cf0c4a18842bf481ba57e201440d55078626538aa82c3352605540e1899501867e0bbaa7fc2b9043e4542a7ec5bf29f7187c34c54f983ee0c6c2ed83910c321fec3c054f7854e0acc52d54f5a9ee0ca4a7a54f783ee080451454f58c6a1f7451485c52536186aa79ca7d14360bf410d8a30a9e3168c95154ef9a9a34dc65694998c525262a76c5a30b4a256aa03c323063a33c29fcd3f9280e2cbaa75c5db270d53a68e88652a9cf0814100887ea9cb0c54a71c0f722b94a6e3fa87f70e821de4351852b25350d4e07b8353225153862e185c10f85537e28882b30ca51ffe1b088168f4b12442e284310c361e943ff54dd8b464aa6286854f076e18a495448158dae2052a6dc415079a520aa6cc56d09ce11c2a6bc9c31516535608d8b30a9a702ec08151279e964d447ee4ff9a1363fe416e9068a01f0d6c33e900ea10718dc31a8cfea01f03dc8934fed9fda403c84182dd21853fb6a69900505b23fb2a69c2e105b641daa68c9c7299f2a3c08d8b34a99b171430b54cb94f62c8408d89b2a9932cf454b811b139d531e2d7817ea43f140c90f501b824a21927f0c4e309e203a279dcf3b1fc206840c9901a9fc3417c0cd8fe0a98b138c27880eaa3f713a48fd51c98a4600d48e49296a98700d41e485b125f953062a092aea97f0edc2d490f6a97b175c65f54bb8a8e1a0c08154b989de0a1a81ac0c7201a03b21c1c383070a0e2c8274383a07e0e24850437986f20e141bf838b20810de61bc9035071242521bcc38306f240caa03c31d280d52de1e48408a96b02e448654b38a4603a40758039059d52c680b908905ba435a8ccc503233152bea578121025a2c32a57c99f024a24f2a56c5231cce02e41fd80e8a9571244246847b13cd52a6a28867705f608b4a53c81d0ede0ba2a52c4b90a9e1e7a3fec5d7238a186426a87fd0fe9471631a91c48e1f1c3c1f6464d8c9a135c32a54a38916168c38a54a18c6a527e2eb86a7293b45fc9c354998a9e140ca4c549b8c52140c10285a5236f46dc94e54998b460edc90fd21f0ca9464631b919126b14d6e314854f0a06131c983912f0c6e201c9ad8d08a92f031c01982bf01d94e6e1da939aa92b0d8431f80c7057e0a22a49c31d06462692a48cb59291f04844f651a98a1a153c1db86292351522ea458121291b175c4dc548b8bae2c9aa44c9b502422c8a3e0c3c51ccd173e28f809b0ad9164e5a0812113a9160e05c8e42803b18d4281864f0c4209ec00e82788767475c274948885c70d6488d401d8c6a155425c85030a9e1e44329864f0766) (ReplayFast.packedGroup 6 0xcfc8144843856a1a7499d954725be40ec10c8b989037105c0c2818303ce0b7c40d8213041e0f5c07b834122f90f5e31a933b2842171442e83d7108626f242ec6350d3a563419a884389222e642d294e89037105c0c2818305be0c4c21086470cf60bbc1ce86970356462a323c69d26760414aa38842882f061420b82a1020a55248244613aa164d1a20bc18505be041408d9347234626b431b953c830b060c10f81852a8a060c10b821f043a0c4c21084170cf6206a20bc6350d3a060c0f382df2676551c309839d1ff6105c62a8bf9173217642e285a51dc5184e3218ff7082e2e642d285b12149105e31a8677289a207c3e286530b4a21fc0c38b6e830b060c10f8185056a55548d18bc0830b0b7c18986f9030608741898421030a1b648c64185842e08746128c891aa2551c0c38ff7073a3fea0c1c2df06264cec0c28ab70c2624c420b8f83157e060c42e86350922153c25c855701e619dc19a944d103a207c4108823225e52943fd823908261054558940314ea030c0858793009a01f41e584730b9a186430b8647084a130a0c1c63512621244527955900a2176419e87dd0d4e16742d2882114461c0c9458182882f0614309893109220b7c55b8313267610847c08abf1d4a105c42ecfcb1509105e0d7863510ba155c0798677066a513440e881f294a1f1420b86530c9e16942cf85a10c42453c39d801d14ea051c1a38fb8803b0cd433b944d103e1d8c3e28823103a030c00e4ea59262293caac80510bb240dc81e93891d493e0636c86b9069e556481f461385be061455b831326760e941d786d9157e18d47ec804526c245441a08a39015229d452785c503de09dc2ec881d103e208489787c50ff64ce430986471f013f660c282df06260ebc36c8abf0c6a0e9418b8ab70aae2a140798677289a207440f8821294a1f143fd8f811fb2543c8144fd9950a1b6455f8a4f0bb2011451c8ef503de061ca66915508463f627c0d19914c506167c092c9030a0b7c08291512ab64bcc08d953ca5ff27c40fc8c889fbb100c2da4f81830a0b7c0828313075e1b647c082a126360b7c0828313030a0ebc36c8f81074a0c5c99d83471fba4c6496fc55701e619dca26811b01a6207441089eb131644bca5287fb0a9e176499c84c50c8e10942118610a0774cec08294212632171433b944d0236034c40e882113d6262c89787fb0bb207bc96f93389fbb04141898185075e1b649a34f81874a0c5c99d8105268e210e98c83d78c6a02fc2ab80f30cee513408d881d103e208c4f58843225e52943e282390972105420b952f02161e4c312862100360f5a771c6a72376184a3b4c4a3267d0f5ea3f86530b3e0f5a0c2c04505be041418983af0db20e9418b80bf0df206143b4902906e206bc7718ce31932336c65491e3103a207c41187c50ec60072771c6291b66352475acdcd1a291da6210950f0ed218a461b8bdf1952061c0f785cb0b8a3f723b4ccdb183a352464082ad05fe07bc81946f981ee534a0c2c2df06260ebc36c83a5062e4cec0c295890d3219cca5d80a90df2543c8148eb52af11be67c093390f6a1db43a0944d1aa2338c6128c8901e654220c2c2df06260ebc36c933b0d160614a879029207655e20c2cf811dc602a499c87b5225e1d0440392bb030a338c61b8ca90cee1da20c2d339225e201c3de86f9055a51d49d486550c6a007c2ce818517813b8e2a78ee3186e2f7c6548ef5830e1714a174ee381620ab49368eff1dc63bd431a82dd1aa13e066d98cdb1a92320431a86770bb20ab49854eb58b8a42da16fd38b05be187c1898f811d6a03dc33d8e81073a0bd275acf8105be187c95f8313020a562c34d83a3073a3ad497f955327be1714aa3820f28413ad610e821f042e023caa295471d6a419484a85c5048e2f7aac5c4211f02564410e85caa09304149a34f819f0256427c8c051149d3e0618994e31f020b7c30f92bf2b153e061898f91051a0b7c30f92bf0572447c022869b0d320e6c339959320923e0451c8c2510fe1444ab3c6352ace51327c8cf912b23216c08d88409f2301147c8557997be28e45fc8bed2af23092ac5c85b122a234c47888e12af302fc6e64f9185be187c1898f90aacf16941f04f918842172c46988a50b8a3e4216fd38b05bd51de2d19578a6270fec1e242dfaa0e0b7a40dd477073a462a16fc42105be4c4c18986b907321b648d186b9069e190c7a6869d2ace041440d55678db201148c6531385be041418993130db2468c81490a120de4c6416e8ffa9f070c4c7c153138db256627c1c6d9075d0b7e16f95671f060ae4146958a9f070b7cab383131f064bfcabd9312a5ff079caa2821904265084aa392ff0b8a24c455f8a4f092218d42ec929ba5365332989d06f21423dbc1219312aaf70e741405567820a40a4ac7956702364c64aca899eaacf563c8148a632b2a2a129d4c511017e036a7c1c31305be3e0c0d6957aa4930c4c1d24f8386260ebc34582df0b7e0c4c1d28317020a4c649a3900d0c6a19dca268e35103a207c1da87790f8a10b424889310a224bfc32742df8626566c146924907460e6410b95471f06431c84282431952338c5318c3705be18d4ace5249ab360c4c21086432ace3d3488e80452b220e6c92485c52752438c1218f92aacf566c18984210572447402295932092559c2e28f810736)) (q (ReplayFast.packedGroup 6 0x4d6468a49eb88220c4c0c184210c8648644f582c50b623c542d2888a9e2b3c5486e908d2b06406275ac91511a623c498088e09d0b1044189818308420aec8d1950307520c5c4f58eb51d093c460548ff7055642847b7824320dd3ad621082bb06260ebc8d0821f25c612d41e0955721ea435c8589035047642224f5c313075e039c08180990a8e012c0d586968823541c36c818308220aec97982c5051a3b8c2d289eb015202e42698ec90c2613642818eb519b53b2665493091a9127ae1b986d90306104416282bb1dc61694ac7839b07460c4c06686430b6241547889081218207f41038245060604bc3918776803b007466d44d389a6338a208c9eb03063b24208503599b60edc66149ebaaf627aa7fbcbc117762e64281854f24c527ae0c1841113d63b2636c8ec89dc72e645c680c31dc527ae4f5818306260e9418b84110db24544742c0a91d0a52d446985030a9e131c3da912f0e82201c94e8bc109e62e62771cb83178237345c64ec9a5e63b224f5c6d913d64bcc0c184111d9302a474294b511a62384281854f25b527ae0c1841113d63a16a5a862911a527ae0c184111d924b8caa78313074a0d1c8a8831701521b6481a801f00663a146d989eb1b1a320424894769d0b153c26394a30f6a364c699951918d9007664c8ca9053e0072208c1830626039ca5d84211d92190c2088099009606ac31886988823060c18980e72976486421086d90c863b8c8fd84110d32447401f85231d0a03aa208c1830626190c77184210d164d040738643252e026c44585b511a60aac2084ee381ce00e42d7817c9d931b6428c80b9234203ac9b08e85817a245446988f11b9a23825c5c29f1931210e281926c8f4b030c74244d3a5e636cca8a8d1a85bf02e416280e700721f020c1c4210c860b7c0c184d3062645bc37184e909fa146c2b883c108ea1e948d192bf0cf2187c34b86b50b7e17342e58e2b28ae16d430887f90f8a19343258b8b0c6e3fdc53647a588421b8c8b7851b078215c43218843095e1e94a2b85b50082559474a8ee3125201dc764808308c6417487f85d9148e075410790ef24be0cd453e4ee39fee2884013892e8f4b1b8c2b8847522de146c18982671c560f5c1d481e704260c5c3d28a47154628c42ec86350b8a4a6a3d2c5a31dc640ec2a783b70f4a28a43ee8a3ca07729343ee8aba9dc724d43ee891e90871084371916f0a360f0427e86431d4a515c2da956510860a347c0861315063fdc53e484388420c4c371916f0a360f0475286430b6a5594a2b8571094a11d41eb94410752079c10b925f062e1f744218a4d297e291a752c267043e0f5a715c2672ad52eae10187a49037009c7434647876e122c2d185030aae03cc33b944d103a207c4108823294a47ac3fd823908260fb41f883cb09ba38ac08544d38842190c40d916f0dc6146c1e08bab051a099c7c080411dc6046c32185b50a2253b487b84d32052184c1db89b489a7191c26989da975745bc28d86e30ae211d432183d71d4a01042da8bab023653b2752c31307520c5c0f3842107820864109925f231a046c2888ea5207626247ec8971130a26d42ec9255237653324c4c9d5269a262281dd0ab1ff640a41db8971130a061c4da502993aa26ec7c1c5a30c253a964ed897b131e27b450f89c09c4316948e2481b9f06206a5d5d0b501ae3a5240dd13f0a22108432183130dc60f5c1e1857107564dec14682671f0211d418b85b51dc6388425c854f1fee206c2d28ea5198e184c650481b8aae2e4c5d5881b1761388632185b50a2238846c88d31175a404e2d286129c4302fc2d1905d1c42404c05f85110aae18d43099367254d404e2d18511177a36a401481f3249632141a392fa9fef168c8ea4fd981a6035ca514fcb8c6a54fa7dcc2ad29313e0e371809d0ae1287e1db8187202921761db8a829087155c5108a17143e289c25c854f103703cc33b84150a6e5132323c11b12cd134e2d480291d2902ae33b8335289a207440f912f01550f5e18986e3075d060e16f933b03060a3413383d714463e042d28a850c262afc35c839909a5184e31a8677066a4792269d33b051a099c7c08a8509a6293c55f8f830d71134e51185a50c8607cc2698abf07c318d41f0925489a71b6442e43d785be3e0426981831086079c16f8267051a0414323820f07ae184a323c4d303060a3416f86471f71134e0c1884307320e8c05f82df04ce0a3499d821d042e3e0435c84d3103630946a8901319113ee616f818304ce0a3440d93e12092468c95f861f257620143af80bf020a046c98d91af1315210e16f88431f030c1c37c484385be060c146933b108618d47c08d4928ea32a27c0c63504ce0a3433b8335289a207c3e286530b4a2eeca3a8b8289a718d434e95471f0231545cc85d90b4a134a7c0c6350aae03cc33b944d103a207c41187c50472194c08585a5276a01345b78bbb00b65294a428bb89087060c16f933b10863e047c1c643068e4eb27c0c2670d7236cc5e08ce31d4b18a405893312539210e0c182df04ce206c421839b0c863a94771d1a327593a963218bc1191216940f9885d8b624172421c6430d722f0464485a503e616c482a481b862e1ae4aa341838306216a20bc5c50c35061610c804a8307060c0c2881b056a105c10993e0882f206c20b818503060b7c189884305de) (q (ReplayFast.packedGroup 6 0x297e0558856884718d407983350cee184ca26881d103e1dbc3e2864b04a60904174437f803a1ecc77f80ab06fe108c4134537861a538a269c55701e614da211c0ab084244fc21186790dae45ac9c7857109d213f423a88150d6a0c5c2e68a5f15362a7452d8a6129ee134c53e4a61808a47ea269c4d31fee200c52384db0ffe4664a168a6c89a703cc3d684d30ec6016c9ac8a470ffe29b252fc5a314e20a9c52f8415079a11443d691eb07da0edc5304a718b4629c420a83cd0c2211442df87ad0d261f148e64a71955e526452f4423815644fc2118aa3153618d4194847b0bae1a9c41087fb008a28c4463c2012999108e05585a30916108c4638045243202a472e829b156a53d4a398a711f7229ca55acabb156a3ee61e691f49cbb122c2d1850d1f7246bc5578a37125f08048e248c7918e0a9c533848b14ae536c52f48c78b4614344638fb8884702ac21084bd026e108c022867b2ac64862211c48b08460a9c52f8a5729b6299a211c48b0b46143421188c78c6a184c8b288c71501108e2d18a8914ce0c74856877f28fa011451e438b878a39721bfc0ab06fe108c055837f071624bc49a863528f224a42d192a912410e2e055837f0716249433d84bd0842486409b94e52ac50e2e1c5893508471b5c33c864328f245ac9c78571125213a427e892f08ea168c1db86b50b9a177c48f81f7206a1fe48a29298871718d4a28881f0f8a51e44949165054e24821bfc0ab26f61b5c25290c1227e10843218423061a0f0c828838b070a0dfca7b85a30916434486490450b6a0edc10a903aa0a34864054804501564dec36b913f21824ddc82885a3091646bc55d8a370c6a414e2e2820129d1414690c80a901564dec36b913f21822a7455186352612296a211c0ab26f61b5c860913f084629f45418a890b4618d49548a56884702ac89f8105063a108c1c5905129ee12942b684e726f61b5c89f90c120a601a423885cd206a01143fa87f70e82514455d9561147a153c2e29268a0a7168c210836d20760edc1e090e8a0a3122ca7b4423863a03cc05584a50ada139c9bd86d7227e43049bb8557020a108c8288a9d154612e42a794510c2614dc412945708261e14236947d00d228c4523836d043607dc8295051a6f61b5c89f90c126ee168c3098fb9957652645334423863a03cc9bb8557020a10842458a9d154612e42a794510c2614dc41285a50c1a104c2118785072211b4a79806907860db48284eff803a1ecc05589271dfe4a5c5474effa27e2a2c24585a3082a0f3477f8a970cf21b5c8b58fb909d24dc49154effa27e2a2c1e684150916168c2eb8eff24554a5e055913f1516168c860937b15221b5c54b863525522962945c51b094215ca93cc49124c7014ca4f52598b7e10ba881c4c30f7244bc8a08807220548b62d2864ca3f71b5c33e830d231547562d184baa377144c721473b855a0a8464746e982921ba439d442d876a10b28d7c54f0b464c148fa912f09b6201c8b2518d81524862055c0ab29c60c34055c11d0155429640291649d932f645ee85a3091645941db880a815702ac76482ad193d3b260558105193e42946958ec92995429605581050c6a51d469285132996319631a913f1a3e15b425291651a46231e40287a9247102ae63282ad054203cc05f8c8f01561b5c3ff8c2d214a231c8a7c11b1329231e9bd8f11196502ae4638cbb0cee0cd408d944d132a208489f87af195e48e40558cb3218232d2632cc650dae3b24916811b0ade26544e4949913853b2633c86d70a2244fc9bd91d7271e15c427484750d6a17347dc914f231a105476486110b4632ba8c6ccb32932355a8a7cd591ad6168c20a86109f7316fc2e28697062a226a632cc6501e602fc2888105023653244ca86350cee0cd43099475289a16744e4881d103e208428981370ef21f143fd84750c9e187c2d185a51c6a535c4ac83b528f20feca6885d71e22260c7dc94cd113608340bf4fb98c0610b2632d13f18ca3ee46578d592a6e357a7dcc5110b46184c65d8fb91ae9319689f80f3017e14442898137094a31946af8d570c6a19dc19a86130bae5134788859d0b4a4c2c40f8c5b173a187c38882151c8602a40bf801f2751319609b84a508ea144c28885a30c2635bc20a83cd21fe1eb43fc8ff708a2114c0268c651dfe186a632c5cd03ce078463250ff8f8a47ac32a927907d91e6e31f83610d7902ae1db854f097203cc05f85110aae18d405547138f361c4a87ac63f0d6943062528136a163064c7bf50a5993e0cc461650898c6e0a6c3274037806e16ba840c4152949415619483231a3527ae18e89ea86af0d5c17a5049823a23fa81ac5a30916186229bc6770a6e51423d9c7b31e293fde23d805b29d51ece08e885a89a71eb43d987c50e42134c8cc4f15803a23fa788c47b00b6042c92c94ea8c23184491587f909b64aaa77fc5c51dc7011444d4ec9882a1444a3a86290162136c99c84511d0b1ebc3dc4ca7994e349c1948d50994f0c7419a8d7893d70c8c67644d389be042a0c1d3d91ec6418c1248efe803b060ca29801c8823337c6608ca70a1a184a00ec31329c6060c4f580b91d0a10441898643268a02a4979958f09a6007414682c51d923b8c33b85a5289a184c40f85030ec63c5466d401d8152134c08283a9075e0dc40d782131dc63c4400e4f15a612) (ReplayFast.packedGroup 6 0xbcc14d82a70f660ac41a9865519220dfc131851f0ada134c31a84750842264425786470b4610c4646465586fe098c28f856d0f660bcc158829b054e0d4c26984750caa1294a4b8b7f25662dea32ac37f04c60bcc146851f018e03b400f80eb01521ecc158829b054e0d4ca518121132d134e146851f193a331c06380eb01da02a400f94a286a7098c1bf913f28f20d4c31a832909a64b8c4c892791929134e5bf927912a50d4e5c392e319390bce281837f04c6147c2b6847509a6129417986550c520d4c95985a3235e184c05487bfa43232921a9c37f04c60d4c28f856d09a612ac25282f30caa18a419486350a0612fc23a88cb192232fca5e949f0d4e016c40f94650f8a47ac02282011d91195617983290c6a0dfc131851f0ada134c25284ab0a9e140c23a835713d10bce1bf82630f66147c2b684d3094a12ac1a985030972155c17994990b461efc64e8cd9017a18dc48642f38a0612fc25c8d8b198e34249ad86370646030c05480452432302417994ee89a7140c1bf82630a3e15b423a86550c52134c5dd812114bd2eee32a86290f6604844d144d38caa18a430f87b30a9e12e41bf82630a3e15b423a801d28f22eec31a83290242266c20a85d709a61a9c4c9881d061a19ec3bc8c1da4b21a625ddc105284519563d9854f0a060dfc131851f0ada11d4082865506ae2eec31a926d0c9e02a440292190e825144a444bbb8242276a32ac54f0a06098c08294790caa18d4194926d0c9e02a440292190e821a9ca28948a8cab1ecc1a9854f0a0604844d8930f134649b432780a9100a48643af935913810d4e3d9850306fe098c28f856d08ea031c1a984ab094a525c32a86291c7a1efc31a83290c26194c40287410d4e175ca5e8ca508630c3421847bf8a3e15b4255850308ea1efc663465586fe098c3d9851f0ada0d4c2559497094a153c281847506ae195431a832913d349b432780a9100a48643a086a728a2175c697465586ae140c5d886550b8a011460443538f66140c1bf82630a3e15b423a812106a618a44d189e914bf265c2d191af0c2602a490c899293d3147c2b6847525c651e44a9899b040a38821a9c12106fe098c3d9854f0a06147c2b6847506ae0d4c4ed863524da193c054880524321d04a2889b486a704841bf82630f66153c281851f0ada11d4971947906a618d4194926d0c9e02a440292190e821a9ca28948c86a7140c4d189e912ce081432a949b253a17142ed881112f6263c3c2835313820c7417d839093d7265414a89a6921b0f3495347bfa35e02a42e780e88cab08142d286548f67098ca12837e86af153c1db85a306ad098e13181211e29130e281854f098519568e886548eb3169410391b6889f0a5431a85030a9e4634936435b85f608b4831868d20dd098e131884086af143488142638f66098c46942f381e611ec2ab947d04021dec3c083810f7e1fec085844f2999098e1bf8263003a108432182f3239202e41ab82cf29850d5e1bf8643003a098c17991c901523c54153867906ae140c2a78629098e44bc403835b0eb20bde07b830d05ed0d6e022835a8eb34a745cc435b8a9e131c3de8785063a0beca73839086af0dfc2108263006a190c00e82f3239202e42918d931e2a19e46d2804506b6352407b830d06ad0d6e5dd82a7183a07ec72e87810ff6169423d841685e73c54153837f04c6007497182f306b602a44868503260e18dc470435b803a0dfc78a826325c60bcc15380350a46011490c80e91dfe27ac05e835b0c6e4664984880510221d7c3c2917b04f22fe4122947a86b74b8c47042f3854e190c05c87e1008a486405e89eb11e2238475a88a484c7234c1318f15054e0dfc52f80b92a9e02a4179854f0c52131c8978807276a1932179c2631e2a0dfc52f80b9008a36345dd85a90c863074828830102620c342da8f7684c73c54153837f14be02e4aa780a920a6098c98386371f71098e6c68d1504c6011460e4263864618dc15386790602098c6a480f7061a45944088785072207ac179835b1901098e18080c306460a9c8bd822d272e1d843af87590ef6098c0c98390a0a70dfc063863f20770afc1434a5f9e2a0dfc81d8a5f08420dfc3e0954f207648640228f1519862f7c6548cdb076e414c5578b830b5207ec72e877f0f8a47ac32984db09160fb2829cc990c6e168c2459052a0770dfc90c80451e2a108415387c12a9e40ec55790510c5242b490f8c051a6607ec72e877f0f8a4a72856c2a729322eba828c2a71b1a30746a48bbb0b5207ec72e87810ff6122c20b503b854e27ac77f8fb90c6e030c8d491992a1a34ca7dcd4991a093bfe4f582a7183a352468a80c31d6b45ec3af877b28f929b63af8a6c9cbb0c74a3047b38f66234a6c9c3d9094652da55ad451153b0624a3e4a5f851a0ac49468b828f673c5442082a706fe00742108a5f153a245431a8ab50c8648643d94ab581524c244864a9d884200741bf8a5f054e2a7431a8ab51b1a4664984880501521d0490c94511a652ad61bf8421003a297c54e8635054e46a44864aaf857e4a3254ec2a71b6652646c94a5f8c8602e490c87c10f6749ec75a437f803a1ecc52f837e94e746b40e84a718f8a4662536c8052331297e0908a5e8f4715bc54544318cf60edc2a78503243202a498287b9225e1e8c403843129fa192a323c3350c8d))))) (q (q (q (ReplayFast.packedGroup 6 0x49400e9425008e17525c8cb910ac20474674801d008e2872674c11d15320f743218b910b6a15842d482b1003a011402382d514ba28cc0988f66977b00740238aac90bb217453f4ba9854e0ac41598a1295332a64674851f175244fca1293d50ac214dca4b8bbd003a34b46c28d0101e652a465e4ba999d22a6428f856d094a11d489f942527aa1584022801d0f822ffc6bf8ba90ba236146be81fb0a060ac48e24d1185360a9c6484a6d8c6e29b49ac4ce9824a00746744d098a0618a48c84d038c522dfa674c047120d339e0238d3c99830ca4a034c978fc618625dec31d065234da54ccb91227e158408e801d008e2a625d6c6290c6a4804a284815a2d613a440a4b81803a2e025cfc15927e92e46092801d023a2e060238aa896ff08142d28622954f169410286189537007c05480e694e30a3432949ed894a15b24f5d14123a526766578b79133a323a1abc5db06ad27a606d91c723a526ee23f83cd00b626ea4f2c511054218dc95349d58926120c69749c9903e1f1432549bb8662176c96949ab891646ba4cec50d2521262622083c292c312a409b4911804233a2486c021154d19561db8655119711dc94947b3841207dc48f475999a2508c67193d514cd191e092811d1551189e8e182d08c4744e432645d5824a241a2e8c5a50b462ea22c9c49d28de487221dc43b1ccd15fe24e856c89a7147c2b6444f8a124be21bfc4b90c6e030c48643578c321ec422b42f385e6121c24b8a9a85e724a423f892c84c7168c28687c521fe136c8b2422f89160d5a083c0a92965016614d82a70566295200ec421003a0dfc131851f0ada008402c8e6701724c4c07480bd018e509490c890311ce236c6e688c480b30084179826306fe007465a85371a4a50946ba8635066a01646ac850d014f168c2114059a27e51e44e492791ad5015e155922c80430bcc1bf82630a3e15b423a84210042029ca1281070f824bec02c84a50a6e08bc02b844f19be33049598cd2889f030c9ac8dcd0ebe42946c840579a9a015c698422f9a2e340c9598d1080b310841bf82630a3e15b41798021014e041c3e09425020a0162083c37f04c6147c0109425238644fc08380b924de4864078822f08230484419422f824220d44239493295220da083c37f04c651e489f851f0ada0bcc010942508ea041497d810701861d6429b8121292237344dd41079a2e34444d5832924c5029e146829b054e325c73380b90f820fec073402185e60dfc131851f0842134c3e0844f06fe098ca1284210a3e134c3e082f3020a0084a4b80598a6e164c2868121205227b2010c37f04c65094210851f018e134c3e082f30ada11d432387b3094a14dc20888cb00b22ef4102802080b314343098057a566350a010c50d177a36a44888d4d082a0f34079831d05f60e443bd877f0f521f148f58453100619348e98059020e015c2e885d50c4e188c00f80210afe03a411780a9014d232e3238d87175a364420a82050ff91ece3d99473024227b44ea850d20511ece09089ed12c20ca41028988889f0a9c22794970eb304844ce46478b4655da269c37f018e0bcc131851f0ada11d489f947925c652b422786470242258426989e48c8f0dfc131942505e6523a227c2b1054e2e02218c33b27f90bce17987b306fe098c28f856d08ea007446590830eb227a44f58a71191e32bc19d85a308624ef464f8cb3094a191c2274a71852a537467949eb803a1ecc17988cb0eb227a41bf82632106140c28f856d08ea2dfc0549219172219dc19a86130d46168c40f8a71195d27a68418cbb29ba357a3acc01d04c61ecc17988cb210644fca3c875913d627a4684829519ee49e418b833519ce297e07b917c93d332ec14a8cfe8eb30dfc1319479227e00743d982f31196420c281851f13d2113c68487590c524c248cc80390152201c0749219225e130c1da92fd0b3a184c6738b9f1a45113e4ca89a70c52030c6e6844f13651d6600e837f04c61ecc17988cb2106140c28f856d08ea342498480a924321d6452f4d09991e32cc5cfc33b24f127a61319479227e00743d982f31196420c65d8cff139e35bc984805301524e4490c8d2a91970bcc1bf82630a3e15b400e80c713d20a3407580ed0152007c46584ab292e3422465c37f04c6031c28f89e9051a03b400f80eb01520bcc2a785030ada11d400e8b9f1196528c6578629098e1ed43dc87410e063454a958d1e9a2b270ca398c5b00a207e40454d09a94631925cfc37f04c6147c4f482f30f6615b423a801d28f24b8c6848537173e1d644ca82ab12b12e7e5cf82ab1965342665d82ab174d319665782ab173927a6179850306fe098c28f856d08ea0074465863513d212aca4b8b7f015248646848c6493d3232c31a837f018e0bcc28182630a3e15b423a801d13d22dfc054921901d60afc5c88d098c262eee2d285a317392e4668f9499193d2dfe2819307235e32ba4f4c01d04c60dfc28f856d05e6232c281847528f24b8c4f48a5f0eb2256480989b28eb3175c31a850324f20cd464f8b910c521d6252fcd2320262e7a4f4c01d05e6232c31a8503243251cc0549307132a32cc616833d24f1232e3d9801d05e6240a32ace850985134e20a82050b4a1ff21a9c12113610bce3d9837f04c6147c2b6847505e60ac414d82a706a6134c32a8c91119612949598c949197) (ReplayFast.packedGroup 6 0x23401f4eb58a1a4a8a742c3cd22210f7e28783de9cbb11ec9594e4388fe4b9271ec6c7276d1c6e240871a9c6f18e495a4e218a064c326d2d2770d75367626d86a88a2f145c370862f220d366e27392509b1b1b4c4e64d878da61b1c4e74d85817213426bfc5a7289535f635384db289d358e2eb8c7c9a931b1c6bd47d9853a1f626a1c6c71581350689581d90fd92ef627f8bbc94db14245364d3b8c7e0d84145473b8e76296414a8a6a9a6f0a9c1598a5c9a5f0a9c1598a669a2f42ac1f490b499270edc71b47e9809a1fa2632c52323f12ef630f9334976f124c24c89c2973b031c81d4b79857e509a557d113254a2962538c629254929b62a595108507156c141499d888610f423547ed883a126c95047dd868e0ae495e4611830e07421f6c5a328950ed65db881c80af011c3f680210aae0fb402b83b50a1a1f746b28d630a3e50942b684b91ad211d425286351ac20f342eb94f1249d08be314822e876b0fb401083b5227e00746aa405787da1fb40108519133a015c30887dd1aca33d4a128137052a35a423a84a50676098c6b087ad103e0f34a2747dd87da0072308c7ed076a44fc3e040578fda2ef402b430b83e61f7202bc7ed0a32525c01083ed133a0ed4a12913f026e357c6aa8b9d18ca11d425286350b4a355c2eb84150ffa07f444d861109aa200ca41926524561eb468f86730b7e1f1418594fb00ad18465ce8c650b4a1ff40fe889b03ce175c30986111a3e16fc18581ac933b146465b8cb1284a44fc09b8cbb195e11d425292b319650fb6010850919260fb44ce8a7119ea358c31b829514d929c64ce83ed192615841da8509004212242a6953b0ace33e43e98637052a4d0a4cec3ed192615841da83dd0a121fb40108cb1196a323c244854d245e18dc2b380a90fa61f144ce928d051a45921f6c02111f215841da8c9300421fb41f6953b11f90fb62848cb1196a12242a6922f076e159c05487d3155e1f148f58b790b520fb453883f0992715841da87ed177b0f743e04ba18bae49c44014a998c6a4c2447e44c38a9a4f021dac021153200843f683b5006a23da1dac3b5098529b63148a6d261a463469044c3804223e220bc5090a9618a48cd8056876b1fb4010841717422ef468b854d0a12008424685670f9e1d7c1da80a90986324c8df88c4992732d49ac85371a49130e64791bf19f10ed6284854d091a159c3e987c50fa21de43e7875f0fda0084321928d29660a3426186370ca6167497e83b50fda148c28486370ca6167490480210a6e011444d8c9326b2466469244c38fa61f143e8912f191e33e431484c32736193268bccaf19e6356431b82950c5239125dec0210fda105c5d087ed01721fb428c8021251a390c146861f1c8a18dc46d4ba1a5c6525c5578caf0a3202a45de91bf1ab1105e2a680211a2e34bc284854d091a159c3ea87fb0c861fb429191cb015200845d091bf082e2de25d0c0211742105e2d284169a5f14246578b9d1ab22ef43148567031e015a68bc7ed0c86146405c91ca9a2b19dc6744d0f89d24a02538c01f09b629c40734d038b4a477a62dc48d2a092ece7fb8cf30ffe316a552cfd928fd298624592390bae10541e687ad24ca14bc3c947ed94c2011c01088570042155c05f8511154a44fc0558d551ad2168c31a8bb31a4219ec90c80f7015232c41569165100a1ea43f693571ac51fb689f8d550ab212f409b90c10a9211d46b084130fd92ece0108511084632c2530c0470cf200845d98561227e1b5c8b5881514c200749c7857126f613a418b8cb1151a358c6aa8d211ac211d435a82ad017e03cc1e685cd14da4b4c67a805b0ffe3172552c0211549324e6588cb30a9a17149034bbd892612346aa4bb78ede0baa5d9c02117222a6220bcee303fa105a5c8c11f10ad28665c88a19055629625c8c2ad056a2de2552c11f153300746b2491181524a52323c4a52229175614d82b314e90dfe0fb87dc804317543238125003a008414d82a7008e2e42010c537024a191c2ea8a9900422a942d18047003a14341ee8bb30a3e525c2b687c1094a0dfc2118d0f14da36721bfc50d0aae244469d837f1a712ece6d086131a792a9601081250c8e175454c9425008e00741ee8d3d0b460c7417d8aa51a1618dc9ac916122c92a96a4a87c118e6366c0fb8d148043049400e8647019a2a64286810500421d6455293d51f0632a2552c50d0b462a92010d42500412e466668c931703147ca4b4aa59946184c66846479532191c1538125023a00740238a5c8c8f049408e801d0c8e01145de8047146618d41948a5d0602080489c9164921b18a410086228c8f0474092801d0c8e2e445c0804714c1191e2d18047024a007408e864714ba1b5c17d938f0ae24dec4868475154a29b4a7c8a6f0ffe29225c8ca8514fe1b5c9b54021808e0084666492f8b4647ba2eac5d517222a6428683dd024a340c9ea851f284a15b423a84a5003a24bc5bec2a716f924be022801d10fe17445db892f1765345631486229a0700740238bb499cf00745da45d58a6e17546738b909a030edca404ce7824a0ac454c85a90a1a007468086350652184c32988050e821a9c67393d50a3e15b42eb84a51a713406092801d05622a641ee8d1527aa34046a08cd10f820bec6818d9c9a2b049448a4d01863a0ca400e8d4099d318d48f245d59722)) (q (ReplayFast.packedGroup 6 0x4d5e10783aea68b03d4a8f533b845a529c8f1445989b6116299ac4750ae14cc60269250a64f03d42ac916b0dae138c27484eb252e44da989c1f726994c368db87ce86ab0d54909530b81924432982c67b01ee4c1254ec31f0d920a3c54e91e2a60f1b8483e8f7f047a0b248505305a2ee445297ed0e31efe4bee0cd900aa58b4b1435e52f98192044a97bc09d03b2118c038515fa2be460235dc63b0d754b9635681db0bcd4b7e21383e707713df60c885ca87eb0fd42da4f5f897e18c26a4cd490d9e1b343608d789e1b4fb409f4efb873208a20d4c1a90455340625c8d009db33b6496f8f0d04ba090c77d4ed99db209147be824d1ea50916122825f1ebd3b667678ed3048e3b62786d2df1dee092c78652df84c2096c124907aa45700ec909806e8803199c20085b4a30b0034915802e8e8f010c8c2805f0dfe1d1a96dc587027d4af60a9813ea5770d349b452b58a3645ba959c33927794aae3a087a90bae46dc0848d7ca54701ac90652a18ef210aa94ec0b926c14a6e23d949ea5330e4c16852978cf2511c35a5293a8ce049c08e8938a5234a4412a824920dd4a46783823d1df94a060aa81651f5549eea578b03132a048c65b527994c624840968a58a4ef496420584b4a4e326f4993899ea4db4fdc500941b152549a6934926d1db609147b0526d84b6090c77e52699efe3c3c124907ca4c739fc1f490cea4b3148428e84b49a93352436486d31b6d35266a48d76974311ec5d0525188f65282927cad1177e2e345c1922fa7222e62182c341060948b62a6921ea457502409952258c6a391290fc50925ed48268a9871727e615f411b4c9d8c6a18dc64e418f8a12168c8a4818f0c9548060628e50a3f74dcc45551efa4260d4498a51df82862e0a7cecfb71f3a066478f442b876e10aa8e6c0f301860cb4085509f8b0a1e1c845c3b920db1e243994e5ba88e4b1236dce5b0db62f5a736c89b1cda049c4b4804714c139b644d812b17a51b6e2558bd10a061b0437191d70ade13ac5e585a31d222f2433b914d221a2f1c18b82a119d112ae09b938f0dc6226c36d8bcb095625a4090812715ae28a406294ac8db74e3c371889b026e11d428984bd0d82156431a86db14522f141538263103e51445e4867b1cda2b5c010812112d139b606280f91fee51142a486a708ba175c5e746db826e11d428986c10c6a0acc08e826315ae207ca288bc90de22f1c19286a70bae2f3c252866d824e25a2335c66b1ebe41ec127906c8cd719ac7be823d213d19ae11d82431ed9132e265866b0d0a0c4c35f82c907521494336855d0db64a1c1a78e6d0bc93dae4348123106539b635f83af0356172c20e8e6d02ee039c07684f1286939b602382249a1f0bfc0c38fe68cdb0c4c265866b0d0a552c35f82c907520ebc8e190b30cda23c4687820f068e084c45288e123be222a687c9150bc63dac45d466d8d7e19ac18984cb0d0a552c16483af0d8e19b480991fb211519b635f83a9075e0d3410b91ee8cd7132c18986bf05920ea41d7852523864afc736866d0cd6343c8e685ad006a06ac11285cb03ae0d346a090b31eba47bc48a85d7121547be363887d0246211a8e6c525059216cc109817724fa4742845c1ab2399132e18986bf05920ea41d7852523861a6c34b91150a7e19e4265820f043a08648e880c5226e03b4764807123f2195c2f1908aa3b70a440a1822d1f59422e84590b391a61b1c46b508b9eba17b42f990d9216608ec84544cb8d7e0c4c16483af0d361a5c2a381030752445433c85430a4a470c8ed91ef229a03141a6913701da023c112804b00e200e4265844708c647ec36388bb1ed6234a8fdc8e5117e235c47a818705fe08b47f351ef8d7e0b241d483af23a2075c1a38217042647ec900920923de2cbe5978123138147be7ae85ed05fe47bc7e18b8f213609ac83b52099346048c58852019aa22f048f78ce2a3f70b2436391fb195233b45cc8f5d02620a442f68f68a3f70b248fd8b8d170608b47ae82ff0bda41da8fdc2c911a647be7ae82ff026217b47bc506b826241aa8f2c2ff045a04c47a951df82620bfc1488f62a3b71afc18986970cf247328e8d01306e1473635f91c3239322948e3c6c7115146de3d487412155193e28882b30c9d46be36e938ea3370aec8d04577a4261d741c98576a323050c0e9446f80da11ba8c6c5250cd945f600c81b902913b46768824d1ed945ee07a8114a2c319e436b869480b30dcc02c910aa28b18e413d51158cf60c3434b4305841e0c141d251118c721b2c40c51038cf21a4a87fd561155943a619392d8a0a303149129050a15b0dcc36280569e9b3d3416850ab88ae115426d924ca14b019ca2e508385764672829c6a722fe1162828c0c5022d40ee1218fa2976f01d45db84971ab540a63178e6ca0270b24063863d050d29868098bd70d8218d45e6913f179640a45148a61179e129409b8aa517a12986286848b0d8218d42aa94db079a29845e48ba1017a02fc18b911b15ad40a689f8bcb0d82147c72e856d094a2f3a809cbcd0dae50948b58679271e4dbc9bb84e90ae22f445e586b508ea12942d183b70b9a2f3c46583cd23b519562e686549fef0c5c18f911b17913f6608f8a289f730d4435c4f83818e3d9e31e82c3050d3c569d682d087671b5c1d94cc199824fe277fc4ff26693b8e280945a9d93) (q (ReplayFast.packedGroup 6 0x208441287af0f0a114ca31841517be012466647a1883612541bf80c5226e013490983170f423ea43e487e1008e1efc66a8ce1186e330c66686350bba0f3420a90528f7f484c18b837f092a3ea43e08c95018a44dc02684ff0f7e335c6678ccb19891efe2a584ff092a031489b804d24260c5c31a8cbd199232fc24488190cee1efa65eccbd186230bc665c47927ae49fc9d14cbda49a511465e4c959996337466d8cd3186a18d426147e1892a031403891368f93125406287e1226d1e863e487a1092a031489b80f50fc2331c0968997008e02347f08c948fc347a403847a1a4261e841b188d68f431f2424a80c5226e01c407a80c5226e106c24a8047011a1f847f08c9519b2339466887a119bd32562af8679290d106e3e48c95018a44dca248bcf00ca106c4d15449818a44dc24a80712787031429280e924df023489b4c9587fa484c34e8c951a2146e6096899a992b23143e480c5226e019464a47c986fe234a24ac37f11a61f2424a86cb0d86235426588c49a2348649c683688c231d8c8dc44959a221f24062913700ce01ac0269213062e20cc45588c1025a2314a2a88c323c6208441191ab0fae15dc4689429092a123c04488c9119a1fb402485cd0c22224a2bbc0b90a3215da688c0c5226e019c1bf8d11192a234a7d4c6cb0d8a3382705c12d132d34469098349118932960628e5111ad328609689a2992b04b44194c918a460a3414b80ed0072220a3e4c0c5226e019c1bf921311ae234c4198351025a23123dbc12d1341115606291370a4a1edc07482cb1d91106e0968cba86ff509446b84d32386031489b921306fe11543e48c33093a4b9420d8cd29867470c28f80f5017249ba3e4c45506fe1f04468445586fe1ca446a91c30d7e134c0629137009a484c18b91cf28f252b4665925119a50dfe1bf91cf119a0314394837f28f223548e186bf226e0134909831724a2233a1bfc72911aa134c1bf849d28924f0c40e80a9225e512a1bfc72911aa140c269847523861afc9098317018a44dca2992e5083632fc65985a306fe30cca358359192a329414d8d148837514c39488d50c6a134c23a91c30d7e50940629137009a484c18b944f103e208441287630f5e46ac3fd878524a2175c22b845509ba0f341ea8413083632bc65e8aa727aa265c10486170c321f241ac80491f52089c70547c98b0232bc026831719423244617836903a607441349215030e1ccc3e485c699230c5ca3581d5192234447ef827905ba0e42a27c635062e175c353544b893a12844668ee311915126062913700d6470c35f942528a6235c46288ab0c6a43a29e1d0a501ea040c18a804aa49b4f0c2ee87cf0f521d049269448887312f431793c90d2610e41e253818f6a1ea44654da5a7023692a13c5ad284d51163658327098550d61118045045150be08091baa85b1afc8e154278a42103aa11c4630bcd5086a10833106662b52a10cac9067a2e6aa0dc9670d821b1c446872912c550264a88b6f024604a456192131421501ea038333067a0ce4564914d1711501e5b9896717822e6c091832b15aa45345c754038afa052a8b1c5970b7207048b1457ba2a644141c3857b23014ff60bb83f70b654fe60ba85b2a7ef400c7e081bf1d754fb636286350d4d4f86872900b03823f1a08cc36500d61af42a1854708e613dc08c4843854e18d43628629108544ce01c9132a7bf18a415688428fdf16943f751c5890e47129ecc5a30c454b8658283b716154146074817301d53fde2a788429cdb0314088435780aa0d5a6c1c71b02152f4e46288f7120223e43e0822f11f92f460fe820312b12f3e1b292129797250c00e89c4805b1e3c37e802c978b03d44374a618b4e2762403cd73076e35723fcc5d1111a169c6c146e581ea01ba36dc45b083d19b631a919889570434ab6442b97a60d561aa8a29095619b49b591d712d214742158bd48cdb12ac1aa8a290db62f5428e86e51d1a19b444d46db86aa28a43718e6c89570d54514872917aa29844b4842b824e046c44d86db15ad0d561aa872917a90d56215835512d110ae9ea8a6086ab0d545e3851f23ae514c44d86d717ae0c9414d86bf0ada18dc2158bcb0942473c0908bcf179a2b5c928804d20a110ae10484ab17a2140c23a85a322ca47146748807179e14ac2988779093a10ac5e643558e522f5428f945311360d548e78e8d0ff22f2c4b48bc5004e21fa1aac72917aa29844b4851f23ae1afc3948bd5018e1b5c8b78bd7113618d42558bc517a221fc28185a5056204843298ad706aa20147fb92e117911fe628f91d70d7e15b423a872917aa473c746849d179625a45e7850d0b460f341f791eb0ff21b5c8b78bd71136175c1048618978b2f14a128bd6978b4b8c5e5850d018e147c15f80eb015203b400f89690d8a082425584970b462f44a518bcd0ada12745e78bc5054e471221fc43f07894f060478110a6a34f049aa93511fa94f067a18f79032e3cba9dbc29d0046036a9dad0a11efe054c7e349c98c6a2724a95415d82d2057479053ad848e19aa9cdc25d1ea14e5e9cb824104ae3d4a9cbcf630496418a969c3cd0902014c96952af806a037c957409381c2024a9b8c00b27e645e409e409382e6024c01d418f8d8e18d40c74285818e0a128a8c2bb22a14da637083a8a6cf0a848b25361836209ea9adc34d0749) (ReplayFast.packedGroup 6 0x28aa66dc14319b5204e0a186279f323e9416e8fa28b5316a431382c911363ec4a128e808c4f1afc2d48fb10e5219e431382bd000a503444d46278c4e16a47d882cd10261ca48c651719096382608f88649bbf047c56c4dd39c12374c0ab8dde9f631afc8e491470b513ea636588a89c17047c51647778d8e28f207cc67b068603e418482f48b531ddc2d488a499bf048c4bc4cdb86563ec266ac8a50eef1b344534723945a030c4fb45a98d7e16a431391c305a51b463608c1286071b04604412f90fe0edc86583030eee1c8c36891c1005204ba368c3b71d0e026c020465d876e3a1a2d4c6d10576468c32e85a90e271b0451e45a98da2468c32e85a90d822f8a2d4c65d0d7e1b4418991a30b5202a408185470d2a3c8c7d445a98da2468c8b8865d0a223354368914d2346189c43f828d0d7e15c466d84750c52337c2ab80bf0d8230242d4802907be1c4c9d44cdf8a222bac56f86350b5200a437a865099b71afc9c786c11841335636891a30cba1afc2b78fa88da3189c16a865d11361b4435f91c31149197635f865d1136335451d91c319b6308c33c800519bd3356313865d019a0b5232ec6bf057628ec32e8c23023e335232ec2bb1476197460c937b1c15197651d8be12346309c8ba85d70cb945d67058a3a9ca3046c4bc465da6de4e3c9b58c07183e394460840db8cba036a705c979023633568a68ae8902f470c94946278c4e382c8ba82b90582226c66a881723721b149858aeaa3734c2c5744cd58c4e382c8ba82b9057e0b0444d8cd5102e047451e4cd591361b1466a5175a2ea50b470547df86321f7a8bad175241e382a8cbc22d232d45d670586bf271e3c52717c6cf22e9382e4528e0b0c4e1afc33c86b70c7e46c4717889b0da20b449098cde9c1738bc44d8cdb0596382c4254e2f8c4e0b1c35c91708c4f1afc7178627058a334c8b88351231b212c432811f114945c67d48c270d8e308a7d4c6cd2585189e7d48e2f0d7e189c44d8e2f057e1b3c44d8a3b22e245d63648c26a2e30d8c665509d999628ea7d4ce2f1136229436888a69c5f0b2c42582c70e5238ba740c6d31149394605884949c5f226c705c12b11493016602847d23cd3016602847917fd360e0958a3c99bf04945744cdb99b6309c3688c2499b71b143658c2299ab047451d4cd3a71e099a665c11d15d132fe37f873888df11bc03943f988820fe265ed175009500b600a800d0b120f9c96f807b00593256025843721391fb604c8ec903b232543f6804a802300448b84ca581be00ea64ac1d5245532460d78b79813a089a0d4c39f02ea06a2464c03308351f860638b788f6f0bf48ec47a18daa4a3a3c1c5210c7a0b0495c43bb8b220eec95b81328e931b3c02b4551879a073a283c62f29a512569c08ee2890b49d42a3926089030194906444b8d9e007220dc5250a0d0b0e06186390676360a139c37f0272234a138c3cd0902115a0e7c5dd246504e616188c9090a2f3c4558485179e47fc09c87e10f6e1e842a8841b017212540629137009a484c18b88c511a201c446188c1097213fc6488045112607ac0c382fd07221dec3bf87830e921db43eb81cf03a20b94a14844b04e609c43c94485890a235a3f0c48519491ede24280c50f6e39443f047b78da62312242c495018a44dc90984850f6e01d464a4ca9a61a50a2650c6772639325646287bf869a01c23dbc48505860dfc06292130f7e13fc41988c51192467401a91fb28aa0a3416483e30732230c46a888323de38bc1f044858f421edc23c848510661f2602388cc88b314c422c47b78d961e840629137009a484c3df94290f9e46dc2ee87b711551efe20d80b911a11ede1b9831706b2152c27f869d0f6e19dc46147a1892a233a161c4950586233a283c2cb01d90b0e0629137009a484c18b85070f7e1b2c3d082c3118a484c1a684cb18710b0e28387bf0d961f2435f847d079a106c05480c5226e01342ee82c308ae19cc33b87ab225e3bfc30f8e810d2a0c4c64f47bf8f7e235a3f0c37f099647bc67242c38f92141c23e83cd083602a40629137009a484c18b86cb0f42177422b87ab0f5e44bc4108eff0d52187c3198639058632e48a68c9a85871afc265918d0586323a3e4c5070f7e106c05c80c5226e0134909831719be1b2c3d08cb509963372283c47d083602e4283942911a1141e3df80c5226e013490983170f9e1ea43a093d10a62141c9e988d68a0f484c06291370f7e1f2402687cf0f524f44294853108fa141c18b88ab06e61eda3e4c04d0f9e1ea49e885290a620f3423e84570a0e0c5c2ed87c9069a1eda3e4c5290a6230b461d914d103218e461447bf88fa0f3420d80b9018a44dc026921306a22f3c3df87c9196a30b4a1487cf0f52176c22b47c98f7e2f3c8ff813908fa106c05c80c5226e013490983170f92011445588c111862344449942905fa07ac0c387cf0fb61d243b68785039e0b9413583908f932f3c3f047bf8da6484c1a888c48f6f51ac46088d72222231220dd38d083623123d0c6c30a1211f43e493d10f521ebc3e788210ace14aca26441b883612541bf80c5226e013490983170f422f3ca35835900ca52cc3db8ca119c51ede7d487bf0f6e46e4705847d0f924f443d78821025a51444c947c98a1218d4298852910311efe7d48cd519c2267c6618c99195212041e6829b23c6)))) (q (q (ReplayFast.packedGroup 6 0x1a7418186f10e52154444d86e3069215c4a1190f1203e06f47e74551809e0c0c09383270eaa2fec4bc8677214a154460c4755864e4c4a3a8c7510e251ce625c89e48e27030411687548dff18a431b82951c411b461e6847703ee176c81a87b11005193e3a087a90bae121c6be45c18072106a26ec1d9044d013e29b804e86ff0c0c4b9801d12f1013e0279453113a013ca12913f1136473c2b083030e5251e4327812106fe2fd45708c11182630cca2885c118190dfea3c872906060dfc5fe8bfb15ba2fdc0629213226e0c5c998437f8ac2473c44d872928f2193c28f856d08ea51e4394889b06060dfc6138ae918320c7c33b80c50bae44dc352804d29390dfe44d88a90a3e15b423a9479060618d4a28831f103e20843e287630ff60dfc57185d717421fbc26e887f25c62b6c9748ad886ff18d418180c5186644dc026837f25360a9c3368c148c9f0c0c4b9896f12f625e44ba844b063e494449c804d2505170640f87c506fe0a9c33645a180ca0da213dc0c505c5013e0278a310da2226c2d0804f04f62ffc51886d111360c0c746936b12c213ac28e8c03180e0acc3a48adf214a300436b8c090bae170440f87c50cda2f622e0d3ed28a20c5c88d8bf28b7b0d949bf427b809e28c4368889b04f61686093897087a701ac901427b809e1ca460384210ac20c0c00e8adf264e302431a8a310da2226c15990a518022f6413d842b03ee0c9c8749251103e2084412804d0f8a1fec3c2913722f6193ca3483910192187c2df82f922460da213dc04f14620c0c902848117e6548c5f3404f8da216f48e7851b113644fca3c8a35123a08242b68475109a28cc2b083030e5245ac51d8a3d003a18d42eb89f704f6207c41087c50ec61ebc3fd938710061864a348aa7009a015402784dd09aa0f4c2d085c1226e45ec0648317145a0a6c84491450fe209e22ded1cf0a361b4444d8561227e51e42b684750e5245ac093805c87ab07640eb917a84f70c0c35086a721d219dc18b83250856297c5f2946b15b90176181897312ea25e44bd801d0c6a175c49c805d0e8246dc353804d062e45ea02ec97b0c6a226c159841506061dec402879d0fea537c327861f00ba14ac339867712de0c3460e405d8c3e16842cf889b12f6175c1818aa7127218d420a882f279e499440f882109ba0f543b187af270e013489b917b01920c5c4b6827b04f2187402e85bf0c0653841c8873305f2052489181af06d101762eb841528d207dc8be87330e721f0c37f805d0b791c068bc93da8da34ad444e45a98ac20c0c5198719003a28ea181c7770da216a440b86bf0ade0c0a368c7770d7e4e3c38085a9102e470c2b8871319aa308460d84a5093a25ec3688025294602c45f14cd58d8216a2389c5a9102e1c4a380ce2f19aa1c02717c7770d7e4cd266ac5a90d821ddc35f8cd5271e0f342d4881712f630849b586d10b4651b45f14cd5823600941e685a90a1a33543d691eb234d33561e685a9102e33543608aea99ab1afc3bb91d709d616a432188170ac2443489b804d08ae176c215834d1c5e226a380c5a9102e3f6438946d18b52205c36845a99e221ddc35f8e4719aa205c7178f1119aa28ec3bb86bf102e309c44d91d71f5215bc2758475180e3a445fd86771c6e25e401288171e22335461386bf0eee475c2758e9117f619dc2b085a9229a443489b83d717de0c5c1a6804d03ce18e4380842a9c6f11d42b090a509524dcc60c8c11085638dc8a68bee8e03176404586a90e821c02788ccd51e210b0e02982c29e232ba440b8c270eee1b2444d945314763ea47888e51982212a47284f11902e309c35f87770d92226ca298a3b0b521084189925f07522fec18b80f31ca2205c61386c9113616a43bb83d728a628ec05f85610d7e4dec10b8c191e2210aa38dc71b2399419e5f582a114693f66a1687769f531ddc35f8570902f1ddc40b889b2a1619e435f91d7062613a42b886971012172c24e85e49c172ba42d18ade902f1ddc66a86bf2386205c8eb913f09d220544048e0b0ffe075c02c85a90b5e05f42d48b61071e40e2705d37b0bc9205e3bb86bf0cf2156440b91d7264e03d42718549086e15c240bc7770d7e205a66ad20f0eed1c3e28083b708ee0f3438747778eee33544528e0b09963ea444d4fad80ea012a78fc40309693ab60a18291265e3c7c7d6839504863eda1d6c34707591f6606087d88eef1ddc4524d838ebe44623bbc7771136382c3658d828eef0c4c3bb497786720cbc5e447779c16471c2d486bf07520ebc3bb8e0b184a28e45ef897708560d3410b941f15cd25de51c8293018218e418b85d91d5a1f6413c887f045a087c5fc897706864632756c3170ec6207c354867729c62fe23bbc7771c163ab43638bf08eef3ab43bb8e0b1fb21b1c5754fd98b520d241404ead8eee2fb48a68ae68eef2294705811f0eed3a06091896a9c173a0444d8e0b09963352705c8a51d02226c9648fb92a16468c2d486bf1c162b5c56c8adb15ba27dc11682930626159409483af20ce24e404b91b91d59382e4528e811136542c70591c91fb1382e8d18e0aa3933a0444d88a5259216a435f8313075e047c0918a2f123a087c51591db10fd4706091882ca3733f940df8faca31b046c573517582ba39027d8c22d0522419a7d1d29311353e667d28ea7037e3f526efcbdf1bbe) (q (ReplayFast.packedGroup 6 0x33a41aa867704f601ac5fb405d809e1b8c44d86d70e520c0c02e83b3024e25e44bd83250eee17342eb859312e90ece391804f0606247451d8a3d0a1a0c9410485a30f6247141d9405d8e521b8c44d8723009e1b5c2b0830300ba247451d8a3d1466143419285a30f624ef41d9cce906aa28d433b806b240628ba02ec89b0e460c0c287812712f225ec4b983250b461ddc2458ce90bb2017433b896907a625ba171c551025e191c171889b009615c424e916f09d644dc3df910c85c7391c394830306e60b8c48e89790182013c9c78571107e12e42d183b3093a25d42a983cd13c90ece8eb84eb221a44dc2b8856f095e4c9c92f806b06d10b8e723872905c6049c51d8561085607d402783730606089c3f842e3a3ae13f4275804f0e52391c391830307660b8c38d8127147a28bc2d183251a291c8e14c829b14751c6e0938a3a8df318e431b8c268c8f154444a45a98dae4dac993437f8bbe4a22191c62f0d2904be1bf87290aa21584181812f15b62fbc02b86e326d600745f4412f86fe1ca40278551060616a4323812f1476514ca12851f27aa226c613856d18220c8c25293bd183104be02783dd0e521584066811d11361b8c9bd8313271e15c49b58c190786307c752847518220f342da8b6128da04ba323c04f0ac20c0c02b86e328a64dec9c7857126d611d431b850d0b46191c51a8a371a0228ca323c5a30186155c1818647181630341e687388c8f0c0c00e45a98e52013c1818ae90c6e16a444d86e328a64e3c9b586f913ed16a63948ae90c6e013c181829b22ca20142d489f70c8e2bac36b938f26d61be65728aa515c1191e06083030c6e0a6c8b288050e821ea428683250eee1cdc874945f0b9a2b8c56b83cb0c8d16a63a087a90e522ba402794250a3e2bac2b68737094a2b8a1bfc04f07ba1ca42a883030b52514ca12851f113615b41bf812115d22b6c5758e0b0a1a0a6c1928ce90cee14dc56e437f88ea15841818979127225b44bd930f053645941bf8805093a4aac4ba45a98aa21ca4027856106064a4c44d86e323ae4e3c2b884fd0b5225e449c891d06fe25b441f86370542155c05f849d0b4612e495383cd12e916a637191d709fa138c2b88729009e156437c8a3b13ee28b439186370b5212749828a35145e014c38d46f98ae2475c27e938f009e009408d8ae915ca2b6c31b80c109722ba423a83dd0606382c552924b15c21274571432386460ca45f845518aa222a436b8679000a468c44d86f90ac21e74215830310064dac9bd804f00422b843688ae29007154445494250dae19e400291a31f451fc632183dd0b4616bc82e46f98fe247fc37c47f18df2468ca12889b0e5242723cec7ff28d61be43ce889b0ffe0c0c5758021024225ea3cec7ff06061b8ca29871906260d1c51e804f256a1f741d58b6110fe16d410b802900823a5237cc729184d154637c85508e6f0f3423f85d726f24f3a37cc73706061be43ce87f111361b8c38c831323ae0d1c2d48571009e28ec1d584fd07524dac24e85a303ce0a3448e91c514691fc639b879d0df204149498729215a28ea3cec7f10e521be408d811d11361b8c189936b0f3a25e23f8c7290df2158408d811d06fe226c10b86e3062650ea37cd46b0e6e1fc428986f915ba19dc572872915d227dc02783dd1c162b6431a804f0a1e0c0c156862925523ecc57085cd0bae164c57146f9861a1be23f8d46b0e522ba431a873713ee013c181916f11360acc8b288050e825144a398adc8e6f0c0ca29889b09a61ca4a35804f0fe22b6457482a70c6a14348b288050e82514456e830d01ee486439b80a915ca210c4d586290a562b847d9849d28311fc639494530fe2200c02783dd0e52147c5b0945311360ca40638303051a205c90c80e9105e015c2868613024225ba417c89b0b9e04844bc4817809e0f745b084d30b6a11d4063851f0ab20c0c05480b901c220bc02b93d50786205a417c87f04561f2a40bcc1f18220edc8fa8e1d21d60f2c13f84fa9007013c1ee8b61018e147c18191a101d603b4054801f007e015c9ea8c1f266630423f8c51f018e0afc0768b81009e1ca4269856129722e7431987f1102e127440148178dca229c1ee869d0b5e228441685e11d8d1fc6269872928a61fc2401c303114e007444f47f191360ca402785590ac20c0c3e186730d46207c8f587f102420dfa3f8c01f08ea127445388a10a1a489a3e1c549086e012a2a8c5510f861ca445347c38ac210ac3e1889b0dc6514c8a689f7009e15c419e85a908ea12a4a3b891c8f87158421587c30fe224743d8804e8fe3158421584d308ea1d5402747c3864e0dcc3218303227e013c02b87c31702134c43f8b6108ea0c2a3e1c9f70eaa429423f8a348f63125c3aa45518f621ca42a88ccb009e15842158327060617643bb47b18aa21584215889b0dc60334181804f0e524e3c2b883130df21ec45748bfb183e2f840589255103a44bc7718e508f634e3c3ce863506062b645728add055a19b48c792d08f3b18d42b8938f009e15542b08303017e046c00e87b101521f0c3ce883f26d630323e1c96b26d62f6a3d8c3030206151c34b844324d22f6a3cec629055a0f7a2a8c0c9226e1584215855108ea486c2ec8303009e15c424b847f0dc6226c193877712f2429460c47778c6a0accaba93ec8aa301342b0842b0bb2) (ReplayFast.packedGroup 6 0xd0c1aa83130d8e0c5c4c08c3d18a6315c24c863909fe152c370942910321f44339912f271a1a54351c0a9177911de06d84768507036c1a18349069a0c5c36086a305061bb462386f918a91bb61aa86ed025220fa376c6350d820d541a4834d062e152c391867709e6206471e881d103e11d424c8985225e1f14388897f222612ec06082a1271a167405492c709890a0e1a680db0d461b041a182830e723152351c5090a063202141c3170d8213cc40f87c50c6a036c1a4834d050632046228a4d1a0603145b682c5226631ac13982950dd90a0e18b86c109e6207c3e2835506920d34141897f14e225f2141c3170d8213cc41187d7103e1f1406d8349069a1a8ca1482828d471264141cc4714e230da06dd2b5062e0a0c06d8351069a31c435186c1069230fca298a4707a630ba351c34d01b61c6495a8c6e81b70d341a888bf069a0d2435186c10fe218e435f82830cee15543df850109724e2c18b872928a629442b880c101b612746b1922118f9036e1a686c106aa2634528802501821afc63a938d0626012c0548e2b26fa036a3f8c72918911a8e3df828306aa0d241a683170fe225fc24b850107ba1ca4a2986e3189229042b884f30b46009440f87c523d6324c8e98c41093a1a8a3f8c28323c6207c3e28639062e1fc41e993670e320d3461c47f18506478c40f87c50c720d241a687f122ca514c9d347f1a8a61ca452847bfa7160d3445c479d8aee2942141c6e306860d241a68c3d06a231641aa8981062e4e3c62991d7097218e427184fd0a3e147428d8a4318ae313406080250d820a842d18497249633a45528c510ce6313c07a828281b7140406d8ee28eef39643aac07d1c4d1d469c794d28e73314c391c34d06860d2461e938d01521bfc61547078c621a6a270c4e11481142e285898e8c8f04a4521450b8252294a270c12912fd11f61e9812912f911de1a688ba86ab11f41aa8349069a0d442708c4b0c8e322406086370a2242948b786e318fe146c289936b0aa631c4642847718ed13861aa834d09c222ea23bc477079a12e42a783b70e0e1de489644e18a161afc9b5936f271e429423e8349069a1ca48b784fd0aaa1b046248c6f18ea31f464180c10c720f3491c84b909c1142e23e835506860d241a6850b187a315431c872922de1b8c62b851b0a264dac6268c53154a313a285c47d06aa0d241a683170a161c64391450b88fa0d541a4834d062e142c391cc470df30f4c61b450ba14a19dc23e8349069a0d442f3850b06a20d342f38349189231f46b1916f0dc6388c27e851b24ce0f34637450b862e513440f88210f8a1ebc371936f26d61a8c2858c4123aa319a351cc4323aa31a2285c5110bae48e461f82a11a0642ec6698b6a88fb0d5423e8343069a0d445218a53149e4294525872922de1b8c528851b26d615c452386c1149211d4a6d435588fa0d3442786f906860d341a8850b06aa1a8c61d8c2b23c6011c4118c310fae48ea351c351069a22fc1a683430df20d5418b83d3115d0d5618986bf0df20d541d786cd0d8e0d341a88c8b058e1a8a1aac6f9043e08741aa46f986920d34456447d8df20d0c1a4834d06a222fc45688af115611f445e85030e4511f61a688ab068622bc1a488ad018a04bc1648525110211f47d880ed012a44da391c6c123c6463c538471b82b63f1a37cc34d0aee22e2351c04506a9191e6458729191111f6062919d069a16a4a29847d18da31ec23b804718e511f6062834d233a16a4459847d116d16a60629520872738cc0ac8f2086ab0d0c1a68355110222bc1c991e511550e4e1c9906b1155164e0988f508aa313fc40c44c38b4a120c90f43559f720172171d08d216a09ac7e6412f818a232202ec8a900ba226c02783030a6e45348708047025e225431c82e3018a229444b889f109619dc2a6848d0a162062171c639009e54844508303114a227c2618890825f25dc44a405d80ba0c5c18f83270a6e4dfc5e4405d8a6e011c26a805d025e0d5433b82e30a9a12342a8812b14591546888850b10950d560958a2e85c70c0c5ed8a3307a62fa2097c5370902032489b9521009a0d54171812e80bb14dc1b980c5226e484ca90804d00ca0da413485930aa2017431a8bf517ee51145e44593818a3d9a2a8cc1105c6306226ac04f114911e624185d71951114e19783d38c721d448f14355825628ca171c30308f20b8c3d487af0f9e20849d184d709861a8c33b8bc885c7105423c854d06064e1c22985dd09aa136c9818bc880bb0c0c33b944d10461f5c284889f06064e8c23c805d114104be0958a3480bb54840648894809f1544097864700ba011c39485a90df2013c852856106aa1b8c44d83d305c60c9461343d386060a6c8b288050e820f4c215872321d211fc60d43d3a40a01941819165100a1d7c941937f062e0f4c51e8bfd0e262f8a1aac5a90e52013c85291c323ae15c427584fd0e36164c1aa8065226d1c6e90582e28b2711d4391889b1d22164c38d88a88e470c0c3aa89090da2306a38dc5a306060f8483382a129b628ca2c9c30317ee2ff49598bf487a7143418191650b46201467487a90e8219dc39b8bf6876720843d788ca85c70c0c6138c19277a304213dc5a319d10176097864705c61ca436b805d105a22a445386e3113609cc14780c5226e0c94027850d060608242d187b1238a))) (q (ReplayFast.packedGroup 6 0x2940d08df505b204ec11b858f051204fc3958801097a45546f781011b8e1304316861d1bcd02960008de9060637ec09d8385014a19946f9413b8496379a052cde505b221fc0008de90b1e04ec3928331070a37cc0bc8dbb1bba02946f484f109c603a47a643859bca0c0c6fd82890d1e0dde3018df48663040414442d982a23772144c2891be6059c6f5819f097a00046f4887f04ce0e2444d42b78486379a144cdeb033e0c0c6fd80011bd212f43328ddd02a221fc0bc82671b76226c1bb8ded051237dc0dd8b9f0e661c9c8b486311bf10a26356804f0dcd02968a9887f060637a46dc84b7097a09a415f93f314562f745f08de70b3616642829209014a4a9a000c0011bb908de25e801322aa37ba11ac077005d08ce04b8228834f0fac6f8414b87ba0fa41f58def131237c20a3c01500f200ba003c3030d1a37ea000c233000209ac6f34001829608d46f780130e5a1bec392871722a600040a9828d051237ac16c8385000e36ec00b93f3028a165c6fb82371b8206e46f28395034e089c03a809d028d08de6dd8def046e0cc415b8de4866336ec2a081e702f60cc48cf84630bce49d40418954866336ec6f784ed09c637c420483e7010e256a11bc0750122051e01783e71be1001e1c283311bca001c0dc8575011a3702003c147028a15f400382371bcd15d627784f1037206ec6e08df700e2118c1438df1011220d21c2c1af028e05142cb80191bee076c6e04331872a069c04c8177044206bc0eb81470b2e37da16cc4ef09e237cc2ca921527e6051c00c8dbb035e37040468287110a05f415bc395034e089a144c14b0e561dac0a984bd070a0a2415b8dc7019a02ea144c3850d5508d639686fb02a612f41448df1046a37cc9e283c71b760f74005801701ae00c2144c4bd08820f2211ac4bd036f45543008df48297054c25e814b097a06da000c4bd000206de2c8858b1bde45546fa400180021ccc393823302a612f40a5d2bd0276004c0078def1b8e455460481011bd500061198ded04da054c25e81b70e2e1c940009215029637cc2ba92bd0026002c6f793c51b7500060a984bd0002005c95e92db1b7616446f993c51bdd08ce11e8de6836f37b413681530a8214fc29e81b7028e4fcc0d781c91b7637044d5858c836f08cc6f58ded04da13bc14684f10512054c2a0853f0a7a15f46f3823722b2001c0a281b706660c6c1988de5046a0e8435b89ab163d08d62a084f102262c52119cded04da054c1278de705b208cc11a8007280530260d281991be9139627184e4805704740154c0385620a9c5624bfd855e2e125fbc4bd0a9111f60548ee284fb09f413f847c8cd719ac248848d13ad19ae4e884991b0111962ad84ed08ca1522129c253272e19aa129d3ad04a52fd62cb93708b7316e40e0818a97e300c424b802a97d318f431d836e97cf08240fb898a97c70f9451b4bdb81b6484a3a3c1c70e8d0036006909e882f1b3420b4b618d9e2d82572c6c115c9297e1e68a5e946f004c51b4bbd8d82494a387c54f0e1d0eee00983ba8e930dcc3a4424584b60912315c24b0c552ea636490e88e4715343914a478b22291a516c19714592e761cd8cd28b1b023403640118b1a00425bfc6e1205107b60fa81ed113514ee29d94c0955f422455749e98a1e27a23fec6c10ff92db62a78e8496d71b0472e4b6185622dfa572c47b29b52a9e31a945e94e30694a154a5f8a02390a1f6c6cd07d9294e27894b8949b153c96e4a4b8a0629c250ccba9143110c61948430948f004c1de46a18d4245fc1384a438d720d3c4554a41803a2c4251ec2bb074928de2c8939d026528d62c5813c945b06cc0218e0493cb09241268f96937739d473885ed1ce526ae2af854909e2044a4bbd1bd1262124455449758b164f6a4b9ca132306254a355c0d3056d04661b285df00d6369408c86ab25892586164852524f92326a168056916f13a440448b38f5a207c39b48a58bba0c9c35348a1a4ba13e48b6489f8bae1b24353430786820c1c9e6489d857a0cfc1849368909b169c8e942e78c760b9a421c635105d20661978818905f142433b86c32a61205e1a89210900740047ed819f1e650f4e36083d28fe303148ce46ed8d921bb23dfc0c113c91ede0328e6c8f3b0c6c3db473981e626ea391c4ff22611336266939f0482092c76845a1a21a168489b43ad857a0eb238ed04b05ba40b2129c66b04a64e6c9cb42538cd6094c9cb47119ea240840c98fe48df31f5c9d144578e42209438e87af0bae0cd46ce84568ddb0c7c29c4647809a073a29cc6770bae1a92285c3632361138607b836a899b4e7c7c5823f04923db223ec53f0a7213ea23bcc89063635421e9c6cd17810d5685c823b21210a0e2e6951a81b70a0c06d847706aa0d0c1a4834d06a20c5c2bb847d188e31546448c37149e1b041e9447d8d9a142c9d384e108fa191c4c0447d8a1219dc279870d19d2208c30f85a30fae48ec23e8a49099a291a23bc28301b60d541a68477190e2634094879c88ef036c1a683510dc218bc18988bf11761b1c74488aa85070a0c1a68351117d0a0e14184770d8e0d541a18349069a0c5c3768c2b185230d44be86770c7213fc99046ed869a0d5441886ed069a0d2418986c7271a02a437c87cf0fa21d0489791e3188a312477f861f0dc23a2237cc499285222e2376c34d0692) (q (ReplayFast.packedGroup 6 0xb667b7823f1ec10ade83e90230bf641e2008c0111c810a261168730836f009473741a98b4a43720d3c2ad016218a4782416f84aa3d520a5c0c7210504ee18c90c6816f05bc73f40b5847e3c3a059cb8d045a2e62008c0111f8102967619074814706fc0e38fc480570b943b6877a802305b4790400f96e60cec5614007836a4fba000cdd1097a00046f4802b000e08dc6e34007814a37cc00780071b82028c6f2816706621c948a980111bb9028e01580991bba00046f4802b02e6001c6e0800f014a37cc0ab859500320cc43929153029206bc0e48efb1bd900462ca917c800f02946f982b7000e37e405480a51be600ac0008de9002205cc6f2813b0d220dda008c02b011a00ec066800f06621cac3848de7014609240594007816a001c0c8800f014a37cc2c3826102821cb43c6802b016e052c6f7801107ca026c6f840b7816a026401540b5805600046f480b51bde052c0b980b6829702946f9802b097a37941e383fb0c1a37c205bc02b014a37cc25e803f07f606dc6f840b5800e064400780a51be6161c13081410e561c2426080b50146379a052c02b000e06440008de9097a05e49e28def00261644052814b1b8e0b646fc84c104c20504396878d0dde00441ee8041019a02da0a5c02b097a000411b8de88277150408140a5808a001a015c02b1be236ec0528dc100f60054005813b07ba069ca0583308277001c0158df11b7602946e0807b002a064409d8def07ce052c8c2413b897a0f1a052c3e91bca023c6dd80a507d237946ee81550276002c198872522a60a240008de902ea08a209dc02b1be20fa46f280011bd202940ba8dbb000e14fc2778399074608746fd86b7010a506a015c3e91bca00046f480a502ea04ec6dd800b0a8214fc277802b012e45cc6ee8ded02aa0cc43929153051208a41d1839f0d6e0bd4a03940880570fa46f2813b1b76001c0008de90a8214fc27784f11b8200ac1cc83a3043a04446f68dfb0d6e01dc084894f0d8e252a015cdbb014a0fa46f280011bd205d40d48229034e00aa0d4c3e9013a3792052cdbb1be602946f983e91bca001c2068df1071237dc2f581a8881b0fa46f284b7000d0e266f983891b76103403b8dc0881b37cc1c480751b7605b409d840d27110e266dd800b02da0cc439686fb071202946dd43e99b760fa46dd800b02ca0cc4395880109da0f74052857d1be513b66dd816500160cc439686fb028e370409d8091081a4e246dd800b02ca0cc439291530ae9103600381910b3104ee6dd813b0b1e37cc052817f1b7604ec6f283e900160594198872d0df6051c6e0840d0122020c4ad440d827637946dd858f07d212f427684e3094e0f24206458f9bca163c2cd45758aea37da2cdc16500160cc439686fb1bba005c041802e8b3310842208a371bdd163e1ee8de500160594198872b100215f60008de90b5e190c3318de70c5637e22bacddd037706ec5cf43e9897a37c41f483dd07ce0f1c6f743e9810e002c0b283310e5a1bec1c4c02f002e377209dcdbb000e00046f483890276053c0ba820d043637cc6ee801707d237c425bc60103510fa61f4800b06621cb437d8007035637d405285410a7e14f401785eb00ee37dc6e0846325ca26ac03943e9800e37ec2ff81a88713138c1d191d6827736ec09d8229029600ae005854109e20cc4392872d22a61bec1448dc10222005403b893700562562198c007032200046f4813d0b1e161c6fc82d91be50a260d781d91bee4fd46ee41a9835637d20d3cdbb029705546ee413b89c602742b640a5897a052a003c0011bd2001c0d48ddd02ea37cc1c48dbb014a163c0058331027604fc39291530f0e06bc39686fb002e0a240d3822683530e246dd800b06620a24052858f0c3e001c29f84bd035237ac34c825d22aa04fc1158def0e5a01d404e808f0df637c46e083e727f506a60d48331071236ec0058289014a163c00380011bd21a3c09d8df5027e1c9439691530df60fa46ee41a780ea02740d3802e87d3005c1f48df30cca16d411583dd00ea00ba1f4c6010f0e32446f843898512001c0008de902e60e1604c822a8663053c1448007045637740aa80991b750ade0ab8ddc846f038405d41a9814a187c29f8693046e0e1419882b71bd637ec14480a50c3e001c0008de909de138c6a4866902ea06a411183891bee0fa404f80971b763704052858f1bce377412581551e190fa66fb8dfb0bf237c21c4c5cb27f23a3c2f043859bf60a24052858f0c3e001c0008de90a7e13bc35a86b703ae379c1258693046e088c0a78175027e37cc3958645100218aa198c4e323ad00361f4800c856f029430f853f05f21a52144c0a50c3e001c0008de90a7e0e8c1cf8694814b37e425e86310e5200046f48df9097a18c42a080a50592547a052c007014a00046f48df905b237cc25e86310cbe37ec348915505120adc0b9822a856f37bc6f984ed09c636ec20683e9056e330c3698cae856f0adc6f54289813a18246f840a59bf2001c0008de909da13c427180a5181237ac1cf81011b8e0a2416c8df31bce0924198809d013237c42078dbb01d20fac0688a5a86631504278927b022609cc89b927903aa034411081731b750b6625e86630c610a26271868d23ad02966fc80011bd20c0c6fd865f097a18c2003cde5051202946fc86911bea068400340a59bca) (ReplayFast.packedGroup 6 0x2b0e133957294b706ac112452f824620fa296c52f0a5928869a188b29437015c41f46b18d62286a296c52d24c927ae4f5880c8a730cd429c4a1d9f1e437c121908e8c57147c315446588ca01c2401cff5037e3ac2151c2a310052866192828f1e023d9412490648547286415282a3144926ae0958860900728645328bfd197106564018195033226aa0cac1951ee9285e07292ae848309048378f6104ae424a50acdc51baa09346ed4a1395fa477457749bb858a4a3205ac9bb047602d24ddd07d04a23bf2120c2411ede092c85e4195900606547a349aba002064c8224989aa862624858904e9313439c0ca8f4e83474d444c489ab032a068c79b49ab9e9606747944989a6a24d540d2912686130c24a1c485d90ba29f24b9c9731ec63fd40c9903292e725cc7e9819f1e5925ce0cc81951e8112266028c1718161224600495192a2551c57c833316b9256e2a99080905f256c4178eea92b755fc417c82f04a208fc811482f9dda08ec774478b8f163b320dcc1b91f3d07a609881e88e4320bc39049598bb240424a8d547165522de3148a828e431c847a048858d8e48ea1dac677030e0ccc1da92d0832f064c0cb8f92905f50fc79681971ed11e2e38b81971dad0b6694882d91db505be3c5816f1df11e2e11e823f1da91e1e0cd8ef08e4350f47e947179dce3b7c0d08eca8ccb105452643d3801e0e921cac00f10fd0d2e45b91d6866f009456542f1803a2232007d507001d06de1e9888c801f086410e882b04320874178839d072a079c107800f0e2e06dc19b81230432222a19bc219072a218a0dbc337238627d438c856f111a1bdc2da8acb00820ab40db4337862e046c8e18a1714221c642b78051111a286c9c88497269a0cdc1a586648e2f254c562811b0246284c8e18b828e134e3c8e180ba872b0bc41ce871723861c5c38482f101b60d441a48343073a0c5c10e821903ce1e1c1ca8b9b009215bc38c8b9517262234248934c872b0bc41ce8717271e1c2406d835106920e54007820f043a0864024856f23ae1c641e185b5008213ac2b8888d226e508c0d591891eba3fe44dd85d90bda345c5d847178e120bc406d835106920d0c1ca839d041e087410c81e70e4201243c3882f0e2e2f040948a268e2f256438b8491062e176433b86390d52207c41088230ec61fec3eb871314461b1c30b85bf0f1520be5cc8129142d1e2e31c84531446344434d854d285244d44178a21279222323c3d41b12ae259c4aa845312351c86178835104321c841e984cb11191c86107821905e20d2406291370aee1c2406d8351072a0e7400781ab0d2e1a6c29f863112c214949838ec906aa13b48fc86570bc63d742ec85eb05c62e3a384c21d04321c2413989728e1308641788351170e0e741a1834901b61c242ec8b770cee0c5c5ba86390d52207c3e2872928a62e142b78a1326ce2dea384c6c10d8e1c2444643a18fea185a178c2f10f160e841774717976a04a450e46dd893212344ae42f18f16003c107821d04320bc44a98b6316ee0a045ba86dd158a1b8c90989728dbb1afc02886dd239a2e1c390882504ed1b7636e812317050bc610c821d041e003c3c5888512a21e1c14082f10dba50244ad832b12a90bc6178871716c9256ea0492130656256650a812917191e1e35c878692a32d9c14086b905e122163c583a1001e086440086e1111a0a044428b89052a3d941219064910b221414a9192900342547b8823d20e11e2e007830f07510e7e8c38b70801f003c38c878b073e0e8c007938f26b91e2e1cf83a3001e470c9c7854729a51e1ea1093ea8e2f0cbc5b942f185e20ccc1958b8e85e32e2419c8b9a801f0e6410c821d041e0e8c178800f05924f8c1cf8730801f502438b82d324261ae4007471785764f8c3788753280e151c00242f18432087410783a307320bc415d82bd229a1ae444686650d821c5a332d56f15a90bc61cf83a305e2199410c82d30e6303d4a8f862f0e5706ac34d46658732484c178c399051a083c10e82190e562b0c56289370e6227d416482f10f0e2b443ba84990d722b542ec86650c3e18a42c18ace8f0f1cac10c821d0e6227d41d191c28eeb1e1c5df86c70d722f0a395c3990746087410c872b059222343ba91c30f0f1ae41e947758432087439582c9111a0e8c8e18775024600740248bb48eeb0e8c10c821d0e560b24446839912a6255406186b912ce37344ab876b83564452398c0cd0e570b4c38c93e28e2f1cac38b8a1102362542395d3e30ade16d437b90ee8e2f4f8c2b08717003a01244ae4717a7c6046c0288a271d8a4d3c8cf8570866f255450a811b158d003e19b800f16c91c263948b828d6328741db8a20839f150c358847280ab01540e746ef8eea1ef2356c2c9075d1aae5c18b8d245e2b42332c6350a12113c32fc52b1f6518b633c86d50d2d18ae06280e88c3b12742b846038f16171a120c23d04823e5a2cdc0b3170515f6936857d0b3604a408d8b388b3749b4093857c8b3313bc72d458fa04e40dc12090588afb49b42be812b023a252a2bec9cb023e250a2bac9db1b16014c5a3416d88c612ba09ec58702da04f2276c08f00e10fa61f48c610d9e321a26ec6d31175130609489f8896f455c27d440d8356089a1f4c6cd0da6318a1c4c08f09b90dde0d6935106050cc6863907d05c2402a17acf8311c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20141cc875f26c2413a0d4d1c31b2606a46c18afd194e431c7c1836a95fb360c59c8b2b16ba0c7c863836b018e18f48f08c6515fa03ba6c1cda51b06244a6d2cb2116722cac5ae8b5b063e514441287851b4a0114573820128fa413c158821515a136964a5820907220a9ca574c659692385c4a5849121ae12d463284b09b2750946c98f8311e2238471488d29b2706a433c86970b9621e46c98d83803a015c6c14d93808a44220d4cdbd03520b24a29901307520ebc1b8821320fa4ed42cd41a9835236f4a298d931b4a00746d08d3d181e333431a80f30cee0cd48ca83b5218e342c1a38c729b4b36dc6a78c1119c203cc19a8b6d218e0d1c68c4c119822402a6c9d4531b4a00740228d929b4b514c6db8d4f01e60cd48638da5068e34645b68ce09b4b514c6db8d4f066a431c1b88c870576466c2ec9255214251041d78e2b104227bc0f3800f0b6246ac02890dd02be074a0d4cdbd28a606a4164901307520ebc1b88213276a2b420d4d45316922d6c6e08da503520ebc15d8b0d165638a458d41a996b6084c2d881a915a13706a298b5d165619dc6e0820f07560ebc5868317068e0a341628b1b15a237342d284d919d13706a298b5d1656254457c90c709e617641b8882105761feca2083af1296003c24887ee9b7b514c8d18db91b7a0b24850907d1f8e09ac4704c119a9e30446434dbda8a6241c6ddc01d122536e6a2988789b4b2be45958d9daa722b9a6c9cd9313be368469e8d231b3e54ac19a8823218e08e46ce837105764b8c8508bb5055633326cec347041e342c827807d2399364e16483af0752083c8e84d8ba2c63f1a6c1c9df024235926bec9df02362aa26b1c4b521ad35164ef84b11b2e121c86b4d2393be12d46c0849721ad345e8678d15940a28241db8a029a2715f49c78d13199715bc1e18cca9a27344c403d38f0ade0f0c2bc90cf003a201a689ca8d02362712686c37b095e435a683d36f271e475c1e1851d219e2a8455583b7157134069b7938f23ae0f0c28e90cf1aba359c1db8d7299ab0ca49ff4ccb9902433a654c6f721b9326670b8e1b07ea1fe486e471ba716099c9b791d70e3215c420090dd0dee1fe400e871b1119324671593e31922413c1078951218e324e1cc93b49923022403e85f121ae322e760938921c92c861b68951218d1e2e694805716411e1e35386a50c6a19dc69447178f161c5c0c987869907015c5004c81a8022cca63fcd291a3e348c63dc2030e6d14e633b895b103a14e263cd1e317de54ac56d4c77a5f6438a0acc1591e4d31d62eb8c7a989332640fe8c49209e1b846704c4986760a7c0fe8c4918ea41041cd904e98934284624909498eb0e641d190c7042e565a638c23d20ed31b64e689c70a5a270a635cb3b166a14b4598499b8b8a19924cbc9970a5a266a50dca1b1ae531a65688b5d15f207cc2ec85e32095319e06d839b209e3f1c0d8900a98b30ccc19c8cec87670ccc1d94485996612146574c5783e64642629c5a30a1a125c31a86a111660f3439b91eb00f20fba296c6350bae314c1e6852c98a718d42aa85a311660f3475a4c51869a4aec035935e989f01340454c4b873631261ce9032988b08045754bed8c6a4b648c78d0297bf2fb45ef8b6d17f1086e10d8dbc89af135c4024263892e098a5b5cb2316d62c923fec4150ff9310e23f87378b461cda61dc6d11875310614d913921112dae5b58b268ffb169410287fc975307dc5d4832723d91cde2eb86190fea1ea43a08736987f07dc5d485d914e51ec63d88a3e987b05549b84b6d8cee2db2151c373054530d604b938898634e2c752434b8dae0d2a09ec00b027930be0ec8097233d30ae2a792a086b70a3c1ad4c27865a465a2adc55d252d115e33b84568957156c2554b6d865e4cea055c0cd015522962808b6c88ef229423b46d18d9e1b42611c0b127bd00861b9802098430a9c15989fa983f2a2418e8a0e983b0a6c1538afe983734346898d071a3a305c6774c198d9227ca60bd3250dd930565a883cd1689304e062910e9823061c61142af854a326214bc2af052d053665f814c981b010473f43b38bba0ecc9e942af85320abc5c64c09961e0a945064c05864a0c7c67745318a62414a5ebc31f06522cb2391c61f0e4507d660281f503fe2f5a602c97b03d6263a600cd1b1782050c6444bfda1a23dd40ab8fbe914b0c9c18f8c5488b30c9c2ee88a508b24f4a232c46509f52f86192831f13492f7659183b716491f869708b068c9f18f43f043a1890e175c32783a097870d7c97c44d78ebe1db426b43f18b4e0fc25d8c201041225e25cfc3b716890df6863837d21411af627c86790d792e6e1ae9124971f49741ae84f9248d2756531828f14e90a5e53a829714451d5e104820512c5135e13a81b105c9099611687cd04ca1d5c26c84d71b05151e8ef8c988a83275469989d508fe3512242c497116647ac2888025244d0d5e1e68356800b0d8c064863f0aba129c93a8485022e15042a3914b000a15a427d4b8782a23dd201ac523006a364a185c5a506150a0e0268282970b0a7c6744b7b8fae22125bbc1f320b92d9e9ba85d70bb231e25b2d51b09612d8e41f812316510eb610b83ac8d43175c350435783f20d5a39fc0b5214106260c4873e95fb00d479243ad8dc20eb2565c3110b92561a12fc25104be4b02563c0411ce9) (ReplayFast.packedGroup 6 0x385c2ed84ab8cf212aa3ecc9ef024e2af22edc4b507b203d470b8e1b0222073c27c923488e331844c58127149d118648389d7018a484c07a92831c2e12d4230845d0a461aba04bc09721c211c47dc847b8bce439423d85d918e911ee6d685db191111c604b80f500ce54748bd847113ea2452238c0f52a3a4384033952109ee178c2384097812e036625890d72956351204bc097229a03d495d8fb908f6435c4bb80d90fe234f46078d0b18e6495440f904f0ec6012c3ec800e8fe325dc06c84910fe226f223dcfb901ea4aec04b914d01b227d48638c5908f527d606d85d921ca118c7608fc7037e402a06cd2ff0656413c863839901b24282496c9bd13e21fc64d68453133d11ee62a832f188d0cae6a88d1b0656322204bc0f524262f6c0629283102e0d3449695210bce439404b90d708f636842ee8d9688f711ec2ec8dac812f12b404b8c670fe124b6483892d13af435c2488840925b03d440b928317b64e2487285d912290cde19b8a03004e27d202dc91f00b624b219bc023066d201e6d0801d1b6d1fe66b2801d1aed166e673888c86c3275c0148962852700945d741a99262009c54f40b793de018600e89de80bf06a405b805f0e5206a405b805f052601841b0811d0b350d86316811b06c234044e64361803a015c4e2406186c2475c9c7856f00c213f41e090cf076a201c51c82b30ff128e65a58b9f16ad201e5ee8b288ff30c7ca28867719d2207c2d187c5168219b4582471b966a4a2c5984361a71e332a149c1a9016e017c1498361023a06a405b805f0526201c68980571acd0d8602f8361052518b6546801d15290d861b0859b8242149c02b8d068a4f24cc00e892a86c3201c546429380c219e434b938f0ade172c1e085af219e43746408127008a086e4a285a3129901869c7856f0782345a02fc21b05260184824805e829b02c4282933880bf018465390c706d609a4590857d00ea2a4c55f8361035e075c0ea90e520163b047e385d30bae0064021814d00bd0d868278383040a0b045114061964215f403a8a0b16722cac5ae831f218e0dac1348061209e081456882c1161a0a948504061835e075c0ea90e520163b047e385d30bae0064021814d00c10a4e10d857d223a18b210dc57d04360a4c5058b3916562d745ad831f28a20acc412878528fa0114573421b8afa086c149c0570a4d086e33c86970d2a187c2be8b3916b60a4c31f86b70b960c5c1b08b6115f2086c56842939672282c5ad81fd8566034e16890a0816f034c39480d30b3606a42b791d70a260f0c867829303fa1fe438d87dd147202dc08d8bf88ff315bc8eb85130786433c5a1937b1862179c2da90e521ba2d9c3fc801d076e31bc2ec8d9496872f7c08d856f23ae144c1e18b4317f316d402090dd24c61fe400e89d897bf15bc8eb85130786433c42e8bdf17f238ac2da90dd0ff2007455c83b715412fe6a9c804e97bf292400e8a5083fb15bc8eb85130786433c9b281fd21420f5c68a80d71cfe027c0208b439c56012a1dacb4d16b20edc5a342938ade475c28983c3219e4d9414983b50e3628e405b811b2826431c5a1856f21420f5c06b821318192d0e5ce84010082437493186b1a9da276205bc56f23ae144c1e190cf26ca13ac2748e171c36217419a90c7016e42841eb821307ea3f1c358815f21b902de2898399173a100482780410d6202dc86e4a39a1fe046c3f7471b842e0f5c38d904e8fdf27cc290c01d13c50ed68eb84eb09d215bc1b890c707524d2c669801d19310a4e9b291d709d613a42b78e171c3607f41d483d706e2084c1fa8ca883fb475c2b78cd3080232a2069c59b0352034a06ccabf1a360a4c67140d3876a034c06c9319042e413c1d782c7173207f4175c04517f103661da80d301b20bacac780f30a421fbc10b904f075e0b1c5a18b8d03fa28e25a1c0f316da2e0c6248a39808a2f7a3f7c67701e64c6c8f18b6d103a1dbc1748a63023649c2290d347042e413c1d782c7178207f40228c2485d7282c5958b5d0fde2c6a06cc347057a0ea2069c3b512a2431c1b88517057a42841d788bb01a6036410e821f0b963dfc9da8c7710fd03660f39347263219dc2ec925501e6207441088230ede1fec11c82eb030e036405f810b037e3f1a06cc93112ee28e4648861681a7282c5958b4916ba2d5406980d924aa207489793391dc6187c5a18521220d303e63981f913bd2bf657c81f912950ed61da8afd18ca085c1d583af068e303c55e8c119b6e353c68c845319c1303e00e8da11a7a2aa4685845325ce0f8c2d28bb495fb282c5958b5d0fde2c6c1a387dd07562b441078b0d2a6a2b9a3f7c45316190ed64a890c706e21fbc63283b51822321ca20821d0572413c0f98bbe876b00746d08d3d155231cc33b863509e603cc05f881d10460ed43b78239181e0bac085821d0366413a3f7c951218e0dc45958b4916ba2be45ad84f310421fec6ce8b5d15f217645ad87ef1296510410e82b918d11fbe24881f90fde003c827459b8b36561c35c856f0e3246bc2d790dd0b9638ac7e387f90dee0074446815b02be5534827459b83524afcac3887915fa18bc2e591a320fa21e4a858e2b1f8e166c0229271263635f608d8143149d2bf695f861f0d72468ca858dbb1552367c6398d0b15fa402a632cd7d003a4bba57ec0c1062e0a8488986372142)) (q (ReplayFast.packedGroup 6 0x12d41ee847502ca002c2df93db077628dc392872d0a9650a488286fb0fa2051c3bc8ec1085e4e2420c90e5000e402a00ac05f002a05b48718f7f039e0a4c2b08f7f055e435c805819b0b1616dc85790cf0026109c17583dd0c060ee2175c099016d0abe11a8293a1ba055c7e341cfa1c602642b081cf21ae0a4c30090dc852705dc36e41cfa016066c11a90dd039e0fec8678293052f17ac87242358806073a0d4c09b280905b6871904f002a4d0404d8030816f12640d440159cfe017c00a80b721c63dfc82781a102ca25d43929105201606b45168ec10122012a05bd04f21c600c630390d6802b3dfc87192fb1efe39fc0058561016e435c04e816d12ea00c439683f90df6437414b83dd0bd6439461a8ec1002a08d214bd0d70ac212d2018d0cf21ae02742b08e7f096a0f74099872d0df6002c01882af230900c67e38017025200c205bcf7f1cfe0a5c86780b71cfe002c4ba872d0df6126473f83c507ba00bc157c0171f8d0a5e7bf8e7f07ce109c05b8a36852730d47608fc702ae08162bd8725026507f61f283b8835312340d441cf813e12d20d4c49313a105b673f81199efe02de0aa8fc680c73084604405f80be02dc0314109a9ee450a05bd1c301ee1d42031c06300be1bc405b40d38b2a30f205bc05f24be018c022950701a6046405b8109018a17040b64109a4be0644a8380d3023202dc32181a917ce413c084814f02e605d473f8f7f21ba3f1c09e85870b2a1cbc3e385ab07ba0fac6b140d386b20bba05bd50724be064408c81a917ce413c05b80cd04e6034c850828f054e3462069c14f02e605d473f8f7f21ba3f1c00b800b027a1cb437d803117e20f746b140b7816e034a0d4d507139633ec630847703f2435c0d48d790bb209dc41087fb0c2e16fc88a41a997364e245c74119845206d48274109a14202de4ea8299055d018e02f80b700c503666b28d71076e356a05bc04524bd018e02f925f00c6403c06c904f035215f40da81cf016e431c084864f057e0df43fc40b7a09e06d402f925f2016064416b80b71d82076c8728fc70b721d0c37581bb0bfa046205bd04f036a07f405b89cb05960e0a0fec08100f204620e7c94b04122ce20dac1b50412081c5d141b58eae272a0d4c0d92866018a06cd25f00c603dc06c9128821341546bc833b19f5036606c81d503ae546c2a1954a80c7018c084904f17ce272c0fc8c6082db12d42cf90d6821304240368ec08213018c114857d0212431c0b6894b016e2fa416593dd214205dc07789cb135a0a3c93d416d80fe01dc08cd0d71cfe00e425a406381b2497c08c8063209e0ebc57e955918ca046c163898b03e6258a031ce1b0432003c03183d902da431c1d481091d8200ec73f81a9268e06d415e8c651296008c50541b5a636565c19c8af8835303dc92d83450cfa13a4617846717ee52da084c10915f2070c805416d867e22ec8fb931a8233497c94e8e2b0232413c1d78afd059202dc103859a8233497c0078c9305dd018e03180411cfe0d84011829280c7010451181a91cfd017e02f80f500c6475c2b891c309d6144c28d910d02220f0c04890cf007a34340b6804b1cfe01ac8728191264e402c08c836904d206d482782290356053c7bf90e30b162fd47e341b5810606d44c3883f076e261208cd3e101b5025e3929153220a362a031c05f00c6036404b90d7023211ec032937f1d82073c0eb90e5089a242a0e7c065266d046606c85bd117617949f0409780c6017c06c809708f6019405ec09d266d025e03180d900be16f404b809d209e07dc45d4097812e23fa031c05f0232548403384f7017a018c23640bd8a8601148c5406380be046403380f5022a0c5c76095210192031405e80750892025c0828e151c32128c0e781fd035e23fc48a885b0656143c14b809d209e0804102939905d618e48f1881f0ec61e4c8a283cf07a245f465f8062852f0a3414b821507050cae6828d3308a6330a0e7c4f909ee385c70d81cf2469046623092a30656435c2cf8461012e11dc08c8be7209e08a43c192e312ee11c43ec8127056627c431a8ba88b3f175469144618232025c19590d708ee03d40fe806b25061184760811100fe13ac4ef859f0bab122c33544618232025c19590d708ee07f40359283035e112407a8ec108c201fc24589de88ef359424889ca8657046404b80f5096a0cac0359283254611dc2ea92590b3f0454088831709f2176c2cf81271259176e14692b9052d175604b8119096a0f74195847700d64a0c95181af089203d4230cec11c2a386408a81110fb20c5c05e92f30baa167c0938511137a27c44d69451103e1f143b18793003611822cfca8514ea24c455f8e6523c511de03592832546349c67d8a931af2114c65b446181820a8425d8d03228a167c374432b8232025c07a81fd01920cac0888471271243942ec8d79157e049c4f8432b812e04640fe80c9096a385c90992830a464e2497191f9045209fc9f0838318c107f61b490c708ee0cac62c8c60823303d408c809708c207f42ed90d712ee47f43f890d70922122c4e589ad0cd62f9c14c83d9209e42841148173284d176e0fe863b096a385c92c91f90bb645ec9c486ba8bb7043c2ed41fd88c2025c35e90d712ee47f40fe87f19aca049c4ef41fda1ae25dc24889cb03fa27ba35ec7f122f644349c486bc8fe3) (q (ReplayFast.packedGroup 6 0x45d47db415d87f205540ae8f6287f338cc0a98e6887ef02b400343eb9f8a3dec0aa8e7c855f005c157821507cf083402543e587ca434c2ff90d087cb181430490d8855f0abc00b90570d2e150c1f281d9248617821f2c00707a30f4486a85ed21a50f462fc860521bd0f3e00390570d3635243318360855f16cc157804520ae0f3c01f8010879f001c44486c9111d0dde941836b03c90abe0038017060608ac0fe823701320e9c2b282af078a09aa157c3e71b022ebc21383768397393c1578e7c82bf072c0af909902a63dda1cacf7502aa3efa135c26b2199070e0e183948777200c7db43b99d76055c74c43b18b02161c7bc433f867e43620e4c0011b8606fc6f041c383863a740de8e9e838707240e18f9e874f38cc73d819b1c9d08fe12a8f53047e3b4a12ac23d04aa3bda1caceb71f7a06fc7fe43939e5e3c840df8e9882bf057c0e54237846e434a1bec8bf11761b2c458437782aa3de21b0cf6314e2426a1a2c07700fe000a14bcffd1ee2066c861415f82be055c7b14011852e00420fec1fd1f850cfe7bb819b20050a5e14b815702c238ca195c2c927c50bae75e8e9903363a7a157c1c11c810a5e7bb8e7902aa3f02149c14311c1071614981c51f8a06f480342939ffa43140e08fbc839b148c2be41cb9f823c840b58fb6838b072c0e28f9e838f159445d407b9f7e390403d8e9c8147028c7e28f9f038e3a72051c1cd0146070475f41cda00e073474f426b9ee6066c7ff4237a002066c7ba41fd9e42066c7cf41cf895e0dec82241b982aa39620d9c4ad008e12ca0d0d0331f4a09ac811418d810a39620c5c07b1d4d059e0b3815102b63dda0b3cf2102ce3f020b1c0390af905261b2857c828340040d88fbe82770b2c2be408181023a7c0d88e9c8233076c1d54081836606e2005c00b1cee020471340b789de14fc35a40ada0ae3522043c0c3184d01e61a786ba80bf32941d7404392ca259c36189628063470c2b780408033020c3aa401786ee001a00ac39302ca0544720400b810e01e475c40098cc61a6a003c0151c2e386c7bf8007029e4ed408c8e7f1f8e055c86e93fd0b6616c4202865b09f602646524007801200c400a8007001639fc00c900b1f8e3dfc21e81ab0132005c760804321ba1654056906d070d010e0bb822b27fa0894a85802f88da178200bcf7f088a433c2c88013013206ac70b8e1b03b2163411280f502ee45dc86e80ad0f1a1cb409f86851d11002e7bf8009000e3f1c00c90d7002e002c2108445219e16441f383b90f1e1bf4042802e803302dc004c031002a438c00490dd1efe3f1c0ab8fc70b2a402c0cd85b722be3b040ec84ed08c6180486b4009806200540038fc721c610847bf900b0b6e066c02f814f276a055473f81411d82006402191810e86002409d90ce8013004c004414183b23b240d484ed07fe448202fcf7f2016066c2c5805f1d8215ec3928975026639fc867817702770ffc2d9405f9efe076404792f721ae0504850805f1cfe05dc09d405f80164f6c39686fb00bd05060ba813b872a08a202fc017010a4f9a018c03121ca001c02f90dd088617d486b40ad8b0e1084221844521ae433c00981fc80bf3dfc02f803121ca005400384211f8e4f84221844521ae433c09d8e7f27fa05dc04c921d012e08949da87ed1d8211342b880ac827716440098155002e0f9c84593e4815b2ee424c804712bd025e04c822504561fb41cc81e4801343b44ee83b10b22291c0048141097e02b411b8f0e80bf00c40d5801480634bf48718031052e4372018d0e321ca00540188e7f02ee06a42f790d680633dfc2c590e51f8e4f8400b81550b2e1c040a4401593123dfc827801521ba059c02f90d70062001c210813a802b3dfc4c48007002a00c404b805f2016413c7e381b102a2435c2108e171c3611148678133146e1c9439383dd0af61d342d985af1d8205e4046914b007a14942b9814503b60e9c1be8bb70415051629285e30b1a18ec9d240979312025a09dc44517c6433a04bcf7f209e439401880071f8e054422290cf012e402a02fc0b70063438c8278031000e108422090cf1efe004c871904f03423f1c0a88a3500be402a05bc443000d017e2db85890e5e1bcc2e340159cfe001c00a904f1efe05942108443088a435c86783e7131228da00ad04f21c600c40038421209e438c7bf858b034239fc0058165146a17c4872872d0f1a1c948828441219e0ee452383dd097e005402f8ec1145a402a02fcf7f209e068473f816510fe002c51a8725220a454c0488463201612cc7e3817b0b6e158400b81b104ce062c21581451136076c09d40158092001e02f8015016e06ac00381478132012a05bd11d0096001c0c690d71efe413c0a381911c2e386c05b83f7080a0a4c0a781630b62428432d81ce852702dc1ee90af219e123451b41cf994a13ea04bc09725d506367bf904f0136012c2b0809b1e3e43740b384750b7e064480581cf21ca4e2425a8ec107ba0fec0d98043219e4bac1dd8a370e4a152ca1491050fa206343bc85bb085d073e78f85f721b9001e09e800682db185c3f1923a827b06ac2e54007a23a39fc003813c828f183486e413da09e435c043848d1075001e73f904f1efe158400390dd096a0f740a389890279051e0b2800b0e5a1bec0a385f71915001e7bf904f1efa0fe486785910ac2) (ReplayFast.packedGroup 6 0x6e424c88ba838f028c0e340139f7e3dd486a8eb92192425c00985911e1a08f483941e18012000c10c85ca827710340044097812e07548ad8003041a002409d81bb8886012a0c5c6090bf2436a09dc0970006084c6a481d5041a00240c581bb009610f409d8d9b08d601ba0ddcd490012172c22293c90375003600690d0837703d490994d2831708341098d4903aa05dc0ba818b009601bc90e84e709ee03b42be418b81ea4434909818a812f025c0498003012e084c0dd857d03c2478429b837683c3084c0bb817501de039c1bb80fb22b906ee0018097042606ec0f2835906be0ddc89b80f509d613e428386688377084c0ba81e506b20d7c1bb913701ea062e28391b4812f079400182131a920d941098d490012202427c84e90cf202dc2ae821307ce45dc07d90510af901e60bb84090b5d010e222804a8007025c03c80430006062c04083610122183c1fb4003808601d403c809705d60dcc0d781e1012202341e7835104161d3c375860f00063efc0dd90d486a30d4482243cf836606521a8c5f92095010e03c809705d6010c0c58081038a0d840c583cf06a201b21e7c1f9077d0f266eb8e03032600021dfc3bf12c50cae356803a80870bac04b807903be078402681af01b60d3c1a3834100860cac1d740438086223435581230d862b5203cc09705d601e410b818b078f023c051418b96de1b343638b7125122dca0a3c18b044901e600481ab077a025c00481ab044a0bac0a38079078e0f2486a8399217e1a7c44743c985d6025c0a3818b835e062a1e3c3c712c6121c248849717722ed46a08bae878f12641dfc6c712cd062e1d480db09964f8a0a3c147036d025e04b80150316026c0b381b38bf2183c825418b812e00540aa8dd903160efc0ae81b31bc205446eb43bf8b6205520c5c2eb075e025e0c58096872b1b346a142378d8e1b344f94097801206ac04b82eb0b6208dc00481ab07d617e41ca83bd8886172a04bc011012e057a1dcd38313dd0bae1758017251202b2175c2eb076200540468155035216c21d8c08103c20df20d4c155002a06a41d3c1670c1e05760aa80151bb2380c7d28f43036605721b0cfa51faa07048254167a08a2e1c7df415582ce3e949dc9046802b055400a8fa485d70d8404782ea86c3028c1b0837d87d24a241be439f87723a721b0c361002e024c056c0ad0d9e1b4c5df4017802e1b4c3648bc0870f0264008436185d6062e04c83eb0bf2062a19fc6630d290bae0048297835608aa0c5c09d01320e52005c00b03163962136c0db127509ae1df85ae846b05e41d7401980321dda0c5c18b2089006600c80771d4d07f62bd87248373262c363898e810302047cc403f8cae198401f41b38cb6199c652803fa3e200fa0aec15302a240ca0abc5650112272a0aac01503723d0a0a3c00f0eea0d3c112413f8c764a1c0eb86b681ab070c5b986c716dd02b65d186cd1749024e94481d72361005e5d186c7174d00260498007001201241818047002e415c0568225027e0b1c26580d5067e06041f285f30bfe437c2f3849b00790356003800900920c0c00b8047015a0894049813f058e0d8434d862f0996415c0bb80d5074d04fe00b8009008e01240568225029e001c18181fd0d36415c0498421027e0cfc1d8859507a217cc2ff84411ef2401486f826b2846004c17583870e661e247af83bc827f005c0048047009202b411290570126001c1818177074e05541e8813f05d6028c03b8184827f16bc24d8070815b001c0048049060607f404980470842005c0d78213015a132c01d83a7027e0cfc00683e5088209aa09fc093015a1a6c09f8663075104fe04980170732024c00380ad0996005c1098009008e0d3411b815d27c502b604980170426001c0048049060607f4056833f0be617fc7bc90df02ae075c3ba40ad8126005c10985b08127001c00480490606005c023822703fa06bc115814f015a1084049844104d6051c19f83b10b2a17cc2ff800d1ef2401486f83a7002607640b982eb06c20e1c399872718e204fa0a3c009000e02b434d862f20ae445400b8049008e089c11583030b5a0f3c9a981b3074e03547c1823525060dac0a3423583aa01ac0a3c297198209b446d40d581760f2406a88610d8e216a049c6970a861a6c31780070092011c1158447078e16b41f24009801208d400b8147043201140498007046f132c01d4155a0ae178a004c235002e051c049800f02ba00240084147802e051c0038303073e08d400b804b011e027410f81fd046e0e9c17586050aca3de48028155037e2dba1e4cee51da6066c785439f802e08d410b83c8872b0e5473b4185931a1b344c54093846a001c00b905707a202740c28017000e08d482b869707a2027474984190a8610141cf85b10022057c08180930bc62d921e8c3d107ca16c4213c2130bc5101604e80070b62101220cc09d0791101611283ff0eea070c008803b242601b21ffc39902be003a1e4c20f009508d600b8235286a0f2404e84b5000e02b43c1911520ae0da42f181c506f90fde7df9001038243521e4c235000e415c2f183d0855f125c3354235802e0abc04e83e7002e0abc04e84b5096208d41fb9259000e1a6c34b862f0a7e0f2493b803b07fe057c1fc43ff81be19648fc4235802e08d41fb80070d36198c0ae83f991161b4c444415d82ba)))) (q (q (ReplayFast.packedGroup 6 0x1ee0f381851176048c2b18afb07da2bd201bc019001208749d8402f82fa00dc0bd4019803200bc03d85b1028d01ee00c81470026000c35c86b3002e3ee48d1802f0b5e17941d782c504ce032caa0402f8032004c0a3863b075e198c9b640198012110c06a80a10006005c0178019271201ea06ac009088602840018013002e00bc00c84b1096a116c1d782670a2a05fc1fd855d0cf24ecc5fb40a18012110c04b407b82aa02045b886cd16dd00662d785e50806118c251801901020612017c01700061794a1b802f0006118c00b815500f500be009801700061794231802f286e16cc2018fb9002a0ebc164801927e101ee0408880805f000c00480170bca128c24f85b30b960b1ca204017aa16004e0178013028e028404d8017002600bc0bf4013805e01ec00b94370012000c050802f002e004c06a8443223903560bc85e3267e1782009c0a1005e005c0bd809b008a0c0c4b98195071a004a050c0030bc600bc03d8017286e0354017807b002e002400180a10b924e2408b81472712076c08785ad02f242bc2f093c900d60abc1ba90c901b2048c640411780060354017807b002e05ec16585e100d615f2050c10f005e005c00483030142012c2218195022e062a06ac10f005e01ec3218017029e002406a81190322172409e8179029212d41ee83fb0266182c7d28ea720863f542ca857b0b0a1f92099cfc11d76400c0fe81328293005c03d802f021e002406a81190b92045c09ec17f25aa002a08cc009077a002400b802f021e037406a811782f2051a06ec3bd00150356017807b002e05f42d680a103ba05ec01e92831f0653941b540a18012005c017817d0b96110c0bd807b0606043c01780170b5a065401e8203092e12647c181a11a0900be00180d50006178c00b821300f6083410a810f0006075c0d78009014200bc0b982cb077a172c222843d001a1fac08b846d09ee037208bcbb7024e0bca017c009041a366c2e5843d088600ba06ec1170af9028600481770b96178421e844308da13dc08b841b0af901ee00185e3014201ec6a481190005028603d80a10102378a050cd49002e01ec09e817d04ce0ae40508003001205242e481dd069a01140a384b11fae117c25a851507f6190426780dd22cd052603d813d0012172c2218146827b028403d8d49046a005a050c07b002e000c0bf85e30bc216bc00c8769038901ee0018017084e352202fd31519ca1b1c6704017802e017c03d80030232178a00bc05f00f6052400180170bc6178403481a880bf028409e805f00f6026c0a340a18142011402f40a180be01ec00485cb088602820a3c1470c1e18248234147a08a182c868413d80be002400185e30b661784747911c80bf017c03d815500f60efc0a4813d0656006202fc13d00f6052400193e90b6617841ec912b00be0054001814900f604f49f485e10b660f64895805f00320efa02fcf1f08da14f42a1869500be00fa09ec07b002e055400185e10b6644ac00b807b0292005478f83a680f7000c03d80d583b2178a03dc003036606340a4813d0366057c03d83ff041e035203dc149027a06cc001815f044a01ec16483d527c501ee0a4813d0366057c0a3400d8842111422190c91cee003403d415f82be0044164803a836704f40048297070e005a09ec0090006178c2d985e11a8204f20a4c009000616c40db81551a9205240c6c2170bc505260db85b1038a06ac11281d9073e01fc1de8bfc82673ddc09990ca827703d4270410f9b0e272c36489f0816f4e1455e40a3808e025a001c003008e000c04bd11d0011004e2b288fe8007028c9448097021e025c05180b7031a3ee403680a3101218cc33c8097016e06340018081030a0064009817d051a1a5430f88b5117a391445d4013829e05e400940b7814602dc2ae809700120ec48ad8679101213d409d9177133a0434037413b8146202427a867921ea456c04b83b1000604ec0be817f036601bc0a4854502c64f2a0a4c17f029205f20d9c10d0293040c07082d08277028c8ad80030b5e04ec0bc8039029206ec1be413b8146202427a84f909d2456c04b83b1016e04ec258845d09561abc07d92950af906361a781de831702240c640a3812e000c05194370315004e8578f1f0366004a0c5c18b012e378c1b081f9038b08dc1dc418b8146025c00194370146025c0ef834d0682000c3ee818b058a0f8c9779319056e1b04366822d1a35062e0518097075d04ee0d9813a8147025c00183b11a92062c051837d038a06ec160836f06d204348ae41bb812e0d84001817b02fa3c7c1fb8157871e055a0c5c097021f00242e48443079e0c0a051c09703be0ec46a4800301460b2c08781790afa01ac258818b027741142fd90d4821f0b2c0bf86670b5a196c25a857d0abe01ac087837b07b6384c27d40a38006025c6a483b10096077c0bd817d0b5a00f47c194e506d601ac13981cf0bf63d7204bc003012e087c10a83c706f9025e04b80090356089c051813b009610f42218fb908dd04ee04b80090356089c05181b9088611148ad8003029e04ea0dcc13d001104ee1cc81c70025028e00180970146002409d81b90432012c22293c909964d1403641b9843206ec6f183f70aca0ee404281cb02ee062a051c003012e04ec10c8009077a000c04b813b0146378c163814f0012078422280130146) (q (ReplayFast.packedGroup 6 0x122c92a8b510c362bec252933f042a1bda01bc6df006d045e2bf841d01fe1392087c11d1695043605686bf0dbe1b5c186831515822a1c532804f063e080454e8a77021a0324a35913714a201342ec818714e64952086c6df04021b5c560830d150e0c7c53286bf141a0054499913f1542011c55585c5091604343bd87f528fa231ca3482a30bb22acc5288069094a485a086c0f30cee1db43a092ab2a121a945598a510b9a01a425294d881bb18d451040ad815a1afc346868f0dae0c3418a804f021e01641598097227e429406e807b0b8a429489f82b30402190c1b982f9021a51ac985831707221df43bf912f0f8a045c09e81451b5232143688d90828b1444a99413d99b230ec66341178c6a2ea406a91651899043616881011e050376100890901aa34b46218d38812f01641598201062a0c343218373024e03742e28097021a18a408b410d934603544c940dd921203544db4059861a0be408685c500b2051489f807b021a171409e80dd0786035442e90f880b3190c1538d2f00b2295c31a80c928d60c7c89b8a3f009a061c61f414584020c54186864306e6025ca17813c812f417c85b8097044d04f609e80d5116e295a09eca670c522aea08bd42f107d043e18686d706e61afc2b08133227e015c087811700f6308409e814196222d641178b46827b18d406a8b23154a2ca2099c30d0dae1afc2b0810f0566045c00e81270233253c06a8940822f0acc48480d5023a2c92087c10d003a283c61080d513fd04364848a7f1a6e0352056c6d70159039631b80c1222d02b635f82f9061a0c5402780a3015a34bc8e780dd024e037c02389c1134620fc4ed82010c52168c311831706324c2c4d840df808e036206ecd2f15762a245338aa3040218a42d18623062e307c18c930b14f1036608e894e815b0c3417c91cf014e0acc09380ad008e032e41f80cb01ab0c7c55a40cb8c6a264c4da86290b4608045d48623130251ac5f040ad814e049c08e82b3239e4ddc0238941128a0c7c33b827a814f473c17c80a70196011c05640cba39e190c0ff80cb063e5144412878507220a9ca7b805928d61ec2065ca8314ae29f415386290b46310c3118a81062e127401740ad924a20fc490892904020c7c055c2a70c524f62053d377014e011c05240a78c8604840ff8c21141244f44fd89ff0c520c7c31140a5924a246449080a71251028e341868d0ab2144c71a91bb0ada10cc07e8bf681430cd44d94097a8d60b42040c0c701d101ee080922880f32cf400e8d68808718b45004037802a0042017d4712219006654b811b1679005e911856c8027004c00ac12702422832009c933002304744a6400d951e2cd40558d608017002c01180271541002e4ec8029126500262938918800f001c001c00b002e002400185b1015a055400881ab0709000e01780090006004c00b800b001a028c00a83f902ce05742b281b4802b110c9c484b11e3e177c00a8018805f005c0058009002600340aa83f8803302045b786d316d100360d580930445002e00b80030012002c0d583890012000c0098017001600bc0d586790aba00340bb80990086089c0eb86b709d213e427784f5080e012c8bb80fb20a200f2006c0090006004c00b800b005e06ac33c80370086089c0d785df0126075c00c86b709d213d403c840f0b960bbc00685410c12029201bc00b008e06e2017c1ab013a110c25885df044d002e05081470016004c2ae8679001217241818003002e00bc1e49177014206542f28695087a00dc234804700f616bc1f4801903da3e947ea81bd20821acc8ab810d039a47e203dc55d0c7646c433084b6806f000c2f280130cf21a5400b912b010211b42d784f709ea183c3319033050e22c4456828f115500be004800b0b920c0c00180130cf215742ef83c922ee00bc0bf8037011a1b9201bc003002e004c017800b03ba011c065402f80160024009855d0cf217241818003079245dc2ef8445014200dc0ed91b10d6e16bc27484f51c3e00bc37240378016004c00485c90606005c050819503ba0d9401b857d0aca01ec2d780190072037203dc57d0cf21a5433182f512e649ec14788fe806f011c005c0a1028e000c00585e5012e005c00986790142157403d846901aa0fa400c80370b1a03d4a238de11c0606c40004037831600da06ac0130cf2157400185ad067e05ec01e81451c06055c709407b8016005c03d400b812e000c00986790aba177c00580d503b61adc03786e50b31035600b801300060774065c17d02fe177c1b286b30afa00e407080e501be14ec081400b8006004c2ef80970012005c33c80a10b96064400581db0d6e13e4886806e8017053c0ee8365019616b400c81630015032e1e2837b1f7e43247ba8eb9040a4002050c0090886005c0098003014212c49c485df00f7020426e88b0806f0504822401980321b346c6401993961b3c4f74017806e006400b800914b6006400480130d720e647dc8679006e005c2ae85bf0432032c06a81810b1a172c03d81c907760e4c9fb91770c9203ec12a88d480f70e640c08185117604a403d8123007227e206ac0cb00320864004801300063ee401b80170b9617942d7806d2255032e0098fb9002e00dc004801904321ae41cc80432792132c03680bb01960eec1c982551066234c0918868819720c445d812310cd) (ReplayFast.packedGroup 6 0x2a3477a8a44827b01541898019051a00dc35f85610dbe063409e81b30396010a02ac6df00a9058e54b8163124e2a5c53d86770301015618a8055239e0c4c00c828d006e1afc44d86830dae045c0e681a7039e0ab44ca84851975073644d828d027a06cc0e681cf924e2a5c5458a8f05e631ea09ec28d027a06d20e6c2ad229e06a202ac30d062600dc65c89cd239e357424b80190d7e0be469486830dae045c6bd8d6d0cee175c1e681cd062e1e1c02a882118c61ebc138845100a614cc59d8b6d28d633f20e6c9cd051a04f40da8a952616072e08d81a88393283c00e8aac838f266400e893c8377040471641b9937e26bc22989a0836b1cec885417b82f616ca0d9c51f253d06c64ca82ad139906a659d82ad1605069e28f927c80331b5c00c40dd99062a52042c6770765006636f801901ea021418980370d7e1a3434780dd227e0404023807b0c563c5416a80c92782531a06ec315009e0c34080862b23760b4416a946b044e1c5c79d902b02fe09342ce8cb5197632e464f8a59185a14141f04019810a0c4c01b86bf0ac21a3c36f830d062a013c00c913f0f16069c04082d50202011c02181a100f2171406e8215298d03761b680dd1d06034478941a7803244fc0bcc68d01460e2a06ec33506662bca040c56127aa020403cc0791af502069ea81a109a6129423a851f227e01d46358057143603cc29c8d6c80331afc01b8313010a1a3434186df061a0c5402781790ac204048dd80a1010200640d891cf022e533c2438c7f0cee06a440281a701ba2a520d8c04302362c0c59b8b3b1f962cca0d4c74125562ef459d40818a3e02020d3c11b16062cdc3368b3a814302840c5417985a2147c0bc913f1d1a2f4a0bcc2d109a6156408080ff1fc21f0a0abd1cf1515052665a8c9f191e32bc659850101e60b0a042c313006e052404280f502ae1a3434786df062a013c080862b237605e405e8d1101924f0439040bda14a019405e80168317273c4d98995139a20fc279918f0cd9055e04280f502920c4c2ac80750d060c540278157044e156407a807503aa005c89b84f10f85055e10180750316055a042c30d02920c4c1b5836d062a013c36f86830d1e1a3418980370d7e158404281a909a604dc0808179008e069a0d4c68f0d061b7c18a804f010a1a3418980370d7e15842b4929f020246ec0bc84a9034f010c78185c50343359c02b8b32831b2f2c4e64085840603fc0c6834502ae075475980851c4906362ac807514a61f0a0c5cdff0f8506065008a8b151e0604029818589be1a820c0ca7b140203cc5008a8b151e175c9694149829245ec88684f1005e03d42ac8683062a02443e14179939a20fc49381a71329028605089ce82930c34346942f062a013c36f86830d1e1a3418980370d7e05e40a490a7215217140c080471ace24143148cb0830342a47358e110ab205f40428c95214505f64e6883f0c5226520bccd7b1a562cf465d8d751a120a0467f4149850205220b3c0f308ae042a050c0a112850526218814882c729ec19a8a0082bf40840418e6282bb19dc197956681bb2a5c54580dd151d055e72b8085206d05263f98b1482830acc5a78b4108fe168c3cc94f900522bdc10a8ace81db2d4451c920681cf2c9402b8d3e815b02b449e812713f502b608e8121124100de01b86bf0d1a1a0c36f830d062a013c05681010c5502b62c1942505f203b410080ad27aa44fc48485c501ce04360a08b5e81cf50941b993d51212134c252913f08ea015c6da8d531b2a36bc2a7831d076e10542148a4d0f4e02a43c280e7051a0e42056d4250b0603b4100851f05f204345af8b1116b2140c31480ad1982310458f410d8b0603b428f80ad284a080417c8cc1027a0a341c8877b0efe1f14086812113e504361c08561003a24248e78117021a0d4c31b91cd22ca15d2086ccf1195a292c6a640ed8b06134c23a94250a3e0be4100810d27aa44fc2528149018e2e0407480ed01520a340ae86f702ae2d5c60a8b4b23ea2d120aed13f06e6015c19483910ef61df43d48741225e05743768d891b4e3b8c6cc415d9a8e34fc91c8d34829308046608149004230740abc0d516d5052660d8149103a2094897878507220a3414780e719ba333c23e8cc4821b02b410082f9198204f41468391021a1dec3bf87410f8a055c8f18b2d1652292c58041579626514458e413d8202039a086c20107221dec3bf87410f8a04348f18121137e264c525883e821b043409e8121135d04f606a8635233233aa086cc8d28a2326a056c0c7020203a201bc0ad06e61afc08686830dbe1b5c1868315009e00dc100813d227e42940ab82a5221604246728cab19ae0324a35831f0cee11fc1e691370c8e30e20abc30d05f205546a9815707220c5c18c930b1a39055e89f8d95214a36bc23f877b0efa1ea40ab8da3082a30ac03d8db482af03d474684a909ca005c209804d24810556852913f008e051c3bd8391062e4c2c60241478f521d040a480c928d644dc02681468293306c602863923c6227c6a34147828e49543768c7c828f351c69a85d708fe42aa09ec13d054a049c4d0413d824e27cc4df89a1063e114ca3e89af0ef651ac3a09255131900de36f8037023a302201bc6bf0dbe0c3401b913f04021b5c08e8b2d16be2d1418f947d008e1dec3c0810f0f521d043fd85c52472))) (q (ReplayFast.packedGroup 6 0x3d3a03dca0f0e6e283203cc1211405009633c80010ae2475c07a843709c9007e000812700f2012c017807b0e52125c012811b0a1e2cec59a81a916062cdc2d186290162007a02cc7950f2e1ea489780588103357c3608d5c80f715aca6a4079824e00042ac857123ae03d401c84e309d604440898079004a0c54021889b02f2080c7258e5f033638c203cc00123ae13ac07a8111022614742898571093a00e4093856b1aba355c6ac80791abe00144508cf31a3e0a8418a8caf1e2a05e4116815e80f30064657405980f61142025c0010c39010e21a923e805f00049c7401f93d21bd426f865080330ab42eb86c10319000636f804b227e000400c86e3003e016401787c109a6129423a8095284a147c35f80d700ae0c340408d28805f1b7c89f8a8b151a1afc2b08043152a00bc8528317151e0f3436b90a5151e1afc54b86351741012e18a8001009501be2d284228003016400f86e30d7e00049ea8e8d0952147405580dc80031b5c36f8059003e1b8c00c86bf0d1a0c3418a80a3000201e428f84d30afe11d4253806f139a35ec6ae8d291ada19dc19a8053030a059a037c47511360be404b810100dd025e04b8d2b1aea32ec6848cfe812f31b463f81490cee465467b8c5319e501be082889b018e029c0758bd104563f745dd828d00de3bbc7a4905b1d5202841308053196501ee29484c680f32a5454b8a5914f62a4428186291392168c0ab4001803e1b8c18a889b0d061a3400c86bf0ab200e428f84d30afe11d425380d701ea09cc08b81010f8600040c98a1480b3016404b913f00f644fc00f86e3062a226c18686d70dbe1a3c35f8561078606cc0d080790f16171404f80571ae635741db8037091635b425290f2813f1afc0c08b03166208bc59b4097819a039a02cc047019a006401cd1cf0079007e36f80190dc6025c01c801f227e1afc2b0805901be5094269803327aa02b404f89090d1e0c54076804f29ce03fc2e28f4b004204c444640df8d7e1b5c5608057141d016636b8019007202540d3801f012e1afc560868d0d1e0c5402c804e803f1b7c08e8039227e025c00c801f0d7e06ec36b831516be2d1c6228b11009e14442d180df169a03fc2e290c10f322d4a06fc6d700ea037a0ddc03903671b5c0d941a7807212a4055c01700ca1b5c18681a680731b5c04b86e30032007c35f856105f2039c066851f09a611d418681cb0d1a1a3c36f8315009e160c10080ab121203b401c84a101fe04843f740ff968e2d7c1178b58807324242e28201095e00e407f8121037503b6588844b19c902ae2b08421239e15fc3ac80ed024233544f9883f0156276a076cb4716a62d7c5ac82a70a1a168c31480ec8397039c0e58209022d072e18a80e7012e25ec100811681ff25ec11580ff12cd06ee575822b15aa03fe0988f4a812f006407f85cf037603fc89f809703960c3434786df062a013c0e790c1094a0f0c0eb811d15422aac55c848b0b8a4a120ebcb45169628e424585c521e5073e0e6811d150e2a845598c17155507365968b4516a2305c5a541cb808e03fa04ac4d3012a4a0a0ddc69d01fe06ce18681b281ff025c37180190ab21a0c36f830d062a2ec4073851f09a6045c0dd822b02e6040407f94c50f8506ee5eb8bb10d3a06ec1b5810101fe1f0c0538fdd1ba622320ddce071929045e18a86e324264a0c08b817983aa089a08bc31504e61a0c07a84d30d1a156408087c31b9237f41268e0c81cf0c5400c81cb0079029e06382bf01d5025e00c80a709a602b404d8096815b1a342c14097861a029c04b80190d7e158417c8315009e02b40738179003a0ca44828201022e0a9c09081c682f3190c0bc82a7127a2c2c58387e12276153c5d541798c6a04ce06a8b0116462c948d48b2881cf134c23a8561007251e4a7380e7003a0ca4482811705622df208bc3910ef61dfc3a087c528a219b465140e7980603545938b250ffa2b22056c315009e1a0c18680a709a611d428f80970d7e045c25380ad01ce0a9c090899681cf035409089b50a5a26e2056c0e701aa0a9c49e8b05015a2c22073c94116462c9c056c1ff1885029e053913f02f21b8c04b80a7061a0c5402786bf00ae308431a804701aa015c89f864316022c8c59491a901cd029e04b869d0d7e0c3418a804f0266028c05680a7054e049c08cc11d0231025e00c86bf05f20c3404b84d324264a0c1398317012a0c54619804f0376072e8e7804a83770a9c31a80cb03fe0e443bd877f0e821f14a28866d22ca34c204bc30d0d3a025c0d9c0bd034f006401786e306d20324937409780321afc01e91cf0d1a1a3c18a8097009d06362888635184618a432f41818dbe2cea076c9eb0c99035e6358b3c805f45ec04a802e80ab03b45a5403781e614e200cc055227e0c4c00c80370d7e1a3434786830dbe1b5c1868315113606041c5913f051a063406b84a5214a03740d081a90b8a015c8a18d7307864f1a06bc28d031a44fc2ac81a70362171471680d701fa521a0d8ccb1055a359a0d3ca95152e2a345458a8f15ca29ea0c6c1a701021e2a0c0c04700a904f60d8892680ab0c5402a40d781ae36fa02ac019051a04f40d38313006e01544938995055a1b7c4e64055861a00dc189889b04060064146813d034e015434786df036a51ac11381810376035c2e28e4b1a42061c62e418194f6) (q (ReplayFast.packedGroup 6 0xad48d94019a81e2b72009c123107100460a181871f41003608f886e800b1cf44084001862600049c78011062a013c186800d000200143948012802b024c1134013a386004c5468a59152a2a443148015124e44fc9bd834b1516195454740158b8a470c24892ad0f45004e99380150032007c2b78013004a27346b98d5d26f602c424585c50cca35b2012c0bf0ade004c156802526f615c440a834b08ea0c5c2e6802f1ad6356469287391196317c3d687ff0ec6039467c402f855a144405f8557016218a40a287b50f721ea48a0802f076e168c40583de805f153c68f8d570e3e2eca012c2ad138620fc0be848b0b46153c058946d09b647ca009c995195e32d49bd848b0b8a0d2c65985cd0025007e4a18b0316762cdc89f937b0c522cc459a85a30e1d00669938cb1138a2ccc6b389050362348489f937b0aae02fc05886291aaa35841ef87390c6e31743ff8cf4802b4c9c00a811b16062cec59b84910b8a14440588629246e4ab420a871a802b046c599401180024e3c18a804f001a000400280190022451c99391c30ac2005400f8025227e4dec2b8834b08ea17342e2844b15722a840098ab2804b112c499401f923244fc00f4015955628143a4892a80230064394800d000a4c9c00091c3002a0044090801f941a2824501802f13f5006609380150e520474000800d0b5e0be4002830d062a013c00c9327003e20fc5ab8b4116524dec28886cf0b4608042e2814120b9007e0008005001a4c9c18a804f05f200642d7801f2386018c0588571102a0d2c23a83170b9a00e49bd85c5004a1df43d587f704020e4430a86cf168a22945a84039929a2514017c6cf045d00962a78779225e051402a401f961e2c143f0913b0d9e171424590fb21ee10fc87e4019a64e470c4828201228e205418b811d00c62d2c59f8b070c521b3c9ec4015800215ba009c3b70a9e0062006c001228e0032008c121140900360028001001a470c00883150626013c009913f26f64e3c2b884750072007c4848db519ca00546ca401f803e1b246b9401f803e44fc01780248073025c54a402f803e44fc05886c90102297c6b6401f8d92359a009c013001a0c4c0088c19139900560588a5f1b5d004600082f9000a00348e18011227e4dec9c7857108ea0c3418a8313009e00544848ac11b6a33946d78d950162266a00ad13f002a007c6b98d8f1b4e305c6a5401f802a44fc2a7802f1566007c550402fa27e005401280b10b8a00bc7718a4d0f6a10546b6811d028e0732017d13f1aba0424100811d02aa0732012c54f198a335c00fc3b70bae171400cc3cd0fcd00565558d67199e043c152820102a900460008005002600348e189e113e624cc1868315062626fc0dc804f139a04744a691d701ea2f0c289851b0786263441f8a1f13b100361898013000a00048e18011061a0c54027800d002a44fc9bd938f0d8224243678d751abe2a5c6b78cbb0162297a00ac001000a004c008830d062a013c006938f238600544a78935023a273a00ac83f2386155431a86c5132a250c493817d027a15bc05f80b107be270a006d1c3002a44fc9bd938f00ae00340868908801b007c0068b03166e0064500401f8c6a018c0994015a38615840e3800917964e3c28882ad107e036405886290c6a3fdc00a4011800215c48eb80f509d60444048800123ae13ac07a8113062e146c002851309fa470c00982f9107e0c3418a804f0022242449a89cf13462704697854f0162051431482650f7a26c43c2946b03ea1b3c1c840118d82004409e818a802318d441f8015003e24840088928803f0acc0654015933226dc69b8bac8027001418a8fac80230a9c8d440058002470c000936b062600048a380050022249c000856b1386143c4e6830d009626cc4ca813d138e154c1e68013005e20fc0be80b108fe168c1a585cd00b20fbc06783df0c6e269c8ff87ff12861ce44c140138ad6270c4e7863511661b049a140118002451c002800105f20044499830d062a012c02789251242004c00a8935005e20fc36789191a12248c3ff87b300e6089c02d8eaa802b15ac494850d0d8a0292009c2a70ad624a48eb80f509d6144c089883f062e1b3c2d1890c8023001400a80130d9e0042009c015000a00440028013005e20fc25c8315009e005402580010ad616bc100811d128a252410d8553079a1efc82e893f0ffe089a00ac0250027001400a801301b21b140084013862a013c18680130566046200ac0050002475c07a803909d6044c89b831502f2013c10080150d9e306200ace6101a2040477940058002451c000856b003e00545458a950b46010c0028a0100962a3c029830d062a16bc53d8a5911364e4453587ff148a01cc0c38ea0800b010c000856b003e00545458a950b4615c48eb80f5000a13ac089913706ca29140fc83150b5e06d416881792071010e00a801f152a00042b58a970d82010c186804b02c5010e31a86c10ad62a2c2b891d701ea12742758113151e44dc18b83cd0bae314c0268530802b1ca4000856b003e012c17980430b5e009403c86cf002901e60908a03227a281c0318357216a27e43ff82d0808700042b5801f00960bcc1048097008601e4090807b140d010e18a804f041200042ac857123ae03d427184eb0226010c89b81790129025e36786c9158102567f190610336) (ReplayFast.packedGroup 6 0x184c0a040a3938226fc0e589b680df016c01c95070092022498c81c525de01bc9f1408980c227ba037c509264601bca0a405b80720c3ca8391a30d72542c1cc8089058e1c6405180ab015a07b443c93e3025227e402d8812815b08344ff40ab927e250449b80ab1275028e04491a30072542c1639507061e1c6435c839901464c640569525263502b609193e3030235f431340a3814602b4a9389ac815b210408f891b123e02ae0f988128147249408f89bc8113542ca8392bf0c3e1ae41cc831715961b648d1803905a63d345ce931901122384420887925de4e4408d8f90811354a4977822d0146048c04481290221022628492a5206204a440780890df22812051c50901461d7c40286cd2549028e9789359123100e618795070576514c16282c9051a038c01c83990746083c00780490156057405181cd12a208b48428cdb1bc5028e056934b02ae08b484281b1014502b628481a7015a06cc2d28123163e0f8457741a7845a069c0898289142642120d3c22d065a048c0e290848073038c187945305760b141649507051a0124055803902bb05745868ce1199a4c5400e415d814e069c0ae8aff024626420aecc9d0a1203fc588815d158903fe19681231332268c03bc48d043500e616482c50576514c055828d01fe00e405480e10172244c0e6822d25e601840eb813d272201dc03e8e5483af062c5a4930916a900e601c81cd9636346c68c8d0b03971b0400e4039851a08b401c8b5b13de36dc5df82070396021a01cc22d00c200e402a813d272201f40e5cf3f04b63ba201cc22d02be49a41cd818b16ba081c01c902483174c044034061838a01844a540ff85920b1415d945301560a3407f80a90172062c05681570a1206cc24c91bf02462c620d9c93f136201bc4aa418b845a062c05181b102462d7c5a58b570cee18e4197848d0a9a15420c5c171031606c60918112831718dc37f81d9159e241424c85a5245905c60e286ff107d03fe1468ed90c3e03fc05681570a1205c40918b1f244a2c5a0b8c93f136225542d289c881ff0a3411680ff111a028c091811316be49a4197820707364092051c1c513e6028c4a68639065e1e9207fc5090c6e03fc0918113254a20143a091e31c8a2d3207fc1c5254a20143af874126b2478c4a740ab81da02ac0ed40ed839607fa055c0ab01da02a405c81d7039a2e2420b8cea81db0a3476c861f165e03b431c863519dd03b60768123165a391459240ed937e39144db40e3861e541c15d9453058a0b2435c86d92a164afc2d8839901c6545c07f80ed186e151caae862681db0e6415d82c5059205c45ba8c2919361b34076417187320b14164818b03620b24162839903160c5c264817102462bb20c5c97d1342254c36681fc81ff542c16286b907320b2436c85b10576514c066926900aa03fc0c58b1b0366311c4d68d190b4a081c028806d1d51062e116816303162b445b78051249d062ea18818104b63cfa0b1c98b0316258a07fc6d924d20aec16480ff0d9a055a07fc2c50d720e6416486d92a16514c934805502c6048c3668ad315f607c407f416385921b3442240e3a8a6541c9d7950b061e541cac385bf058a4afc35c839905921b642d882bb1596514c0718b9919da31540c0800701ff050c0b140e38c3e03fc07180e1017244d43e58b9708162e5436e92ad172503fe93480ff02461b344df421b8a9a4c0a0dcc8550436214a0b8c14302e207c40dc421b865e2182106c129165508162848a0f140a27f497a848f1031080e08d816683ff353c595801d1a79068633b822d0c72068438941fd83e6050c7d541f58a9a210a0f6d5251635079641f89e113b2033c32e41e1823626fa0d3c1a71341076e4c9812316010766684852e83af4e844df41cfa47626da0e6c6ff16c5072e6a781c78d8235420ddc6c1297d06e61cd8faa836b4cf413c40878cee18e404341b383660ae41628a748367288c15d8b8c8363048c56241a980aa41f20d3c123161d06863b0876f05d905c60f881431f4d00160028170831b1a2c1d5418b828607cc0b141859636018c57c418183e6081c4c540b7872a02da0beca250d82289a0acc6c1126905460a8817d250205620a8c17d1c760544724417d9cc24a047a74167957a282c00e8aa882c740ec78d415f8b362b420abcb1d024626ba0aac97f067a24fa0a4ca0f024624d20a3c11b1581051649f801d13510506290894e827b2d6c3608b5c82671d1c3544119853e045e0a18fba82271b1c3668b5e82231b34506410f840e035201ad12b00690436363894e82131bbc77f40ff8d9a2cb2078c5a5053e42d2040c081214103b62d28b7681cf19c492a40e5804e213206fc02707e103762ec874480b3016413b40d9818a52ca06bc6311db103568a484930b4e325a067d4ed14c101ce4c0897f00e62632065c5b10f9502b636386cd1a3902ae36386cd1aa5029e2b09328814b124c2d1921e8147028c4f9405b83f2016a051c9bf23c626ba050c6c101a9027e366892e812f1b1c23c4095849e0952040c397189501ee000916080f30bec3ef4073853e0572031c33917d9016e1038a1080b346b462b40038006413a02ac6bf0005013e2418fda80971b344804043830e19dc18d81eb0bb2495440e88210ede46ac3ce81d101e24ac201cc32f066a2c6a017c89913a5009606285a0803f))))) (q (q (q (ReplayFast.packedGroup 6 0x155c082801b062234646db80c3067605246a780f323c619dc977881d1042208c3fd8239021601f4028805300fe321c6d5820f0092055405c882f19c105566cf804d1b625294209951b0b9a185c2df81ac8293006c0828049060a367c643849100a207e413b80591042003c0af87030ff6022c96692d680df006c037856107ae514c371856f003a086400780490b6a17440c590b481ff048c004406f8012048c014c01d0092241a004c105062200a42b094530dc64e2c2b78049001100a6014884480c320fc27f8884805307f4987801b00520c1402481050112142407f811f00c201ba07fc9b1134a26a42a68c5a80c303fc030406fa8260414037931881ff07f498794130292030c28481551b9a03fa0aac50912ae073c0c087d3107e1f1452589928293142406185a5053e340c3098ce9100a14d429583810e822a9c261921f02161a9c1e589b908ea1fa2030c509023e07f40828149138201846818967030207644d14061900a1d7c9ac89a2805307f40828029261e26b44bf89b10a1217640aa86a710461f5c4428049135100a60fe810500520124030402983fa0c4442381ff0366012401441ff820a07f41888145a9c60dc2014c5091a06018c4078b7b130d00260048029028a26ba0fec6d900360c441d781f58356561a0f9c0b3126907c6a148a0883db11d424592430cd5078e5bd882283c33e0c41341db803607e4031800f2079075e4db8453133107360118e6f02361bda0e5ca4119a105660058158805306c414e8e2b0b6a006c01486b1216906ee28981371c6a11d421640c181824eda0dcc305165506de2a6848d0e89037624c80dc8367006c1e94029803606c4715829d00522b1a0d8c01b001e0eba0d3c2ad2aa10686187801b041e4d6a0c5c2b523120a7c52a418180920b7a0b4cd0b199a292c482416782ce0aac1488b1c82cf2bfc14f8b0e8147028c67082911a31058eac28f068107020c49d833902a9055e9458040826b0ad414e89ae8267293c0558a7481db3e3485a81691d2902ce492891f12660ccc18540ab853e050c13b833900c6184440f40598672176402c40a385562e2a041c33b02a9006e022801a807303b40b38157100e2d7200dc039058e0c3c00d914d0dc2028c34d81ab26c60d3406d95070e32020c05581f9000602cc47882930c4d02ce5c180b3034102ae4cf89ad02c6001a051c2c901ea18bca8f408380720c3c00d86e105923ee404181330252028c42840838072006c8a6950705923ee441988470d8e032a01cc01b271a02a41878fb9229a541c146803904ce0f8c1628219271602ac9b183170302062c42d89130a22020c30f88f111c21c3448a40839d120154288932b038e4bc41168767026a49ac04181a19e7e0974817418baa0e0c3c00d914d00923ee401c826707c60b149c580ab03020a3409480b71d12217c42c861f25ea39120c0c1c5019505f64bb8935125624940fa89328157541c00d914d04ce4e2c16283e301ea3ee4024855f0d7e0e6c8bd80ab0d022fdc20f845d019605f409488f111c2114c48a417d92ee214c42a81b920fd032e4138835108e114c41b40ab861e55f201cc01b229a00e4169405ba0620b747f1403980363ee49c6830f242615dca29827301c20e6c1cc86311d12032c0db40318a9a152c482401b807200c438c801b10f221240948828803700c402486e10e320af402d8039061e541c1468191003618bcac88123015504ce09488608157047c490893501471b1c744401b8036048c98c80a3023619dc079958f0aae2aa455b93ab14c6030c31c822d04f21d843b3876312b6529411c881f1562104c8e682830d51028e08d8abe8037155c41f94130972028c4ef89bd13e224c44d6899f01e619dc05f85050c72068438987610ece1d8c4ad82390f22207c8e6801b0265028ea0984ff0a964c6408f893512ee4eac3638ca08063016c01c95070062099c15c83e300924e2c05180ab16be2cb45068b5b163a04363638452815702ac98c810d16ba282c09e815788a60732086c113282219dc0948a050a9a0812055c941129e24640e28453127d028e97780ab024603b40e680a3031502ae0e2808928264c3c98c8509023e01be49a8977043624aa018c05b0072012403780ab271645bc9b286e30a36100401883c10dee043419b8e951d0e0ed43608a38821b253c49b894d128e20fc0dd8944815701bc024805b0072541c14680ab021a2cac5ae8b5b14162d24568813d0cee18d410385a50a22008c248865307c233a4402880d15f20c5c3a08703041e4f3c2e68c4f03c50436146805b009201bc055803927c6044c14692ef01c712642d28129140a283c2a68635243d02ae4a5894f126e25344a3810d0c6a1694246922c80df012402d80392a0e0a3403780ab0ac24e2c8b793650dc613f428d84010062038c0ab888d0236289ca2b817d0c25055e1e0828d02ae0576005811b02b32aac55c8aa10b4e19720abc5a502ae046c08841578d82184a088d0ff10362a8a071c0e303c22a1a071c1110d82038a088c11b1511038e00e811b14fd02ae01c805b00de012409182030147046c05b406f80b600e4a83828d00de15849c5916f26ca1b8c024883f09fa146c200847500620f0405180ab12ba506c17840ad907e02ae055800b03c902ae06780ab02b21b044d189e313b602c401487148157) (ReplayFast.packedGroup 6 0xc4400d8b1b0542018c0d9800f03621b640398305009200e4586407396ba2c6c00d8af906e207e42ec80f7009219ec7008dff03b62d242a484910db640da031cb1b0a22006c2d2806316ba4b9c0dc8184806f006c18894531b724534024938d1f72068407c921317b64a0c2bb80a925e60c5c0fc804d04e600dc00780730bb24b6440f88210f8a46ac0b481d1092223c438e94230c62163a039d2f31a363684a8a8db2806f4bcc01b80a31b424c246d94063829e1b642d880f080b3169405583e119d900de45d80ab11c100c60048037034221ec188801b001200a401b950b041e55a40d08305074a012402c8499062e00c4031854d162e28145928453160d018e31a85090ac24c0c98c40318c6a142424c806300624c0c43640318a9a00c40c08acc80c716940b386350a12487c2958ce880b3126458f8b4d16be153428485670fa61f146818ad528222c7c0c08b5914962c4201bc037062200a407c807700c60164094885e80b300a424c8311003600dc07c807700c601242b08bdb018a07e41398059001e223489984b5206e411411d902680b34a0c0268bdb229a0164471406380c62f6c094884e80c718d42848049229a006c0fc807d00c606cc007831701ba4b642a6881f0f8a04a452e807314dd018e24c850900c60c2c094833314d101f631a8509242615dc18b803101b901de01b8fb90052245c7dc88bf00924e347dc8311093201dc8a6801b00fa06cc007812903f24e347dc849900ee14248a68a79155a48ec3e987c500e64c7a03ec4990b4a04a453c92f5155a0a7c9164077815215dc13991bf121d00de014800900ee21ec03e806f062200dc03f81b3062e04a4024808280ff130424c830b02520ccc4ff4037893201bc31a85090622466c024803100fe06cc18b80dd006d01fe24c85090ace1f543fd86350b4a487c96b82ab15d901f603e869d0622012403f81b3062e04a4041c6350a1227e4502854d01b901fe07182b5053e27f203ec4990d3a0c4403e8145036501f631a85090b4a01f4024929d02ce00c490f407d8b4a4d241858af115de19dc5c24077801221ec0048077234621f203bc0290012006c188807700fa01fc1b886d9075e06c410c85a50b623f349df90b480ff4b24a08407d8d72504203bc00900360c4403b807d06e21b641d781b1043216942d88167216901f690c92c9253a02a458f8b110dfe2d6203bc0090d7221f2039c295254a014e0408247204100de9818af08053002400d8029006e083c0d083d7129500de42280090052014c01b80f9229a006c42083d722de4d94a29800f09fa11d4059808300e500a6014800900360c4403e820f2ad2068418283a5009224fc4a6894f12820c5c4a386370a1201da03ec84500fa03e48a6805300120c44284807f04da01cc0d9407f80a618d4284807d01f21584024938d229a0c4401485d900fe05f404181b3062e4b6441187d7110a075c4d440838b4a018c09a83e1134901fe31a85090152158407a914d242215dc18b803104e61d140b8848d135101f60298009129a24ec284863500fa250492a88230fae2214024894680fb002449d85d9009201bc4a38083036d014e0148846806f006c188894d129624ec3718053062e0ea2014c0090622006c7dc91a30db225340d8950b127e046449d400980360c4408281fd00121ca437083af03620ea40f3820f062e00a4024950706e2404c01b812311761764028810502364c644bb925510421c0c8d587fb03a618640b0808a806f04140919346805304140fe80090622006c37083a9075e083c014831703ce1ca42ab883f09720124a838371202601f403f88bb13be26f449885d90a9e03cc92a8677006e02fc282881d1042208c3cf89e7225e1fec11c8413021601340f68617133e109405884c480ff13fc08f891f020a047c98c892b03c6495203ec0090dc2006c18883af041e0ea40fe81052a0e0dc48098729282a27c2014cb7f0a2e0dc2004c01b06220024ab4802900fa048c03f8c8728a6046c528407f803607f4004802900fa01fc09180890092033c1eb93650dc64e2c2b78219001e12bc1e081570b6a0572067c10525dd02262ec81f9067a0144037801b0aae514c8cd8d4f1b62012407992550cee367c40e8821104612442a794a5225e1c0c3fd82390c2e042c21284d901162a6c262407f824636dca29814680fb00a4004806f0622006cab481fd131a27cc4df85d924aa208441187fb0fae01f44f783d726ca1b8c2b781e70432003c23a80cf0c3101f608f8933233620fc02484ff110a2782014c00900360c44ab4807d00fe00a400e80890092046c5244089820a01f40448029067a014c0248c648053514c014408980fe01f400e81fd011207f4082811b00920722044d4530092368203fc07d003a0c4400d80092ad203fc08281fd00fa01fc19e80530092022203fc1fd020a01240a0407d824600240378311003655a40fe807d023e158448f804902f901f603e800900de006c1889569233620fc2a586350a1201fc4c09505091a03fe024898680ff152c31a85090ac20cf42ec92d90e8a207c24987c500fe03fc024866a81ff4b8c415407f891a14242d280490c9618a44cc407d83fa211a037c3112a01014e18893650dc611d418581b0801307f40828311003600241eb86e3041e0ea43b58370801303fc037800903fa)) (q (ReplayFast.packedGroup 6 0x1f14536919904be4b3a01ac073005d00c6044802f804e453400c84d509fe152c1818adf006a24e424c85670fa244bc018914d09aa13fc2a582bb018e148c03a80eb15d202a40178ad880eb453426a82bb018e148c07580a914da2b6201ac027229a00d441187d70606135427f923b008e2b8201ac027229a006456f814b13ee12fc1818f8115ba495456b83ad008e2ba457086352a7e2b62018c12913ed009ea838026805f01dc2634027912a225c31c801909aa13fc2a5869d0606478c1978823260608e424c848d090620b402e8027008e302a013c4d5097e011c5ff8ae1023e4734519804d00690066189802710fe541c00c802f09aa152c18191490f9e1d0425f803104ee478c5e4896f1586036c03a403189aa0c0c4b68be50246495456d8bc701b62b0a013d507003200bc26a854b060645243ea87fb0fa647ac24984ff0b4e009c4b692d7021e03940918bc70b9a2fac6288ada804f13542a5830322921f3c3a0807c8033540c8a6802f09aa152c18191490f9e12fc00c809515ae0d1c013887f04ce00c2013c93909aa152c18191490fb61c143e991eb092613fc10385a701be03940878027076e2b8c2e683ef15c20f2c20e8c4f08e5025626a854b060645243e7802f229a00643a0849309fe0254091811f2a5654144b4891d12f218cc1a382c905090256a0784d480331d0426a830324aa006203ac12315b900be01784d50a960c0c8a487cf0e8212fc34e831300ba01d404a8ae9013e028c5fd9255023e2f5451d83471479028e8a88f80813f1a7402e8ae906260c0c5f78c7904ee1cd45fd8bd50ce603dc3dd409586261f4489784d50ac20c0c37083af0592377c045ce890d4649a203ac31309aa152c18181e7043e085c43f80d51afe17642df8bd50dc2011c34d8723179900be26a854b060645243ea87fb0c6a02941468313005e4f341d281e7013e1764448402f89aa152c18191490fa61f1431a8313014a0a340c786210c4a187c03a87cf0e82124c1b984ff062e38f496c93030e8a19cc33a88910ba61a641a38307005e16fc5f2874f07da340c1054089a65a1352041d1c109a901fe416869d00b901f68f1889680ef0b2430f831304a501ce08f84d480df114c4b740639c1e19e423240618dc24ec434d405f834606b444d4059a5fa01647c9819d1e7901660cc81a52039014e09681251051010605c875c807f240c2eb88fa80731a2c9344037995e32ec659852d197100c61099248803707bc2ec818724aa0ccc5394005808a0012005c62f017500160058719000a132c00d883311a604a4428401b86220014005871900aa132c00d82530c5e02ec014c183003f0254128823b1d9d003e2e481ac80170c4400286bf0092006c01b8031003e1584a29857123ae4e2c2b783d7036211d427584fd1c5616d402084af0786083c01c800b229a44dc0d584631c72003c15a937d0552326a007c5ed2abd002e02085b5001e002c01481cd05524bb2014c5b503c9003e02085b5056a073400780ad005100e602085b503e60564a2b86c10221007e18880050d7e006c9ab8031000a00e405b801f1bc6017c0e286bf0622006c1d781b125de04a48a68db71d5a346201cc0050d7e0c4400d83af0e5600e42bb8630803f0014018805f038a00dc35f8311003600fc05b8511003e45349c681b1075202a418b8129038e4cac97892cb0181007e0028031007e02dc0e2811b003d00fe002803100be0c4400d80390aee18c41294039800a1afc00d8311075e0ea4018803706e2466c0d5870680630c44ac380050d7e00c201bc0050d7e0c2418880318036510a014c6c1129d007e089813c801f270436089be80131cfc05a8162800b0c4400d8009000a1ca437083af0752079c107801f001e22ec014889d0a2e468c1a48b2b16aa2d744a58a0b24aa176440e8821225e1fec0248b490922185c58685bf234a0532014c01b0622001437083af041e1ca400788bb003e06c4004873114162c6c14e8116801f007c00d8311000a1b841d78731003e006c18880050dc20ebc10780092a5a0014004801f001e22748d1851700921ca498c941724aa208c3eb8029093204a40f8402980c2251a007c01b0622001437083af041e0ea4a83800e803f006c18880050dc20ebc10c820f03621ca40049013003e22ec018855f1f7203144b093b504e606ac014824080631ca443c401f800a404c00d83110dc20ebc10c820f0752541c988801f1f722f6c0628961027206ac120930700531a5c1aa853f007e3e6c7ae85d90bd60b8c472401f80360c4437083af2a0e404c1d4820f001f07d41b840058012006c0188005003e00a42ac83d722de4d94371856f0432003c27184e909d60fd4020800b1cea3a540b58e3a8053007c5ad8abd229a3ee407c8c10803f514c4894005806200a4004801b006e00142ac83d722de4d94371856f0432003c27184e909d60fd402085a501d900160048029006200dc188801f229a3ee40d080f925e622ec0fc80050366003c18b891525b2207c3e2885b0a22069c188801b01024b047e99021048e5602002c0050266144415a8058800b16940a78d1b157e300400284ba803f00dc188801b141600e48d1956900de2d7457c8951165618d40fc85d925b219dc40f87c5003e06cc0078b5d1416144458682ad00a63eca00fc511003d00e601b8a0b0a22) (q (ReplayFast.packedGroup 6 0x1649d8883680ef0044371871927161c2406b4069800a12643638069077a01660028031034601641d18f6880d33e147c3868b1f11019e0028f5b0b96110c02393651eae00ee01d8836809f0014018806700d23cac0cf8131009e3f42034c23b04863cb47988f1904de236415c82bd110e23cc2d885a51e69019e47a85e3115e176479c82431fdd008e17786b911ea008c2f188af00ee1764803402385de1ae40028031004651640ee81df00d2118c41b819526ca00ee24c88f08047019c17780050062085c1098837110e04c47b88f2104de236414082bb10aa00ec0118e3280ef0bbc47a85e3115e176486281bd1f89019e1778005006241c47f38faf1ea606f49c98131115e013e109888680370044002803105fe006c02780671ea6066c7f685cb08864d9402a8331074601be345825280cf013c008800500620bfc17088011ee20e8c124806f0e123c22027c011000a00c417f8fe71e5e08f41248ff51dca0e8c198870900a9006e008800500620bfc0d1801b1fce3cbc125818d2011006e9c982e11e8a064c7b84011800a00c400d8011272a1ae4027821728b201a40ee404f91ae22ac2f1818706662562008c01b000a00c403e804f11ae468c460950b1156006c0088851000a00c410f83991106050c14e8f9c809f006c0088851000a00c402780670dc61b841ce839b11a623544b9811f054221a41a488c080cf1a7400d8005006226240f38217043e0e6445585e31106018c2ec8f9502a63f3a027c69d21661b0439488d4803720cc00d88690246013a00dc01b01b620cc9098851271a04a405d938b11a5006e033801b11860d0c9ca401b80ce06bc00d4067906621a47b5804f91a6046ca298850803722ac0028031030e09cc42880f503de4e3405d938b1f7242cc46b85e3003617647ef901f073a045200dc18703de013400d8ce30252268c0338091011e013c66c407580021d72030c55d0cf20064317910308720c540574037800a4ec2008c037002201d400293b1000a00c41899587014e018203ac011000a00c4189803711aa1b3403a86d911ae01dc455821700fb4ec40d1407791aa18d4366850904e621a419e92d910461f5c91d87c880eb2354002803106260ebca83821f042e16c446188831156061c2d29018802309cc002803106261b8416490130996541c1d483af043e085c1b88a4311862304008888280e70114004406f80aa431a01bc8d323861afca12851f0e52514c2b684a5227e11d401b93d504e61f0403780a900ea01dc03985d70a5a333c24a8cdc80ef072c6724075a27e2c144648cc480e7332466b844b161101be89f851f0ada1ca4a29809b013a531c8e54063800a00c47b7808103323fea030c1a30746016202ec2bf04a500d638b902b049a3cea017c3150011009e0808252803f110c2b94009860613540048893003e00bc2af80f50062226c013812d24264a0c062897b06ba0d8c1b2896f12da08b401a89790a4a18ec36a8062806b1354018889b025a007c017800912f6009c909836512d20d8c4b6835d12de0c5c07a855f11260c0c2848679006a228c05c851924e500d6147822d05f618a452584d7188100c600488a91f7200be4328083003f007c017801f09aa01747dc889b0256212a00fc89309aa0c0c01880a90172228c00f80f5250601743db927500ce225437f88a70bca4a2200fc4d5003e406c44d40318062224c30f8583114618a426a801f1136049443293c3114d00c626a801f113604940048035006236142c185190d1a22a443291fd182500c690c84d5003e226c09285610062219407a928323d2115493a804700ce02443188fc90912421a01ac4d5003e226c092875d10c9007e00488a924024b2436c91a32a16224c18980351146007c3da83810606225c7e48865112a22447da8ff3037e473201ac3131126002418180b924d21b644544031801222a2017d17109a9007e26a83030db2022a00cc6790daa0c8a004c0190d3a017426a8e090011006626a80090252047c00c889b060624e44b580f50ea603e4037896c8013212c00c889b0012228c26a8577003e048c432401f8012228c00c889b2336225400c889b0012228c94e919b005e5074061803112de03cc181896f23c6207c3b186390012228c05c896b045a2db413c82f9003d00c631c801911360024451929d233602e418189bb10fe224c7e48897052206d200cc4d5025604b4092869d003200be4328009114602e42c185190d3a157c07a804100ba1a1c939402791361354095812d123900664fb805d1239002600c88650012226c26a812d00fd0066004889b024a1352004c01900122f64004802f00321354013812312e1009e0048019004e00d451840278032002401384d50a960c0c01880a913760ff443f8c070556011c31a8629089e12345ff40318012009c00c8061180e00c40774061801200bc013801909aa0c0c20b807310fe53fc5f940318032002401384d5006621fc20b9013180d0026004802720260aec29180c701d602a4971887f029600bc26a8e8109aa105c66f4009804e0c0c01882bd006a28ac03080a906261b840044061805e1354091891d004e12fc26a830306263e0403083ad145e187c51480e71dfd00c601784d5023e00c401784d5097e0c0c51580731f0228ba039c63509fe19dc07983352a56207440f876f225e) (ReplayFast.packedGroup 6 0x21bc41c806d00a2070c74d82431d5d00f600288c5000201d400b87090d7e018c02e88e7007a51ac038403d80ea1c2435f8005118a000446d803d08a6010442b4071907222c42f18229044e49542ec8191009206ac4108f5d143a3f1483c8f7b11f21fec0b985c3045a124496b80d31cf9018e03a87090d7e005c00288c500021ca4a71890111ce13cc17f881f00120124031928324262f4c0ea947900e1018e03a87090d7e001400b8839118a215c05d82ad08a6144c13188db11ee51ac064947909da44da005c011003e00d401c80630002079c03e807f001621248e186df0101002e00081e7019a1b24a71886d00d221ec36f926900163a22040c87b29c601a4436407f823a007c394807d007200d400f80010022079c03f84d310be01a4a71885480ff01f400f8039006a00440f38121013a0004422806929c620da03ec011003e00e4031800510d21ca446a86c500ef015c208406380c609cc4288017024e20ca034c6c505f60a9c8f6945080c7000407a801700c600dca69803d04a64a0c90982bf22e5018e00b8063026e0004020851300ea1c2407a8559000a1ca40348bf70cfe094c71a82d108824c2c13e83f3078901a609b8001008210dc20f845d226e032441a812710a5018e000800504d2005c03a80f50e121afc01e80410e52457416880cb04a60d6c0938854807b03d4000800529a64a0c90981d522ba0da200bc08f013a005a01cc01f0002004400288d7007a018c07a803922ba23d201cc90311ca000416b807906d2075405e92830071018e47280051206235c000805d11ea0dac03c405d8002538a01ec005003e004401e887d1206047443091c31f061afc48b80570242211a01ec0051206235c000946b019203d49e091370072134c0208233006e017201cc847024e218201ac01f0002001418b82ef006a235c48188f500f20c74472930b10f900d600f8001062e0bbc002803511ce0cbc199833511b622c4a35886e806b000418b82ef064e0ca4192831f115e21b4a3588d8803f001447f8915003e234c00288ff0062245400881e7007200ec01a803d03120e4201ac8d3000a23fc00881e7122a00ec3648034809f177479c403b85f20beca7188f0806b00e401883910ef61ea43a08034807319cc33b82f711e100d6470944d12260bd442d8127023a210443c8481019244dc45d9521009a11644854031851e00c4470401f86520c9418f887911c21bc44784011803e004401a8101007500d600288ff11a6040407d915d11e20bec01c868b00d200d41008008807301544c48003001200d602282091081004600f88d3000a23fc90c88f105f600e418a8009122a004401a804f0d1e006c4f28f171db5013e00f8005007b23fc364891480231a44346902b0e2e092436480111e9d00e601d8ed900aa00e200fc001007600f407d87090d02007c221843d09ca15b200fc0010076007c01e8709223e1a0435f80fb22ba018c39480a9051a0014027807d017609cc03b890311f22a64480407d8ab22fdcab8838a80ef000401d911f0e5201dc42288f304120bec0344077800200ec88f85bf00ee20dc423883b0c6a5144984881d107e1de40dd40778002049c104806905f623d442a88eb0c6a30cc98488ee80d3408c7a1824b2099013e00f828d000a013c034887d10da21bc414887b05f60c7c732945080d301a447c806f803a2402034c1211076112c422404f800a231446a88690896233201ec0010076001403a8729020600a43458ed911ae231446a8869215a001420888c48053000402c8e8a803f01a4000803b003e094c3458058804700a411f401f80d2013c000803b0046230446b900d007a172c00288c5003e110c36f84d311aa0acc428403d85020c5c8068005118a000401d85bf0b92011446688330d9208241d088cf00de235436f863d1f064a2c337803d02f501be00288c50566112c428827310d1013e000803b000a25cc004804f11ae231402286c9106608248199021207e3f4c34082dd2a96230a027c0010076094c027818280d3008c00288d311fe2454470803100d20c54129803b0d161b241c14069801225cc39081010d221332018c2a7054a244c7c1885a804700140188023000223fc147806780020c54186800911e208b43884023807600c4129802304d2001409d806711fe24548ae88f10d920d6a033c0050276018e081804f8d161c2201dc1ad0346002201bc7290c6100c6011800511a6231401882990536214411888d4806300040028269027625cc0048045106600c48ae88c28063001413488c505ae0dac139812710a1008e002802311a6231400083788047008c00088ff122a040450c402386f20bbc4738903045a0cbc4009065049e3d52002c3130009006e7b08ff3032640c2008c1971e79001600880050062006c01b82ff007601dc011403b800a00c41ce804f034500de00d80110076079c1ce839904a60164011803700c6093c11d8f60806f00ec1ce80372872561c47886c711e900de01d8399073a008c01480372a0e03ec41b88f10252048c363885510da205c47a40598e523c8a01dc0050062068c2e58443032a4d94023803a809f0e6c037403ba9c600ea011c005006201547bf907d2016262411e81930732020200dc6b905de00440028031003623d4011804f033a06640338247047601dc47886c700d2)))) (q (q (ReplayFast.packedGroup 6 0x3c0018001000a14dc47a800b025621549099283000e0da4026806b11de025c476400b801e000c29b8015006a000400b8673003a00042b08005000e3e0c31886e70015005e00780030a6e23d400a803500021584002812b10aa484c0038f8328d60c5c31888ef0dce23cc2f1800b1d1213fc31482a70d12440467440158a6e230a007c001002e003c00180350002001400a801b01ea04ac0968827008a002454e885301922f0c021884e803700540039283242603d406280cd05ae04b400d8025008a1edc7c18009008622f200dc04d108a20fc0f0809706d201ac41e401585ae245c09588611f0600940968846801f000c000800f13560a9c095812d104e0284039400f818a00042b08003000a190c37382a705ae157c01a921325060c5c003863104823a2418a8009001614fc096800f004a0194a90827f057e285ca73822302a201a4447400f8142211a005ce89062a0024941921301ea157c34985cb008e05e400d89e50202373c8bb4007a50603d4062855f097a146473385830172010434380e9062a023465e4003801e000400a800b000e003c00180350002001400f8027005604ac424402b80ae04740968826804f000c00780070016007c17d80011cce160c30f8125004e18fc063828705160afc18b8b6110c5009e0008035001e002c30f812505f60a9c003850900060014435863706320d6c7228c4100a60b3c43981e7006609ac0bf401f8cf2157400291ff01ea2fdc013802b003e0002013c035000a00ac168835b004e1332015c0c5017210eca5987c08017001c000800f0a121a7401a80050a6e230c015886d001604b441b85bd008a22bc00481f706420c040958c412a262152015c057025a20da003c00f0006001c34e80350002001429b88c311de0a9c2a5812510da47fc00586370dfe04ac05280a910aa036447440078006003c0008007002b005400b8868802b001401a8076800f0bec1538631000200d4096801523fe00bc01688df107e08b42de8045005622e40048007072100be18b8319063620d49bf88ac805b18a48ff82a70002142401a8005025600ac1c88c410c461df442985a3225e031446e810714d900ae10081f7001203d418a804529a62f3c418401585f60494284867910ee18a400a886b063208b4620907b040200ba00ac62905f60a9c092801510ce07dc18d8b610c4604ac43185a310924b8c43840158f3634ec2ef80c710ea495c424400f800600d400088d5006214dc47982fb23fe238c1478319045a04b442285bd008a22f4004947d000f061c015400380024a2400185e5000e14dc0968125025620dc43685a910a9001e00792890006173436a80350002001400c801520ae16fc0168009009200dc17d8006806f00d400088d1119a07dc27f848d02d900b60c382fd2015005694485e50daa0c5400481eb030e3f8c00a8223247a011c1e285cb202a40745bc808f0132405c7518e53025600b200cc6d509a200dc00c400fa512000c2f2800f000100de07e8060801f04b4092812b1062219c2d4884e800f1b540008561000d000e36a8679006a00042b0837f027e0b9c01b8003062a003c0228209096220f441b84832961000e01a80010ac200e418a800280733d3c818805b0486230a01bc6d50cf204fc91880350002002400d8989020208047a78ef3024a092443440358da60002018c12510f500a609288688043000429b812510d9007e0958852803b04ac42a401784e604ac4284011830e0022005c8f523fe2362000c0110002002c00b8913003a23848ff88790d9e00840908840803b004400b8913000a002c33c82f711e2234c000803b006209a4116801f00120c5402480551fce3ebc83e906300f2241c38582d1003a41e443c81c1179e22ea00fc01111a60014005867905ee23c41168269002e00040188029003e222c1678592805300444698005001619e417b88f1045a09a400b800100621c441688029117607ac0c38fd0805308b48158191179e21e409093b11081007e489863711e20c64018801f0d9e51f43bd875f0e264d6442d8bcf10f1007e0f388f1063208b41348913007600c445d81871a1e3fa47f282e525320d9c0ba81730ee21dcc3b792831fd61d6c8d5877d009a0e440e886bf0c8a17343e689110d69005e008800b0cf20bdc47888d3000200ec01886d5002e216c17a822d03520c54004802911160b2c033801f1fc900a60fd81311e7e3cac00fc093030e22ea00bc00b0daa004446980010076033400b8055003202ec9344017800a002c000801111a6033436a867905ee23c401883150012047443c80f52462142c45d88e103d6061c1168fe51fa20b340b98e4d01a2018405d8ee08023002c36b805900f500060028001107223fc005942510ae046c002886f00ea1b5c3844001800a23fc000801110de005c88f805e8023001446288ff0016011c00888f90af21afc037401180024e3c01b87091db1002e00f800100161afc8e1938f0052534a005c0050016004400f8035007200f4462800129c60142011c0230305014643781e711ce014402e883900c623e439489010236215c28f84d30afe129c47d8c4311ed018e00e87291201017600080470422085447c80090b96222417f81310b8a3de2028c8e710de0004458836d00a2011c89f805711f223dc48080850a3a27b447d40519162) (q (ReplayFast.packedGroup 4 0x18f44628001001a21bc8ff80c9050e0a2c160835f1112003c0948838801f22c448180452a42002447d85e9030e04c4027400d8002000c002800712023e0c5c8400b862e0cd48d88902800f000c0028001001e000c0028001118a001c42b800b023e2f14437853711ce0ab4321812910720114004800d11b60b4411682411ea23f940cd90690d1e094a006c005000623148ff80c900222f0c4819521116223ec2f481870bba3fbc1258f388017000c002853711ce001c42b80010c3e002c0068011800a000c462800710ae0ab4000850923fe240c31a867725823ecc402874125a222c4951803e8017187c0028003118a001c42b82ad0002142432188db05a22abc1168fe5100a41bc3af868d25e20b6c83140078c86001400188c50002002c00b8011000e18c2008c58311fa484c18b853711ce0044481863509e6207440f912f0f8a29b48cc80a904b20a3400a40118a6e239c2c188fd0c5247fc5e788db11621bfc116824520f63fc418a8010802f0014001800f0001002e00180050002002c007c6430095002e002800310de000402b80128007003c0058003006a00040148017024a04ac029887d109200744128785003e0a3c153801a803f51f4039401da48a478c00dc87b1f0621aa00bc31d063e21f200ac4cd0d1a0b62007c0210017) (ReplayFast.packedGroup 3 0x1242ad401191b60044473400f800a000c000853711ce003446d8007120223146c28857001e00460868902801f0014001800700322402005c003000a14dc006800712022314000800b11fa36145c8400b91ce002c079810511b608b40088013001e240c1b58677010e3d5417482570211004e47382ff001201140094011820a236c473822d015202c442b801105f2091412d80230cc64eec78e8f5905960d9c1b588890126056c79f401191ce002c08288db045a003c481836b02de021a007c1050ac246c436a83670352024c18a8009024640ac9d88838801b0014001800d0a6e239a006c003000a001c4808f8310ae))) (q (ReplayFast.packedGroup 2 0x17042f287a110722edc2318177262d004e116829123b6050c0708f1d04ea38fc0b2874b0ec9002645880c50eba115418a91e90b820024444822103d1004600080050006003c47e800b10de2f1400688db118a14dc473822d000e240442b80bb01623b8476e8dcb002218ec36a9231116206fc0c38e970012) (q (ReplayFast.packedGroup 1 0x2c437800f11fa00449099283009a0024481836900d6025c47d4009a50601349098317018a14941168bcf251222c42e6800900262224165841b025e) (ReplayFast.packedGroup 0 0x28003000e240446280010ac2003446d853711ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36721 : (runProg 6 (evenMask 217) (s36721,get4 s36721 0) p36721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h70 h78 h81 h90 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u17 := (R u81 Z830 81)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u113 (R u81 Z2510 81) 113)
  have u115 := (R u113 (R u81 Z2514 81) 113)
  have u117 := (R u113 (R u81 Z2517 81) 113)
  have u121 := (R u113 (R u81 Z2519 81) 113)
  have u97 := (R u113 (R u81 Z2520 81) 113)
  have u120 := (R u56 Z2840 56)
  have u62 := (R u126 Z3158 126)
  have u82 := (R u113 (R u81 (R u65 Z866 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z872 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z875 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z876 65) 81) 113)
  have good : Claims4 f s36721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R Z7599 u85 85),(R u1 Z3 1)⟩,⟨(R u56 Z1216 56),Z4927,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1880,Z5474,Z1880,Z1880⟩,⟨(R u56 Z2852 56),Z6456,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z363,(R u81 Z4258 81),(R Z7707 u89 89),Z363⟩,⟨(R (R Z1407 u83 83) u89 89),Z5005,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2056,Z5572,Z2056,Z2056⟩,⟨(R u126 Z3186 126),Z6857,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R u81 Z4578 81),Z7849,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1530,(R Z5236 u90 90),Z1530,Z1530⟩,⟨(R u43 Z2244 43),Z5672,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3392,Z7249,Z3392,Z3392⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4815,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1632,(R Z5346 u90 90),Z1632,Z1632⟩,⟨(R u49 Z2523 49),Z5791,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3617,(R Z7464 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z157,Z3884,(R Z7633 u89 89),Z157⟩,⟨Z1248,Z4946,Z1248,Z1248⟩,⟨Z1943,Z5498,Z1943,Z1943⟩,⟨Z2949,Z6685,Z2949,Z2949⟩⟩,⟨⟨(R Z404 u80 80),(R u81 Z4342 81),Z7740,(R Z404 u80 80)⟩,⟨Z1423,Z5026,Z1423,Z1423⟩,⟨Z2080,(R Z5599 u90 90),Z2080,Z2080⟩,⟨Z3232,(R Z7102 u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z785 16),(R Z4738 u90 90),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1577,Z5258,Z1577,Z1577⟩,⟨(R u107 Z2276 107),Z5709,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3467,(R (R Z7402 u82 82) u83 83),Z3467,Z3467⟩⟩,⟨⟨Z1108,(R Z4835 u90 90),Z1108,Z1108⟩,⟨Z1666,Z5376,Z1666,Z1666⟩,⟨(R u56 Z2639 56),Z5831,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3674,(R (R Z7500 u83 83) u85 85),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),(R u81 Z4030 81),Z7652,(R Z192 u67 67)⟩,⟨Z1311,Z4967,Z1311,Z1311⟩,⟨(R u70 Z1982 70),Z5524,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z6797 u83 83),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨(R u43 Z522 43),(R (R u81 Z4422 81) u90 90),Z7771,(R u43 Z522 43)⟩,⟨Z1448,Z5055,Z1448,Z1448⟩,⟨Z2175,(R Z5619 u90 90),Z2175,Z2175⟩,⟨(R u56 Z3269 56),Z7144,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R Z908 u17 17),Z4773,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1600,Z5279,Z1600,Z1600⟩,⟨(R u109 Z2324 109),Z5731,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3519,(R Z7424 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z1161,Z4858,Z1161,Z1161⟩,⟨(R (R Z1778 u97 97) u114 114),Z5411,(R (R Z1778 u97 97) u114 114),(R (R Z1778 u97 97) u114 114)⟩,⟨(R u56 Z2737 56),(R Z6118 u85 85),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3718,(R Z7534 u83 83),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z324,(R u81 Z4118 81),Z7684,Z324⟩,⟨Z1327,(R Z4985 u90 90),Z1327,Z1327⟩,⟨Z2029,Z5546,Z2029,Z2029⟩,⟨Z3092,Z6828,Z3092,Z3092⟩⟩,⟨⟨Z605,(R u81 Z4494 81),Z7792,Z605⟩,⟨Z1477,Z5214,Z1477,Z1477⟩,⟨(R u43 Z2225 43),(R Z5644 u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z3303 126),(R (R Z7216 u85 85) u89 89),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z999,Z4793,Z999,Z999⟩,⟨Z1616,Z5324,Z1616,Z1616⟩,⟨Z2435,Z5761,Z2435,Z2435⟩,⟨Z3574,(R (R Z7443 u82 82) u89 89),Z3574,Z3574⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4880,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z1841,(R Z5440 u90 90),Z1841,Z1841⟩,⟨(R (R (R Z2834 u115 115) u117 117) u120 120),(R Z6366 u83 83),(R (R (R Z2834 u115 115) u117 117) u120 120),(R (R (R Z2834 u115 115) u117 117) u120 120)⟩,⟨Z3773,(R Z7576 u85 85),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3860,(R Z7603 u85 85),(R (R u1 Z18 1) u17 17)⟩,⟨(R u56 Z1221 56),Z4931,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1885,Z5480,Z1885,Z1885⟩,⟨(R u56 Z2857 56),Z6474,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u16 Z373 16),(R u81 Z4274 81),(R Z7722 u89 89),(R u16 Z373 16)⟩,⟨(R Z1411 u83 83),Z5011,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2060,Z5580,Z2060,Z2060⟩,⟨(R u126 Z3193 126),Z6869,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u16 Z732 16),(R u81 Z4646 81),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u126 Z1549 126),(R Z5240 u90 90),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2248 43),Z5679,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3417,Z7257,Z3417,Z3417⟩⟩,⟨⟨(R Z1063 u17 17),Z4820,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u16 Z1639 16),Z5352,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2528 49),Z5799,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,(R Z7478 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,(R u81 Z3982 81),(R Z7638 u89 89),Z161⟩,⟨(R Z1252 u120 120),Z4952,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1964,(R Z5509 u90 90),Z1964,Z1964⟩,⟨Z2962,Z6742,Z2962,Z2962⟩⟩,⟨⟨Z459,(R u81 Z4366 81),Z7746,Z459⟩,⟨Z1427,Z5031,Z1427,Z1427⟩,⟨Z2090,(R Z5603 u90 90),Z2090,Z2090⟩,⟨Z3237,Z7113,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z795 16),Z4742,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1582,Z5262,Z1582,Z1582⟩,⟨(R u45 Z2299 45),Z5714,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3491,(R (R Z7411 u82 82) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z1136,Z4841,Z1136,Z1136⟩,⟨(R Z1674 u80 80),Z5382,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2648,Z5842,Z2648,Z2648⟩,⟨Z3680,(R Z7507 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(R u81 Z4054 81),Z7656,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1315,Z4971,Z1315,Z1315⟩,⟨Z1996,Z5529,Z1996,Z1996⟩,⟨Z3070,(R Z6805 u83 83),Z3070,Z3070⟩⟩,⟨⟨(R u107 Z557 107),(R (R u81 Z4434 81) u90 90),Z7776,(R u107 Z557 107)⟩,⟨Z1458,Z5197,Z1458,Z1458⟩,⟨Z2179,(R Z5625 u90 90),Z2179,Z2179⟩,⟨(R u56 Z3273 56),Z7166,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R Z959 u17 17),Z4777,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1604,Z5287,Z1604,Z1604⟩,⟨(R (R u109 Z2328 109) u110 110),Z5738,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3536,(R Z7429 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z1165,Z4862,Z1165,Z1165⟩,⟨(R (R (R Z1782 u66 66) u97 97) u114 114),Z5420,(R (R (R Z1782 u66 66) u97 97) u114 114),(R (R (R Z1782 u66 66) u97 97) u114 114)⟩,⟨(R u126 Z2780 126),Z6186,(R u126 Z2780 126),(R u126 Z2780 126)⟩,⟨Z3735,(R Z7541 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z336,(R (R u81 Z4202 81) u90 90),(R Z7693 u89 89),Z336⟩,⟨Z1360,Z4991,Z1360,Z1360⟩,⟨Z2041,Z5552,Z2041,Z2041⟩,⟨Z3099,Z6839,Z3099,Z3099⟩⟩,⟨⟨(R Z613 u80 80),(R u81 Z4518 81),Z7797,(R Z613 u80 80)⟩,⟨Z1489,Z5219,Z1489,Z1489⟩,⟨(R u107 Z2229 107),Z5655,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3321,(R Z7227 u89 89),Z3321,Z3321⟩⟩,⟨⟨Z1003,Z4799,Z1003,Z1003⟩,⟨Z1620,Z5330,Z1620,Z1620⟩,⟨Z2478,Z5767,Z2478,Z2478⟩,⟨Z3579,(R Z7449 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z1202,Z4888,Z1202,Z1202⟩,⟨Z1853,Z5446,Z1853,Z1853⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6410 u85 85),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3803,(R (R Z7580 u85 85) u89 89),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7609 u85 85),(R u1 Z44 1)⟩,⟨Z1230,Z4938,Z1230,Z1230⟩,⟨Z1889,Z5485,Z1889,Z1889⟩,⟨(R u56 Z2861 56),Z6538,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u70 Z383 70),(R u81 Z4314 81),(R Z7729 u89 89),(R u70 Z383 70)⟩,⟨Z1415,Z5015,Z1415,Z1415⟩,⟨(R u56 Z2065 56),(R Z5589 u90 90),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z3202 126),Z6873,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4691,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u126 Z1560 126),(R Z5246 u90 90),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u43 Z2252 43),Z5687,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3434,Z7267,Z3434,Z3434⟩⟩,⟨⟨Z1095,(R Z4826 u90 90),Z1095,Z1095⟩,⟨Z1647,Z5363,Z1647,Z1647⟩,⟨(R u49 Z2532 49),Z5806,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3649,(R Z7484 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z165,(R u81 Z3994 81),(R Z7642 u89 89),Z165⟩,⟨Z1266,Z4957,Z1266,Z1266⟩,⟨(R Z1969 u6 6),(R Z5513 u90 90),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R (R Z2996 u90 90) u114 114) u121 121),(R Z6781 u82 82),(R (R (R Z2996 u90 90) u114 114) u121 121),(R (R (R Z2996 u90 90) u114 114) u121 121)⟩⟩,⟨⟨Z475,(R u81 Z4382 81),Z7758,Z475⟩,⟨Z1431,Z5037,Z1431,Z1431⟩,⟨(R Z2099 u120 120),(R Z5609 u90 90),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3252,Z7128,Z3252,Z3252⟩⟩,⟨⟨Z894,Z4746,Z894,Z894⟩,⟨Z1586,Z5268,Z1586,Z1586⟩,⟨(R u45 Z2309 45),Z5719,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3498,(R (R Z7415 u82 82) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z1149,Z4848,Z1149,Z1149⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5389,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2676 u114 114) u115 115) u120 120),Z5854,(R (R (R Z2676 u114 114) u115 115) u120 120),(R (R (R Z2676 u114 114) u115 115) u120 120)⟩,⟨Z3686,(R (R Z7514 u83 83) u89 89),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z308,(R (R u81 Z4070 81) u90 90),Z7660,Z308⟩,⟨Z1319,Z4976,Z1319,Z1319⟩,⟨Z2017,Z5535,Z2017,Z2017⟩,⟨Z3076,(R Z6812 u85 85),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z576 16),(R (R u81 Z4446 81) u90 90),Z7782,(R u16 Z576 16)⟩,⟨(R Z1462 u90 90),Z5203,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R Z2204 u110 110),(R Z5631 u90 90),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3283,(R Z7192 u82 82),Z3283,Z3283⟩⟩,⟨⟨Z990,Z4785,Z990,Z990⟩,⟨Z1608,Z5295,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5746,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3553,(R (R Z7434 u82 82) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z1172,Z4868,Z1172,Z1172⟩,⟨(R u43 Z1793 43),Z5425,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u56 Z2790 56),(R (R Z6298 u82 82) u85 85),(R u56 Z2790 56),(R u56 Z2790 56)⟩,⟨Z3759,(R (R Z7567 u85 85) u89 89),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R u81 Z4218 81),(R Z7697 u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨Z1374,Z4995,Z1374,Z1374⟩,⟨Z2047,Z5558,Z2047,Z2047⟩,⟨Z3104,Z6844,Z3104,Z3104⟩⟩,⟨⟨Z618,(R u81 Z4534 81),Z7816,Z618⟩,⟨(R (R Z1514 u85 85) u89 89),Z5224,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u107 Z2234 107),Z5662,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3327,Z7234,Z3327,Z3327⟩⟩,⟨⟨Z1014,Z4804,Z1014,Z1014⟩,⟨Z1624,Z5337,Z1624,Z1624⟩,⟨(R (R Z2485 u80 80) u110 110),Z5774,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3593,(R Z7453 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z1207,Z4897,Z1207,Z1207⟩,⟨Z1863,Z5453,Z1863,Z1863⟩,⟨(R u56 Z2844 56),(R Z6426 u85 85),(R u56 Z2844 56),(R u56 Z2844 56)⟩,⟨Z3817,(R (R Z7586 u85 85) u89 89),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3880,(R Z7626 u85 85),(R u1 Z100 1)⟩,⟨Z1238,Z4942,Z1238,Z1238⟩,⟨(R u45 Z1899 45),Z5491,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2865 56),Z6599,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u70 Z391 70),Z4327,Z7736,(R u70 Z391 70)⟩,⟨Z1419,Z5021,Z1419,Z1419⟩,⟨(R u56 Z2069 56),(R Z5593 u90 90),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u126 (R Z3209 u110 110) 126),(R Z7073 u82 82),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z776,Z4734,Z776,Z776⟩,⟨Z1573,Z5252,Z1573,Z1573⟩,⟨(R u107 Z2272 107),Z5699,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3460,(R (R (R Z7398 u82 82) u83 83) u85 85),Z3460,Z3460⟩⟩,⟨⟨Z1100,(R Z4830 u90 90),Z1100,Z1100⟩,⟨Z1656,Z5368,Z1656,Z1656⟩,⟨(R u49 Z2590 49),Z5820,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3654,(R (R Z7489 u83 83) u85 85),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z187,(R u81 Z4010 81),Z7647,Z187⟩,⟨(R Z1279 u17 17),Z4961,(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z1975,(R Z5518 u90 90),Z1975,Z1975⟩,⟨(R u43 Z3018 43),(R Z6790 u82 82),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z498 78),(R u81 Z4398 81),Z7765,(R u78 Z498 78)⟩,⟨Z1444,Z5044,Z1444,Z1444⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5614 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3261,Z7139,Z3261,Z3261⟩⟩,⟨⟨(R Z904 u17 17),Z4769,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1590,Z5272,Z1590,Z1590⟩,⟨(R u109 Z2320 109),Z5725,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3505,(R (R Z7420 u82 82) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z1154,Z4852,Z1154,Z1154⟩,⟨Z1754,Z5398,Z1754,Z1754⟩,⟨(R u49 Z2694 49),(R Z5903 u85 85),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3712,(R Z7523 u83 83),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z318,(R u81 Z4090 81),Z7676,Z318⟩,⟨Z1323,(R Z4981 u90 90),Z1323,Z1323⟩,⟨Z2022,Z5541,Z2022,Z2022⟩,⟨Z3082,Z6820,Z3082,Z3082⟩⟩,⟨⟨(R u16 Z584 16),(R u81 Z4470 81),Z7787,(R u16 Z584 16)⟩,⟨Z1467,(R Z5209 u90 90),Z1467,Z1467⟩,⟨(R u43 Z2214 43),(R Z5637 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3294 126),(R Z7200 u82 82),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z995,Z4789,Z995,Z995⟩,⟨Z1612,Z5302,Z1612,Z1612⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5755,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3564,(R (R Z7439 u82 82) u89 89),Z3564,Z3564⟩⟩,⟨⟨Z1184,Z4873,Z1184,Z1184⟩,⟨(R u107 Z1815 107),(R Z5434 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2796 56),(R Z6316 u82 82),(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3763,(R Z7571 u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z359,(R u81 Z4234 81),(R Z7702 u89 89),Z359⟩,⟨Z1383,Z5001,Z1383,Z1383⟩,⟨Z2051,Z5566,Z2051,Z2051⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6851,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u109 Z660 109),(R u81 Z4558 81),Z7828,(R u109 Z660 109)⟩,⟨Z1519,Z5230,Z1519,Z1519⟩,⟨(R u107 Z2240 107),Z5666,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3339,(R Z7240 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z1035,Z4810,Z1035,Z1035⟩,⟨(R u16 Z1628 16),(R Z5342 u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2492 49),Z5782,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3613,(R Z7457 u82 82),Z3613,Z3613⟩⟩,⟨⟨(R u56 Z1211 56),Z4923,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1875,Z5459,Z1875,Z1875⟩,⟨(R u56 Z2848 56),(R Z6442 u85 85),(R u56 Z2848 56),(R u56 Z2848 56)⟩,⟨Z3828,(R Z7593 u85 85),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7600 u85 85),(R u1 Z7 1)⟩,⟨(R u56 Z1217 56),Z4928,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1882,Z5475,Z1882,Z1882⟩,⟨(R u56 Z2853 56),Z6458,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u16 Z370 16),(R (R u81 Z4262 81) u90 90),(R Z7708 u89 89),(R u16 Z370 16)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5006,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u56 Z2057 56),Z5574,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 Z3188 126),Z6859,(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R u81 Z4586 81),Z7851,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R (R Z1545 u14 14) u62 62),(R Z5237 u90 90),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u43 Z2245 43),Z5674,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3395,Z7253,Z3395,Z3395⟩⟩,⟨⟨(R Z1040 u83 83),Z4816,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u16 Z1633 16),(R Z5347 u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2524 49),Z5793,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3618,(R Z7467 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,Z3885,(R Z7634 u89 89),Z158⟩,⟨(R Z1249 u120 120),Z4947,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1944,Z5500,Z1944,Z1944⟩,⟨Z2950,Z6705,Z2950,Z2950⟩⟩,⟨⟨(R u1 Z414 1),(R u81 Z4346 81),Z7742,(R u1 Z414 1)⟩,⟨Z1424,Z5028,Z1424,Z1424⟩,⟨Z2082,(R Z5600 u90 90),Z2082,Z2082⟩,⟨Z3234,(R Z7106 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z786 16),Z4739,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1578,Z5259,Z1578,Z1578⟩,⟨(R u107 Z2277 107),Z5710,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3473,(R (R Z7406 u82 82) u83 83),Z3473,Z3473⟩⟩,⟨⟨Z1110,(R Z4837 u90 90),Z1110,Z1110⟩,⟨Z1669,Z5377,Z1669,Z1669⟩,⟨(R u56 Z2645 56),Z5836,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3675,(R (R Z7501 u83 83) u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4031,Z7653,(R u1 Z206 1)⟩,⟨Z1312,Z4968,Z1312,Z1312⟩,⟨(R u70 Z1985 70),Z5525,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z3052,(R Z6800 u83 83),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z531 43),(R (R u81 Z4426 81) u90 90),Z7772,(R u43 Z531 43)⟩,⟨Z1449,Z5194,Z1449,Z1449⟩,⟨Z2176,(R Z5620 u90 90),Z2176,Z2176⟩,⟨Z3270,Z7147,Z3270,Z3270⟩⟩,⟨⟨Z941,Z4774,Z941,Z941⟩,⟨Z1601,Z5280,Z1601,Z1601⟩,⟨(R u109 Z2325 109),Z5732,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3521,(R Z7425 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z1162,Z4859,Z1162,Z1162⟩,⟨(R (R Z1779 u66 66) u97 97),Z5416,(R (R Z1779 u66 66) u97 97),(R (R Z1779 u66 66) u97 97)⟩,⟨(R u56 Z2746 56),Z6134,(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3719,(R Z7535 u83 83),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z325,(R u81 Z4190 81),(R Z7688 u89 89),Z325⟩,⟨Z1328,(R Z4986 u90 90),Z1328,Z1328⟩,⟨Z2032,Z5548,Z2032,Z2032⟩,⟨Z3093,(R Z6829 u89 89),Z3093,Z3093⟩⟩,⟨⟨Z607,(R u81 Z4502 81),Z7793,Z607⟩,⟨Z1483,Z5215,Z1483,Z1483⟩,⟨(R u107 Z2226 107),(R Z5646 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3306 126),(R Z7217 u85 85),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z1000,Z4794,Z1000,Z1000⟩,⟨Z1617,(R Z5327 u90 90),Z1617,Z1617⟩,⟨(R u16 Z2451 16),Z5762,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3575,(R Z7444 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R Z1199 u83 83),Z4882,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z1847,(R Z5442 u90 90),Z1847,Z1847⟩,⟨(R (R (R Z2835 u115 115) u117 117) u120 120),(R Z6368 u83 83),(R (R (R Z2835 u115 115) u117 117) u120 120),(R (R (R Z2835 u115 115) u117 117) u120 120)⟩,⟨Z3774,(R Z7577 u85 85),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7604 u85 85),(R u1 Z38 1)⟩,⟨Z1222,Z4932,Z1222,Z1222⟩,⟨Z1886,Z5481,Z1886,Z1886⟩,⟨(R u56 Z2858 56),Z6482,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z376 u6 6),(R u81 Z4294 81),(R Z7723 u89 89),(R Z376 u6 6)⟩,⟨(R (R Z1412 u83 83) u89 89),Z5012,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u56 Z2061 56),Z5585,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z3195 126),Z6870,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z750,(R u81 Z4654 81),Z750,Z750⟩,⟨(R u126 Z1554 126),(R Z5241 u90 90),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u43 Z2249 43),Z5682,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3418,Z7261,Z3418,Z3418⟩⟩,⟨⟨(R Z1064 u17 17),Z4821,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u16 Z1642 16),Z5357,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2529 49),Z5801,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R Z7480 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z162,(R u81 Z3986 81),(R Z7639 u89 89),Z162⟩,⟨(R Z1253 u120 120),(R Z4953 u90 90),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z1965 u6 6),(R Z5510 u90 90),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2968 u62 62),Z6758,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z463,(R (R u81 Z4370 81) u90 90),Z7753,Z463⟩,⟨Z1428,Z5033,Z1428,Z1428⟩,⟨Z2093,(R Z5605 u90 90),Z2093,Z2093⟩,⟨Z3238,Z7117,Z3238,Z3238⟩⟩,⟨⟨(R u16 Z796 16),Z4743,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1583,Z5263,Z1583,Z1583⟩,⟨(R u45 Z2300 45),Z5716,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3493,(R (R (R Z7412 u82 82) u85 85) u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u70 Z1137 70),Z4843,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1675 u80 80),Z5383,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2652,Z5844,Z2652,Z2652⟩,⟨Z3682,(R Z7511 u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),(R u81 Z4062 81),Z7657,(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨Z1316,Z4972,Z1316,Z1316⟩,⟨Z2002,Z5531,Z2002,Z2002⟩,⟨Z3073,(R Z6806 u85 85),Z3073,Z3073⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z4435 u90 90),Z7777,(R (R Z559 u67 67) u73 73)⟩,⟨Z1459,Z5199,Z1459,Z1459⟩,⟨Z2201,(R Z5626 u90 90),Z2201,Z2201⟩,⟨Z3274,(R (R Z7189 u82 82) u85 85),Z3274,Z3274⟩⟩,⟨⟨(R Z960 u17 17),Z4779,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1605,Z5289,Z1605,Z1605⟩,⟨(R u45 Z2330 45),Z5740,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3540,(R Z7430 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z1166,Z4863,Z1166,Z1166⟩,⟨Z1784,Z5422,Z1784,Z1784⟩,⟨(R (R (R Z2783 u114 114) u117 117) u120 120),(R Z6190 u89 89),(R (R (R Z2783 u114 114) u117 117) u120 120),(R (R (R Z2783 u114 114) u117 117) u120 120)⟩,⟨Z3739,(R Z7558 u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z346,(R u81 Z4206 81),(R Z7694 u89 89),Z346⟩,⟨Z1362,Z4992,Z1362,Z1362⟩,⟨Z2043,Z5553,Z2043,Z2043⟩,⟨Z3100,Z6840,Z3100,Z3100⟩⟩,⟨⟨(R Z614 u80 80),(R u81 Z4522 81),Z7798,(R Z614 u80 80)⟩,⟨Z1490,Z5221,Z1490,Z1490⟩,⟨(R u107 Z2230 107),Z5657,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,Z7228,Z3322,Z3322⟩⟩,⟨⟨Z1004,(R Z4800 u90 90),Z1004,Z1004⟩,⟨Z1621,Z5331,Z1621,Z1621⟩,⟨(R Z2482 u110 110),Z5768,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3585,(R Z7450 u82 82),Z3585,Z3585⟩⟩,⟨⟨Z1203,Z4889,Z1203,Z1203⟩,⟨Z1856,Z5447,Z1856,Z1856⟩,⟨(R u56 Z2841 56),(R Z6414 u85 85),(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3806,(R (R Z7583 u85 85) u89 89),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7611 u85 85),(R u1 Z45 1)⟩,⟨Z1232,(R Z4939 u90 90),Z1232,Z1232⟩,⟨Z1890,Z5487,Z1890,Z1890⟩,⟨(R u56 Z2862 56),Z6578,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z385,(R (R u81 Z4318 81) u90 90),(R Z7732 u89 89),Z385⟩,⟨Z1416,Z5016,Z1416,Z1416⟩,⟨(R u56 Z2066 56),(R Z5590 u90 90),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z6875,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R Z773 u80 80),(R u81 Z4698 81),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5247,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2269 107),Z5690,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3436,Z7268,Z3436,Z3436⟩⟩,⟨⟨Z1096,(R Z4827 u90 90),Z1096,Z1096⟩,⟨Z1652,Z5364,Z1652,Z1652⟩,⟨(R u49 Z2578 49),Z5810,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3651,(R Z7485 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z184,(R (R u81 Z3998 81) u90 90),Z7643,Z184⟩,⟨(R Z1275 u17 17),Z4958,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z1970,(R Z5514 u90 90),Z1970,Z1970⟩,⟨Z2999,(R Z6784 u82 82),Z2999,Z2999⟩⟩,⟨⟨(R Z480 u14 14),(R u81 Z4386 81),Z7759,(R Z480 u14 14)⟩,⟨Z1432,Z5039,Z1432,Z1432⟩,⟨(R Z2100 u120 120),(R Z5610 u90 90),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3255,Z7131,Z3255,Z3255⟩⟩,⟨⟨Z895,Z4748,Z895,Z895⟩,⟨Z1587,Z5269,Z1587,Z1587⟩,⟨(R u45 Z2310 45),Z5720,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3500,(R (R Z7417 u82 82) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z1151,Z4849,Z1151,Z1151⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5390,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R (R Z2677 u114 114) u115 115) u120 120),Z5856,(R (R (R Z2677 u114 114) u115 115) u120 120),(R (R (R Z2677 u114 114) u115 115) u120 120)⟩,⟨Z3688,(R (R Z7517 u83 83) u89 89),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z309,(R u81 Z4074 81),Z7661,Z309⟩,⟨Z1320,Z4978,Z1320,Z1320⟩,⟨Z2018,Z5536,Z2018,Z2018⟩,⟨Z3077,(R Z6817 u85 85),Z3077,Z3077⟩⟩,⟨⟨(R u16 Z577 16),(R (R u81 Z4450 81) u90 90),Z7783,(R u16 Z577 16)⟩,⟨(R Z1463 u90 90),Z5205,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2211 43),(R Z5632 u90 90),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u56 Z3284 56),(R Z7193 u82 82),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z991,(R Z4786 u90 90),Z991,Z991⟩,⟨Z1609,Z5297,Z1609,Z1609⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5751,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3557,(R (R Z7435 u82 82) u89 89),Z3557,Z3557⟩⟩,⟨⟨Z1173,Z4869,Z1173,Z1173⟩,⟨(R u43 Z1801 43),Z5426,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u56 Z2792 56),(R Z6302 u82 82),(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3760,(R Z7568 u85 85),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R u81 Z4222 81),(R Z7699 u89 89),(R Z350 u69 69)⟩,⟨Z1375,Z4996,Z1375,Z1375⟩,⟨Z2048,Z5561,Z2048,Z2048⟩,⟨Z3105,Z6845,Z3105,Z3105⟩⟩,⟨⟨(R u45 Z634 45),(R u81 Z4542 81),Z7819,(R u45 Z634 45)⟩,⟨(R Z1515 u89 89),Z5225,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u107 Z2237 107),Z5663,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3328,Z7237,Z3328,Z3328⟩⟩,⟨⟨Z1032,Z4805,Z1032,Z1032⟩,⟨Z1625,Z5339,Z1625,Z1625⟩,⟨(R Z2486 u80 80),Z5776,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3594,(R Z7454 u82 82),Z3594,Z3594⟩⟩,⟨⟨(R u56 Z1208 56),Z4902,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1864,Z5455,Z1864,Z1864⟩,⟨(R u56 Z2845 56),(R Z6430 u85 85),(R u56 Z2845 56),(R u56 Z2845 56)⟩,⟨Z3823,(R (R Z7587 u85 85) u89 89),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3881,(R Z7628 u85 85),(R u1 Z101 1)⟩,⟨Z1239,Z4943,Z1239,Z1239⟩,⟨(R u45 Z1904 45),Z5493,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u56 Z2866 56),Z6600,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u70 Z392 70),(R u81 Z4330 81),Z7737,(R u70 Z392 70)⟩,⟨Z1420,Z5022,Z1420,Z1420⟩,⟨Z2076,(R Z5595 u90 90),Z2076,Z2076⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7074 u82 82),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u16 Z782 16),Z4735,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1574,Z5253,Z1574,Z1574⟩,⟨(R u107 Z2273 107),Z5701,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3463,(R (R Z7399 u82 82) u83 83),Z3463,Z3463⟩⟩,⟨⟨Z1102,(R Z4831 u90 90),Z1102,Z1102⟩,⟨Z1658,Z5372,Z1658,Z1658⟩,⟨(R u49 Z2591 49),Z5823,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3656,(R (R (R Z7490 u83 83) u85 85) u89 89),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u81 Z4018 81),Z7648,(R (R Z188 u66 66) u67 67)⟩,⟨Z1308,Z4963,Z1308,Z1308⟩,⟨(R u70 Z1976 70),(R Z5520 u90 90),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u107 Z3031 107),(R Z6792 u82 82),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R u81 Z4402 81),Z7767,(R (R (R Z509 u66 66) u73 73) u90 90)⟩,⟨Z1445,Z5046,Z1445,Z1445⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5616 u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3262,Z7140,Z3262,Z3262⟩⟩,⟨⟨(R Z905 u17 17),Z4770,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1591,Z5274,Z1591,Z1591⟩,⟨(R u109 Z2321 109),Z5726,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3506,(R (R Z7421 u82 82) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z1155,Z4853,Z1155,Z1155⟩,⟨Z1755,Z5403,Z1755,Z1755⟩,⟨(R u49 Z2700 49),(R Z5978 u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3713,(R Z7530 u83 83),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z320,(R u81 Z4102 81),Z7680,Z320⟩,⟨Z1324,(R Z4982 u90 90),Z1324,Z1324⟩,⟨Z2025,Z5542,Z2025,Z2025⟩,⟨Z3087,Z6823,Z3087,Z3087⟩⟩,⟨⟨Z589,(R u81 Z4474 81),Z7788,Z589⟩,⟨Z1468,Z5210,Z1468,Z1468⟩,⟨(R u43 Z2222 43),(R Z5638 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3297,(R Z7201 u82 82),Z3297,Z3297⟩⟩,⟨⟨Z996,Z4790,Z996,Z996⟩,⟨Z1613,Z5304,Z1613,Z1613⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5756,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3566,(R (R Z7440 u82 82) u89 89),Z3566,Z3566⟩⟩,⟨⟨Z1194,Z4875,Z1194,Z1194⟩,⟨(R (R (R Z1833 u67 67) u97 97) u115 115),(R Z5435 u90 90),(R (R (R Z1833 u67 67) u97 97) u115 115),(R (R (R Z1833 u67 67) u97 97) u115 115)⟩,⟨(R u56 Z2797 56),(R Z6342 u82 82),(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3764,(R Z7572 u85 85),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z360,(R u81 Z4242 81),(R Z7703 u89 89),Z360⟩,⟨Z1385,Z5002,Z1385,Z1385⟩,⟨(R u56 Z2052 56),Z5567,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6852,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R u81 Z4562 81),Z7836,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1520,Z5232,Z1520,Z1520⟩,⟨(R u107 Z2241 107),Z5667,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3357,(R Z7246 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4812,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1629,(R Z5343 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2495 49),Z5787,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3614,(R Z7458 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z1212,(R Z4924 u90 90),Z1212,Z1212⟩,⟨Z1876,Z5461,Z1876,Z1876⟩,⟨(R u56 Z2849 56),(R Z6446 u85 85),(R u56 Z2849 56),(R u56 Z2849 56)⟩,⟨Z3829,(R Z7596 u85 85),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R Z7601 u85 85),(R u1 Z8 1)⟩,⟨(R u56 Z1219 56),Z4929,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1883,Z5476,Z1883,Z1883⟩,⟨(R u56 Z2854 56),Z6460,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u16 Z371 16),(R u81 Z4266 81),(R Z7711 u89 89),(R u16 Z371 16)⟩,⟨(R Z1409 u89 89),Z5007,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2058,Z5576,Z2058,Z2058⟩,⟨(R u126 Z3189 126),Z6863,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z724,(R u81 Z4626 81),Z7852,Z724⟩,⟨Z1547,(R Z5238 u90 90),Z1547,Z1547⟩,⟨(R u43 Z2246 43),Z5675,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3399,Z7255,Z3399,Z3399⟩⟩,⟨⟨(R Z1041 u82 82),Z4817,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u16 Z1637 16),(R Z5349 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2525 49),Z5795,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3619,(R Z7475 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,Z3886,(R Z7635 u89 89),Z159⟩,⟨(R Z1250 u120 120),Z4949,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1949,Z5502,Z1949,Z1949⟩,⟨Z2960,Z6738,Z2960,Z2960⟩⟩,⟨⟨(R u1 Z420 1),(R u81 Z4350 81),Z7743,(R u1 Z420 1)⟩,⟨Z1425,Z5029,Z1425,Z1425⟩,⟨Z2084,(R Z5601 u90 90),Z2084,Z2084⟩,⟨Z3235,Z7108,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z787 16),Z4740,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1579,Z5260,Z1579,Z1579⟩,⟨(R u107 Z2278 107),Z5711,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3488,(R (R Z7408 u82 82) u83 83),Z3488,Z3488⟩⟩,⟨⟨Z1113,Z4838,Z1113,Z1113⟩,⟨(R Z1672 u80 80),Z5379,(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u56 Z2646 56),Z5838,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3677,(R Z7503 u83 83),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(R u81 Z4038 81),Z7654,(R u78 (R u70 Z287 70) 78)⟩,⟨Z1313,Z4969,Z1313,Z1313⟩,⟨(R u70 Z1988 70),Z5526,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z3063,(R Z6801 u83 83),Z3063,Z3063⟩⟩,⟨⟨(R u107 Z545 107),(R (R u81 Z4430 81) u90 90),Z7773,(R u107 Z545 107)⟩,⟨Z1456,(R Z5195 u90 90),Z1456,Z1456⟩,⟨Z2177,(R Z5622 u90 90),Z2177,Z2177⟩,⟨Z3271,Z7151,Z3271,Z3271⟩⟩,⟨⟨(R Z957 u17 17),Z4775,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1602,Z5282,Z1602,Z1602⟩,⟨(R u109 Z2326 109),Z5733,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3522,(R Z7426 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z1163,Z4860,Z1163,Z1163⟩,⟨(R (R (R Z1780 u66 66) u97 97) u114 114),(R Z5418 u90 90),(R (R (R Z1780 u66 66) u97 97) u114 114),(R (R (R Z1780 u66 66) u97 97) u114 114)⟩,⟨(R u56 Z2750 56),(R Z6174 u82 82),(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3721,(R Z7536 u83 83),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z334,(R u81 Z4194 81),(R Z7689 u89 89),Z334⟩,⟨Z1330,(R Z4988 u90 90),Z1330,Z1330⟩,⟨Z2035,Z5550,Z2035,Z2035⟩,⟨Z3096,(R Z6833 u89 89),Z3096,Z3096⟩⟩,⟨⟨Z611,(R u81 Z4510 81),Z7795,Z611⟩,⟨Z1487,Z5216,Z1487,Z1487⟩,⟨(R u107 Z2227 107),(R Z5651 u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3309,(R Z7218 u85 85),Z3309,Z3309⟩⟩,⟨⟨Z1001,Z4796,Z1001,Z1001⟩,⟨Z1618,Z5328,Z1618,Z1618⟩,⟨(R u16 Z2455 16),Z5763,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3577,(R Z7445 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4883,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z1849,Z5443,Z1849,Z1849⟩,⟨(R (R (R Z2836 u115 115) u117 117) u120 120),(R Z6402 u85 85),(R (R (R Z2836 u115 115) u117 117) u120 120),(R (R (R Z2836 u115 115) u117 117) u120 120)⟩,⟨Z3793,(R (R Z7578 u85 85) u89 89),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7607 u85 85),(R u1 Z39 1)⟩,⟨Z1228,Z4934,Z1228,Z1228⟩,⟨Z1887,Z5482,Z1887,Z1887⟩,⟨(R u56 Z2859 56),Z6486,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u70 Z380 70),(R u81 Z4302 81),(R Z7726 u89 89),(R u70 Z380 70)⟩,⟨Z1413,Z5013,Z1413,Z1413⟩,⟨(R u56 Z2063 56),(R Z5587 u90 90),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 Z3197 126),Z6871,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z764,(R u81 Z4674 81),Z764,Z764⟩,⟨(R u126 (R u78 Z1555 78) 126),(R Z5242 u90 90),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u43 Z2250 43),Z5684,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3432,Z7263,Z3432,Z3432⟩⟩,⟨⟨(R Z1065 u17 17),Z4823,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u16 Z1644 16),Z5358,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2530 49),Z5802,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3639,(R Z7482 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z163,(R u81 Z3990 81),(R Z7640 u89 89),Z163⟩,⟨Z1255,Z4954,Z1255,Z1255⟩,⟨(R Z1966 u6 6),(R Z5511 u90 90),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2971 u62 62),Z6760,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z469,(R u81 Z4374 81),Z7754,Z469⟩,⟨Z1429,Z5035,Z1429,Z1429⟩,⟨(R Z2096 u120 120),(R Z5607 u90 90),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3246,(R Z7118 u89 89),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z797 16),Z4744,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1584,Z5265,Z1584,Z1584⟩,⟨(R u45 Z2306 45),Z5717,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3495,(R (R Z7413 u82 82) u85 85),Z3495,Z3495⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4844,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z1676 u80 80),Z5384,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2674,Z5846,Z2674,Z2674⟩,⟨Z3683,(R (R Z7512 u83 83) u89 89),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z300,Z4063,Z7658,Z300⟩,⟨Z1317,Z4973,Z1317,Z1317⟩,⟨Z2006,Z5533,Z2006,Z2006⟩,⟨Z3074,(R (R Z6807 u85 85) u89 89),Z3074,Z3074⟩⟩,⟨⟨Z565,(R (R u81 Z4438 81) u90 90),Z7778,Z565⟩,⟨(R Z1460 u90 90),Z5200,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R Z2202 u110 110),(R Z5627 u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u56 Z3281 56),(R Z7190 u82 82),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R Z962 u17 17),Z4781,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1606,Z5291,Z1606,Z1606⟩,⟨(R u45 Z2331 45),Z5742,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3546,(R Z7432 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z1167,Z4865,Z1167,Z1167⟩,⟨(R u43 Z1789 43),Z5423,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2787,(R Z6191 u89 89),Z2787,Z2787⟩,⟨Z3756,(R Z7560 u83 83),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u81 Z4210 81),(R Z7695 u89 89),(R (R Z347 u67 67) u69 69)⟩,⟨Z1365,Z4993,Z1365,Z1365⟩,⟨Z2044,Z5554,Z2044,Z2044⟩,⟨Z3101,Z6842,Z3101,Z3101⟩⟩,⟨⟨(R Z616 u80 80),(R u81 Z4526 81),Z7807,(R Z616 u80 80)⟩,⟨Z1492,(R Z5222 u90 90),Z1492,Z1492⟩,⟨(R u107 Z2232 107),Z5658,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3325,Z7229,Z3325,Z3325⟩⟩,⟨⟨Z1005,Z4801,Z1005,Z1005⟩,⟨Z1622,Z5334,Z1622,Z1622⟩,⟨(R (R Z2483 u80 80) u110 110),Z5771,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3589,(R Z7451 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z1204,Z4893,Z1204,Z1204⟩,⟨Z1858,Z5449,Z1858,Z1858⟩,⟨(R u56 Z2842 56),(R Z6418 u85 85),(R u56 Z2842 56),(R u56 Z2842 56)⟩,⟨Z3811,(R (R Z7584 u85 85) u89 89),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3868,(R Z7617 u85 85),(R u1 Z89 1)⟩,⟨Z1233,Z4940,Z1233,Z1233⟩,⟨(R u45 Z1892 45),Z5488,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2863 56),Z6597,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z386,(R u81 Z4322 81),Z7733,Z386⟩,⟨Z1417,Z5018,Z1417,Z1417⟩,⟨Z2067,(R Z5591 u90 90),Z2067,Z2067⟩,⟨(R u126 (R Z3207 u110 110) 126),Z6877,(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩,⟨⟨(R Z774 u80 80),(R u81 Z4706 81),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5248,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u107 Z2270 107),Z5693,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3437,Z7286,Z3437,Z3437⟩⟩,⟨⟨Z1097,(R Z4828 u90 90),Z1097,Z1097⟩,⟨Z1653,Z5365,Z1653,Z1653⟩,⟨(R u49 Z2579 49),Z5815,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3652,(R Z7487 u82 82),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z185,(R u81 Z4002 81),Z7644,Z185⟩,⟨(R Z1276 u17 17),Z4959,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z1972,(R Z5515 u90 90),Z1972,Z1972⟩,⟨(R u43 Z3005 43),(R Z6787 u82 82),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z484 u14 14),(R u81 Z4390 81),Z7762,(R Z484 u14 14)⟩,⟨Z1433,Z5041,Z1433,Z1433⟩,⟨(R Z2101 u120 120),(R Z5611 u90 90),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3258,Z7133,Z3258,Z3258⟩⟩,⟨⟨Z896,Z4750,Z896,Z896⟩,⟨Z1588,Z5270,Z1588,Z1588⟩,⟨(R u45 Z2311 45),Z5722,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3501,(R (R Z7418 u82 82) u85 85),Z3501,Z3501⟩⟩,⟨⟨Z1152,Z4850,Z1152,Z1152⟩,⟨Z1731,Z5392,Z1731,Z1731⟩,⟨(R (R Z2680 u114 114) u120 120),Z5861,(R (R Z2680 u114 114) u120 120),(R (R Z2680 u114 114) u120 120)⟩,⟨Z3707,(R (R Z7521 u83 83) u89 89),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z310,(R u81 Z4078 81),Z7662,Z310⟩,⟨Z1321,(R Z4979 u90 90),Z1321,Z1321⟩,⟨Z2020,Z5537,Z2020,Z2020⟩,⟨Z3078,(R Z6818 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z579,(R (R u81 Z4458 81) u90 90),Z7784,Z579⟩,⟨(R Z1465 u90 90),Z5207,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2212 43),(R Z5633 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3291 126),(R Z7194 u82 82),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z992,Z4787,Z992,Z992⟩,⟨Z1610,Z5298,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5753,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3559,(R (R Z7436 u82 82) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z1182,Z4870,Z1182,Z1182⟩,⟨(R u43 Z1802 43),Z5428,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u56 Z2793 56),(R (R Z6306 u82 82) u89 89),(R u56 Z2793 56),(R u56 Z2793 56)⟩,⟨Z3761,(R Z7569 u85 85),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z353,(R u81 Z4226 81),(R Z7700 u89 89),Z353⟩,⟨Z1381,Z4997,Z1381,Z1381⟩,⟨Z2049,Z5563,Z2049,Z2049⟩,⟨(R u45 Z3119 45),Z6847,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R u81 Z4550 81),Z7822,(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u85 85),Z5226,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u107 Z2238 107),Z5664,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3335,(R Z7238 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1033,Z4806,Z1033,Z1033⟩,⟨Z1626,(R Z5340 u90 90),Z1626,Z1626⟩,⟨(R u49 Z2490 49),Z5778,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3596,(R Z7455 u82 82),Z3596,Z3596⟩⟩,⟨⟨Z1209,Z4921,Z1209,Z1209⟩,⟨Z1869,Z5456,Z1869,Z1869⟩,⟨(R u56 Z2846 56),(R Z6434 u85 85),(R u56 Z2846 56),(R u56 Z2846 56)⟩,⟨Z3826,(R Z7588 u85 85),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3882,(R Z7629 u85 85),(R u1 Z104 1)⟩,⟨Z1241,Z4944,Z1241,Z1241⟩,⟨(R u109 Z1918 109),Z5494,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2902 49),Z6634,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u70 Z395 70),(R u81 Z4334 81),Z7738,(R u70 Z395 70)⟩,⟨Z1421,Z5023,Z1421,Z1421⟩,⟨Z2077,(R Z5597 u90 90),Z2077,Z2077⟩,⟨Z3211,(R Z7086 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z783 16),Z4736,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1575,Z5255,Z1575,Z1575⟩,⟨(R u107 Z2274 107),Z5706,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3464,(R (R (R Z7400 u82 82) u83 83) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z1104,(R Z4832 u90 90),Z1104,Z1104⟩,⟨Z1660,Z5373,Z1660,Z1660⟩,⟨Z2628,Z5827,Z2628,Z2628⟩,⟨Z3671,(R (R Z7491 u83 83) u85 85),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u81 Z4022 81),Z7649,(R (R Z189 u66 66) u67 67)⟩,⟨Z1309,Z4965,Z1309,Z1309⟩,⟨(R u70 Z1979 70),Z5521,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u107 Z3035 107),(R Z6794 u83 83),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z512,(R u81 Z4410 81),Z7768,Z512⟩,⟨Z1446,Z5048,Z1446,Z1446⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5617 u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3263,Z7141,Z3263,Z3263⟩⟩,⟨⟨(R Z906 u17 17),(R Z4771 u90 90),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1592,Z5276,Z1592,Z1592⟩,⟨(R u109 Z2322 109),Z5727,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3515,(R (R Z7422 u82 82) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z1159,Z4854,Z1159,Z1159⟩,⟨Z1756,Z5407,Z1756,Z1756⟩,⟨Z2705,Z6006,Z2705,Z2705⟩,⟨Z3715,(R Z7531 u83 83),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z321,Z4103,Z7681,Z321⟩,⟨Z1325,(R Z4983 u90 90),Z1325,Z1325⟩,⟨Z2026,Z5543,Z2026,Z2026⟩,⟨Z3089,Z6824,Z3089,Z3089⟩⟩,⟨⟨Z593,(R u81 Z4478 81),Z7790,Z593⟩,⟨Z1471,Z5211,Z1471,Z1471⟩,⟨(R u43 Z2223 43),(R Z5640 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3300,(R (R Z7204 u83 83) u89 89),Z3300,Z3300⟩⟩,⟨⟨Z997,Z4791,Z997,Z997⟩,⟨Z1614,Z5306,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5758,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3569,(R (R Z7441 u82 82) u89 89),Z3569,Z3569⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4876,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1837,(R Z5437 u90 90),Z1837,Z1837⟩,⟨Z2807,(R (R Z6350 u83 83) u85 85),Z2807,Z2807⟩,⟨Z3767,(R Z7574 u85 85),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u16 Z361 16),(R u81 Z4250 81),(R Z7704 u89 89),(R u16 Z361 16)⟩,⟨Z1392,Z5003,Z1392,Z1392⟩,⟨Z2054,Z5569,Z2054,Z2054⟩,⟨(R u109 Z3147 109),Z6853,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u78 Z703 78),(R u81 Z4566 81),Z7845,(R u78 Z703 78)⟩,⟨Z1521,Z5234,Z1521,Z1521⟩,⟨Z2242,Z5669,Z2242,Z2242⟩,⟨Z3359,(R Z7247 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z4813 u90 90),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1630,(R Z5344 u90 90),Z1630,Z1630⟩,⟨(R u49 Z2496 49),Z5789,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3615,(R Z7459 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u56 Z1214 56),Z4925,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1877,Z5463,Z1877,Z1877⟩,⟨(R u56 Z2850 56),(R Z6450 u89 89),(R u56 Z2850 56),(R u56 Z2850 56)⟩,⟨Z3830,(R Z7597 u85 85),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R Z7602 u85 85),(R u1 Z9 1)⟩,⟨(R u56 Z1220 56),Z4930,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1884,Z5478,Z1884,Z1884⟩,⟨(R u56 Z2856 56),Z6462,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z372,(R u81 Z4270 81),(R Z7721 u89 89),Z372⟩,⟨(R (R Z1410 u83 83) u89 89),Z5009,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u56 Z2059 56),Z5578,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u126 Z3191 126),Z6864,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u16 Z729 16),(R u81 Z4630 81),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u78 Z1548 78),(R Z5239 u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2247 43),Z5677,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3401,Z7256,Z3401,Z3401⟩⟩,⟨⟨Z1044,Z4818,Z1044,Z1044⟩,⟨Z1638,(R Z5351 u90 90),Z1638,Z1638⟩,⟨(R u49 Z2526 49),Z5796,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,(R Z7477 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,(R u81 Z3974 81),(R Z7637 u89 89),Z160⟩,⟨(R Z1251 u120 120),Z4951,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1955,Z5507,Z1955,Z1955⟩,⟨Z2961,Z6739,Z2961,Z2961⟩⟩,⟨⟨Z429,(R u81 Z4358 81),Z7744,Z429⟩,⟨Z1426,Z5030,Z1426,Z1426⟩,⟨Z2086,(R Z5602 u90 90),Z2086,Z2086⟩,⟨Z3236,Z7109,Z3236,Z3236⟩⟩,⟨⟨(R u16 Z794 16),Z4741,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1581,Z5261,Z1581,Z1581⟩,⟨(R u45 Z2297 45),Z5712,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3489,(R (R Z7410 u82 82) u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u70 Z1135 70),Z4839,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1673,Z5381,Z1673,Z1673⟩,⟨(R u56 Z2647 56),Z5840,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3679,(R Z7504 u83 83),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u78 (R u70 Z288 70) 78),(R u81 Z4046 81),Z7655,(R u78 (R u70 Z288 70) 78)⟩,⟨Z1314,Z4970,Z1314,Z1314⟩,⟨(R Z1990 u110 110),Z5527,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z3067,(R Z6803 u83 83),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z548 107),(R Z4431 u90 90),Z7775,(R u107 Z548 107)⟩,⟨Z1457,Z5196,Z1457,Z1457⟩,⟨Z2178,(R Z5624 u90 90),Z2178,Z2178⟩,⟨(R u56 Z3272 56),Z7164,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R Z958 u17 17),Z4776,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1603,Z5284,Z1603,Z1603⟩,⟨(R u109 Z2327 109),Z5735,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3524,(R Z7428 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z1164,Z4861,Z1164,Z1164⟩,⟨(R (R (R Z1781 u66 66) u97 97) u114 114),Z5419,(R (R (R Z1781 u66 66) u97 97) u114 114),(R (R (R Z1781 u66 66) u97 97) u114 114)⟩,⟨(R Z2759 u62 62),(R Z6182 u85 85),(R Z2759 u62 62),(R Z2759 u62 62)⟩,⟨Z3722,(R Z7538 u83 83),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z335,(R u81 Z4198 81),(R Z7691 u89 89),Z335⟩,⟨Z1331,(R Z4990 u90 90),Z1331,Z1331⟩,⟨Z2038,Z5551,Z2038,Z2038⟩,⟨Z3098,(R Z6834 u89 89),Z3098,Z3098⟩⟩,⟨⟨(R Z612 u80 80),(R u81 Z4514 81),Z7796,(R Z612 u80 80)⟩,⟨Z1488,Z5217,Z1488,Z1488⟩,⟨(R u107 Z2228 107),Z5653,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3315 u120 120),(R Z7223 u85 85),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1002,Z4798,Z1002,Z1002⟩,⟨Z1619,Z5329,Z1619,Z1619⟩,⟨Z2456,Z5765,Z2456,Z2456⟩,⟨Z3578,(R Z7448 u82 82),Z3578,Z3578⟩⟩,⟨⟨Z1201,Z4884,Z1201,Z1201⟩,⟨Z1850,Z5445,Z1850,Z1850⟩,⟨(R (R Z2838 u115 115) u120 120),(R (R Z6406 u85 85) u89 89),(R (R Z2838 u115 115) u120 120),(R (R Z2838 u115 115) u120 120)⟩,⟨Z3800,(R (R Z7579 u85 85) u89 89),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3863,(R Z7608 u85 85),(R u1 Z43 1)⟩,⟨Z1229,Z4936,Z1229,Z1229⟩,⟨Z1888,Z5483,Z1888,Z1888⟩,⟨(R u56 Z2860 56),(R Z6530 u89 89),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u70 Z382 70),(R u81 Z4310 81),(R Z7727 u89 89),(R u70 Z382 70)⟩,⟨Z1414,Z5014,Z1414,Z1414⟩,⟨Z2064,(R Z5588 u90 90),Z2064,Z2064⟩,⟨(R u126 Z3199 126),Z6872,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z767,(R u81 Z4690 81),Z767,Z767⟩,⟨(R u78 Z1559 78),(R Z5244 u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2251 43),Z5686,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3433,Z7264,Z3433,Z3433⟩⟩,⟨⟨(R Z1068 u17 17),Z4825,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R u16 Z1645 16),Z5362,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2531 49),Z5804,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3641,(R Z7483 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z164,Z3991,(R Z7641 u89 89),Z164⟩,⟨Z1260,Z4955,Z1260,Z1260⟩,⟨(R Z1967 u6 6),(R Z5512 u90 90),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u126 Z2984 126),(R (R Z6779 u82 82) u83 83),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z474,(R u81 Z4378 81),Z7755,Z474⟩,⟨Z1430,Z5036,Z1430,Z1430⟩,⟨(R Z2098 u120 120),(R Z5608 u90 90),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3250,(R Z7120 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R u16 (R Z803 u14 14) 16),Z4745,(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨Z1585,Z5267,Z1585,Z1585⟩,⟨(R u45 Z2307 45),Z5718,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3496,(R (R Z7414 u82 82) u85 85),Z3496,Z3496⟩⟩,⟨⟨Z1148,Z4846,Z1148,Z1148⟩,⟨(R Z1677 u80 80),Z5385,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R (R (R Z2675 u114 114) u115 115) u120 120),Z5851,(R (R (R Z2675 u114 114) u115 115) u120 120),(R (R (R Z2675 u114 114) u115 115) u120 120)⟩,⟨Z3684,(R (R Z7513 u83 83) u89 89),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z307,(R u81 Z4066 81),Z7659,Z307⟩,⟨Z1318,Z4974,Z1318,Z1318⟩,⟨Z2015,Z5534,Z2015,Z2015⟩,⟨Z3075,(R Z6809 u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z570 16),(R (R u81 Z4442 81) u90 90),Z7781,(R u16 Z570 16)⟩,⟨(R Z1461 u90 90),Z5202,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R Z2203 u110 110),(R Z5629 u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u56 Z3282 56),(R (R Z7191 u82 82) u89 89),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z989,Z4783,Z989,Z989⟩,⟨Z1607,Z5292,Z1607,Z1607⟩,⟨(R u45 Z2334 45),Z5744,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3547,(R Z7433 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z1169,Z4867,Z1169,Z1169⟩,⟨(R u43 Z1792 43),Z5424,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2789 56),Z6230,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3758,(R Z7565 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R u81 Z4214 81),(R Z7696 u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨Z1371,Z4994,Z1371,Z1371⟩,⟨Z2046,Z5556,Z2046,Z2046⟩,⟨Z3103,Z6843,Z3103,Z3103⟩⟩,⟨⟨(R Z617 u80 80),(R u81 Z4530 81),Z7811,(R Z617 u80 80)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5223,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u107 Z2233 107),Z5660,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3326,Z7233,Z3326,Z3326⟩⟩,⟨⟨Z1008,Z4802,Z1008,Z1008⟩,⟨Z1623,Z5335,Z1623,Z1623⟩,⟨(R (R Z2484 u80 80) u110 110),Z5773,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3591,(R Z7452 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u56 Z1205 56),Z4895,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1862,Z5451,Z1862,Z1862⟩,⟨(R u56 Z2843 56),(R Z6422 u85 85),(R u56 Z2843 56),(R u56 Z2843 56)⟩,⟨Z3813,(R (R Z7585 u85 85) u89 89),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7622 u85 85),(R u1 Z91 1)⟩,⟨Z1235,Z4941,Z1235,Z1235⟩,⟨(R u45 Z1898 45),Z5489,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u56 Z2864 56),Z6598,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z389,(R u81 Z4326 81),Z7735,Z389⟩,⟨Z1418,Z5020,Z1418,Z1418⟩,⟨(R u56 Z2068 56),(R Z5592 u90 90),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 (R Z3208 u110 110) 126),(R Z7042 u89 89),(R u126 (R Z3208 u110 110) 126),(R u126 (R Z3208 u110 110) 126)⟩⟩,⟨⟨(R Z775 u80 80),(R u81 Z4726 81),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1572,Z5250,Z1572,Z1572⟩,⟨(R u107 Z2271 107),Z5697,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3439,Z7292,Z3439,Z3439⟩⟩,⟨⟨Z1099,(R Z4829 u90 90),Z1099,Z1099⟩,⟨Z1655,Z5367,Z1655,Z1655⟩,⟨(R u49 Z2588 49),Z5818,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3653,(R Z7488 u82 82),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z186,(R u81 Z4006 81),Z7646,Z186⟩,⟨(R Z1278 u17 17),Z4960,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u70 Z1973 70),(R Z5516 u90 90),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u43 Z3009 43),(R Z6788 u82 82),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z485 u14 14),(R u81 Z4394 81),Z7764,(R Z485 u14 14)⟩,⟨Z1434,Z5042,Z1434,Z1434⟩,⟨Z2102,(R Z5612 u90 90),Z2102,Z2102⟩,⟨Z3260,Z7137,Z3260,Z3260⟩⟩,⟨⟨Z898,Z4768,Z898,Z898⟩,⟨Z1589,Z5271,Z1589,Z1589⟩,⟨(R u45 Z2312 45),Z5724,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3503,(R (R Z7419 u82 82) u85 85),Z3503,Z3503⟩⟩,⟨⟨Z1153,Z4851,Z1153,Z1153⟩,⟨Z1742,Z5396,Z1742,Z1742⟩,⟨(R u49 Z2688 49),Z5867,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,(R Z7522 u83 83),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z315,(R u81 Z4082 81),Z7663,Z315⟩,⟨Z1322,(R Z4980 u90 90),Z1322,Z1322⟩,⟨Z2021,Z5539,Z2021,Z2021⟩,⟨Z3080,Z6819,Z3080,Z3080⟩⟩,⟨⟨(R u16 Z582 16),(R (R u81 Z4466 81) u90 90),Z7786,(R u16 Z582 16)⟩,⟨Z1466,Z5208,Z1466,Z1466⟩,⟨(R u43 Z2213 43),(R Z5635 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3293 126),(R Z7198 u82 82),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z993,Z4788,Z993,Z993⟩,⟨Z1611,Z5300,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5754,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3563,(R (R Z7438 u82 82) u89 89),Z3563,Z3563⟩⟩,⟨⟨Z1183,Z4871,Z1183,Z1183⟩,⟨Z1807,Z5430,Z1807,Z1807⟩,⟨(R u56 Z2795 56),(R Z6314 u82 82),(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3762,(R Z7570 u85 85),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u16 Z358 16),(R u81 Z4230 81),(R Z7701 u89 89),(R u16 Z358 16)⟩,⟨Z1382,Z4999,Z1382,Z1382⟩,⟨Z2050,Z5565,Z2050,Z2050⟩,⟨(R u45 Z3121 45),Z6850,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R u81 Z4554 81),Z7826,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5229,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u107 Z2239 107),Z5665,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3337,(R Z7239 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z1034,Z4808,Z1034,Z1034⟩,⟨Z1627,(R Z5341 u90 90),Z1627,Z1627⟩,⟨(R u49 Z2491 49),Z5780,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3603,(R Z7456 u82 82),Z3603,Z3603⟩⟩,⟨⟨(R u56 Z1210 56),Z4922,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1873,Z5457,Z1873,Z1873⟩,⟨(R u56 Z2847 56),(R Z6438 u85 85),(R u56 Z2847 56),(R u56 Z2847 56)⟩,⟨Z3827,(R Z7589 u85 85),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3883,(R Z7631 u85 85),Z141⟩,⟨Z1244,Z4945,Z1244,Z1244⟩,⟨(R (R (R Z1939 u69 69) u97 97) u117 117),Z5496,(R (R (R Z1939 u69 69) u97 97) u117 117),(R (R (R Z1939 u69 69) u97 97) u117 117)⟩,⟨Z2946,Z6649,Z2946,Z2946⟩⟩,⟨⟨Z398,(R u81 Z4338 81),Z7739,Z398⟩,⟨Z1422,Z5024,Z1422,Z1422⟩,⟨Z2079,(R Z5598 u90 90),Z2079,Z2079⟩,⟨Z3220,(R Z7098 u85 85),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z784 16),Z4737,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1576,Z5257,Z1576,Z1576⟩,⟨(R u107 Z2275 107),Z5708,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3465,(R (R Z7401 u82 82) u83 83),Z3465,Z3465⟩⟩,⟨⟨Z1106,(R Z4833 u90 90),Z1106,Z1106⟩,⟨Z1662,Z5375,Z1662,Z1662⟩,⟨(R u56 Z2633 56),Z5829,(R u56 Z2633 56),(R u56 Z2633 56)⟩,⟨Z3672,(R (R Z7492 u83 83) u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u81 Z4026 81),Z7651,(R (R Z190 u66 66) u67 67)⟩,⟨Z1310,(R Z4966 u90 90),Z1310,Z1310⟩,⟨Z1981,Z5523,Z1981,Z1981⟩,⟨(R u107 Z3044 107),(R (R Z6795 u83 83) u89 89),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z519 43),(R u81 Z4418 81),Z7770,(R u43 Z519 43)⟩,⟨Z1447,Z5050,Z1447,Z1447⟩,⟨Z2155,(R Z5618 u90 90),Z2155,Z2155⟩,⟨Z3264,Z7142,Z3264,Z3264⟩⟩,⟨⟨(R Z907 u17 17),Z4772,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1599,Z5277,Z1599,Z1599⟩,⟨(R u109 Z2323 109),Z5729,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3517,(R (R Z7423 u82 82) u89 89),Z3517,Z3517⟩⟩,⟨⟨Z1160,Z4856,Z1160,Z1160⟩,⟨Z1768,Z5409,Z1768,Z1768⟩,⟨Z2734,Z6014,Z2734,Z2734⟩,⟨Z3716,(R Z7533 u83 83),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z323,(R u81 Z4110 81),Z7683,Z323⟩,⟨Z1326,(R Z4984 u90 90),Z1326,Z1326⟩,⟨Z2028,Z5545,Z2028,Z2028⟩,⟨Z3091,Z6825,Z3091,Z3091⟩⟩,⟨⟨Z599,(R u81 Z4490 81),Z7791,Z599⟩,⟨Z1473,Z5213,Z1473,Z1473⟩,⟨(R u43 Z2224 43),(R Z5642 u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 Z3302 126),(R Z7215 u85 85),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z998,Z4792,Z998,Z998⟩,⟨Z1615,Z5311,Z1615,Z1615⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5760,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3572,(R (R Z7442 u82 82) u89 89),Z3572,Z3572⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4878,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z1840,(R Z5438 u90 90),Z1840,Z1840⟩,⟨Z2833,(R Z6354 u83 83),Z2833,Z2833⟩,⟨Z3769,(R Z7575 u85 85),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u16 Z362 16),(R u81 Z4254 81),(R Z7706 u89 89),(R u16 Z362 16)⟩,⟨Z1393,Z5004,Z1393,Z1393⟩,⟨(R u56 Z2055 56),Z5571,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z3185 126),Z6855,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R u81 Z4570 81),Z7847,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1524,(R Z5235 u90 90),Z1524,Z1524⟩,⟨(R u43 Z2243 43),Z5671,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3388,Z7248,Z3388,Z3388⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4814,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u16 Z1631 16),(R Z5345 u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 (R Z2505 u17 17) 49),Z5790,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩,⟨Z3616,(R Z7460 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1215,Z4926,Z1215,Z1215⟩,⟨Z1879,Z5473,Z1879,Z1879⟩,⟨(R u56 Z2851 56),Z6454,(R u56 Z2851 56),(R u56 Z2851 56)⟩,⟨Z3831,(R Z7598 u85 85),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36721 ok36721)
