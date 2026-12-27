import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s28432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 95668720124038) (lf 8265096187314162008080) (lf 95668720124038) (lf 95668720124038)) (node (lf 8560262138234951729288) (lf 7822320302841473335342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 8707610881700160389140) (lf 15906726091) (lf 15906726091))) (node (node (lf 79791760605864921497911300) (lf 89619861667856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34637770743823) (lf 138546787041304) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510223377) (lf 7600977402648716738632) (lf 6510223377) (lf 6510223377)) (node (lf 64329148440629) (lf 8781713118765142343716) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 7600842271574581174410) (lf 95668450738216) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64325524299797) (lf 116553870114844) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777865) (lf 7674485120582419595272) (lf 1777865) (lf 1777865)) (node (lf 115457138711704186097745982) (lf 9002857881465015205936) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10671546503) (lf 1134986279256260624) (lf 10671546503) (lf 10671546503)) (node (lf 12819226783) (lf 7822320294045380313118) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 6494001588452941152268) (lf 1990885) (lf 1990885)) (lf 3359007))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 10994520702000933650442) (lf 123151744991256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344237589254090412032012) (lf 9371954891426951331886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927759) (lf 8707664924895688933396) (lf 7449927759) (lf 7449927759))) (node (node (lf 5033517067) (lf 13086670872) (lf 5033517067) (lf 5033517067)) (node (lf 131404458762415) (lf 954876376337989656) (lf 131404458762415) (lf 131404458762415)) (node (lf 942163) (lf 9298167932724164952142) (lf 942163) (lf 942163)) (node (lf 2023655) (lf 8707664934791293583398) (lf 2023655) (lf 2023655))) (node (node (lf 3288473613) (lf 123158389325876) (lf 3288473613) (lf 3288473613)) (node (lf 94902964506261946789871642) (lf 1008908577555300380) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056395) (lf 7674611221371986198536) (lf 2056395) (lf 2056395)) (node (lf 8658083937) (lf 9002857882564526833714) (lf 8658083937) (lf 8658083937))) (node (node (lf 1946329101) (lf 6420178585559972954128) (lf 1946329101) (lf 1946329101)) (node (lf 614467) (lf 95661135872040) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 8560136003903971360780) (lf 7852630117) (lf 7852630117)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 15906349227) (lf 102258474024984) (lf 15906349227) (lf 15906349227)) (node (lf 8707854109071898083468) (lf 1144027563506122804) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9372022478413690945710) (lf 9445777882225291624468) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9887797112474035109892) (lf 95668450738204) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8781505959783715618958) (lf 918821190502694940) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9003002017000365523092) (lf 1004406080929234964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153056760913527000) (lf 8781713119864653971494) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 792713258540826760) (lf 1144021520219095098) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9224227824150620029082) (lf 1135020364117164060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305037) (lf 8781505937789120135176) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 9445615774628938547260) (lf 3293443) (lf 3293443))) (node (node (lf 2080612369) (lf 1134986279256391696) (lf 2080612369) (lf 2080612369)) (node (lf 8412670172895966150788) (lf 1008908577555300392) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 6494001589552452780046) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877562298508) (lf 1135002771930857496) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8781650092016033906830) (lf 1135023662652096566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315529777) (lf 9445525689442251440164) (lf 7315529777) (lf 7315529777))) (node (node (lf 81605370651179753903570950) (lf 123156241842204) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 92487031301390908245950482) (lf 139646432772124) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827015) (lf 1004407183125233724) (lf 1827015) (lf 1827015)) (node (lf 70926889492541) (lf 9445579735936314867754) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 46731190542357) (lf 1135030262339436640) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 8264925058224903012382) (lf 1564735) (lf 1564735)) (node (lf 106390194929471084095537232) (lf 6124985642184786214924) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3244303) (lf 9445777905315035807806) (lf 3244303) (lf 3244303))) (node (node (lf 1400995) (lf 1143993478645448720) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877768) (lf 918829986595897390) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 9445579720543152078862) (lf 1908841) (lf 1908841)) (lf 3277119)))) (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 9371954874934276915216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7181279307) (lf 7822338317239982850094) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 6936741465019331723284) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174032212100) (lf 1135014318145765392) (lf 79174032212100) (lf 79174032212100)) (node (lf 61027123585063) (lf 927843783054671896) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085573321) (lf 9371900862525073948744) (lf 123709085573321) (lf 123709085573321)) (node (lf 13724904574675183108148) (lf 6936741474914936373286) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9346855575561) (lf 138551552344104) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638307680295) (lf 102258474139676) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007643) (lf 6125057697579801018376) (lf 1007643) (lf 1007643)) (node (lf 141304358985919) (lf 9445588746434104508464) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1269787) (lf 783705503086903312) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 9298077834343338311710) (lf 140200551866543) (lf 140200551866543)) (node (lf 1990887) (lf 9445480640251838119948) (lf 1990887) (lf 1990887)) (lf 3178789))) (node (node (node (lf 1597579) (lf 3539291) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 783713199668314136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 123151745204276) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291535) (lf 7231970434992514236436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11476787339) (lf 112163272884248) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 1008922871206674456) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990867) (lf 9371954912317672259668) (lf 1990867) (lf 1990867)) (node (lf 2023669) (lf 7231970444888118886438) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 113262784528438) (lf 5435957257) (lf 5435957257)) (node (lf 94905178115550791936065562) (lf 927851479636181020) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 9445525674049088651272) (lf 1810525) (lf 1810525)) (node (lf 17249067233) (lf 9445588747533616136242) (lf 17249067233) (lf 17249067233))) (node (node (lf 85837127663780156267462668) (lf 7526983229984559317008) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 1135002771930857512) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 8781505939988143390732) (lf 7852564517) (lf 7852564517)) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 15906250917) (lf 116553870016536) (lf 15906250917) (lf 15906250917)) (node (lf 100949364644900102929465358) (lf 1135030259721961524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976881) (lf 9445804903823055896596) (lf 7449976881) (lf 7449976881))) (node (node (lf 112709673787525) (lf 13086654492) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670225) (lf 1134993975837704220) (lf 3288670225) (lf 3288670225)) (node (lf 680007) (lf 1004406082002976804) (lf 680007) (lf 680007)) (node (lf 8523833403) (lf 7010555475006696325162) (lf 8523833403) (lf 8523833403))) (node (node (lf 936845489248256136) (lf 1144024269602144328) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 33539064504349) (lf 1144030862041055260) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353229) (lf 8707800026287440527368) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 9445669817824467091516) (lf 3178761) (lf 3178761))) (node (node (lf 6509813777) (lf 6862972500923845558288) (lf 6509813777) (lf 6509813777)) (node (lf 13893181639) (lf 1008918473160097832) (lf 13893181639) (lf 13893181639)) (node (lf 7986798631) (lf 6936741461720796839950) (lf 7986798631) (lf 7986798631)) (lf 3473719))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994347) (lf 109955995041816) (lf 34637904994347) (lf 34637904994347)) (node (lf 5436465229) (lf 7822320309438543102010) (lf 5436465229) (lf 5436465229)) (node (lf 8657707057) (lf 9445534696641506197540) (lf 8657707057) (lf 8657707057))) (node (node (lf 87420906365063) (lf 139648916504604) (lf 87420906365063) (lf 87420906365063)) (node (lf 133053390676130) (lf 900815587817930780) (lf 133053390676130) (lf 133053390676130)) (node (lf 9076798002143725928598) (lf 1098994320172548156) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 114852675792889672121417788) (lf 6936777509209513541680) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 83418980840616371454885892) (lf 1144052856904466556) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638576082975) (lf 918821190502875166) (lf 34638576082975) (lf 34638576082975)) (node (lf 1153045214564942032) (lf 7010429357724455305228) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227925) (lf 9445804936808404729936) (lf 3227925) (lf 3227925))) (node (node (lf 10773348927599102173218) (lf 1143993478645465104) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128106595147913) (lf 837765192095285294) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 6567779561946705330196) (lf 15638257865) (lf 15638257865)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 95660598853656) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893197963) (lf 7822347324439237607470) (lf 13893197963) (lf 13893197963)) (node (lf 8389501005) (lf 7010555462912068419604) (lf 8389501005) (lf 8389501005))) (node (node (lf 109960827576454) (lf 89620801110040) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318524510375) (lf 1144016568389681176) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085556881) (lf 9371873843126332932172) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576213) (lf 7010555472807673069606) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140973577) (lf 1008901984982138926) (lf 1140973577) (lf 1140973577)) (node (lf 11437512784544503578662) (lf 116553870131228) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810635) (lf 8560027915313891016712) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 8781713125362212110384) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671579283) (lf 900799095143366672) (lf 10671579283) (lf 10671579283)) (node (lf 1564849) (lf 9371873817837565493278) (lf 1564849) (lf 1564849)) (node (lf 1925315) (lf 8707655913298387664908) (lf 1925315) (lf 1925315)) (lf 3309861))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 11879669925) (lf 918821190502694936) (lf 11879669925) (lf 11879669925)) (node (lf 114912724033677) (lf 1008908577555300404) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452495) (lf 9002857866071852417044) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1155085) (lf 123156241842200) (lf 1155085) (lf 1155085)) (node (lf 105015105872015) (lf 1144037459110920216) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632900) (lf 1004399483054063624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105589) (lf 8781496947082539794470) (lf 2105589) (lf 2105589))) (node (node (lf 114908697059469) (lf 123158389325878) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399648923) (lf 1144024264971190300) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 7231970428395444469768) (lf 6510321693) (lf 6510321693)) (node (lf 2105597) (lf 9445831941913494585394) (lf 2105597) (lf 2105597))) (node (node (lf 105014032031887) (lf 9371657637358869921808) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115941660810297348) (lf 123151745187880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 9445804899425009385484) (lf 15638241477) (lf 15638241477)) (lf 3244337))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 12684927117) (lf 95661001654296) (lf 12684927117) (lf 12684927117)) (node (lf 114912858267791) (lf 1135017065582231606) (lf 114912858267791) (lf 114912858267791)) (node (lf 8657952849) (lf 8560036937906308562980) (lf 8657952849) (lf 8657952849))) (node (node (lf 1171471) (lf 107214866432028) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 3624206364) (lf 11879702673) (lf 11879702673)) (node (lf 974871) (lf 1004406082137194534) (lf 974871) (lf 974871)) (node (lf 16980598971) (lf 8707664936990316838954) (lf 16980598971) (lf 16980598971))) (node (node (lf 10134659219) (lf 1144026468625399884) (lf 10134659219) (lf 10134659219)) (node (lf 1423171021246464028) (lf 783713199668396062) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 1040479) (lf 8781695088973470040072) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 9445777904215524180028) (lf 3326217) (lf 3326217))) (node (node (lf 6509764625) (lf 9297942718657935556624) (lf 6509764625) (lf 6509764625)) (node (lf 8486430125394151096454) (lf 1008922871206674472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8707655914397899292686) (lf 15638257863) (lf 15638257863)) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 123151745187864) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465169) (lf 9298077849736501100602) (lf 5436465169) (lf 5436465169)) (node (lf 1990771) (lf 8560136017098110894116) (lf 1990771) (lf 1990771))) (node (node (lf 113811198713999) (lf 878304192522305566) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661834789) (lf 1008901980485435420) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288969) (lf 1153024867290570812) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513900345131196) (lf 8781451916583824146480) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 116558232961156) (lf 783705503086870544) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672815) (lf 1144001175226843166) (lf 69823216672815) (lf 69823216672815)) (node (lf 942181) (lf 6493992581253686394892) (lf 942181) (lf 942181)) (lf 3408153)) (node (node (lf 15369281669) (lf 9371783738148436525072) (lf 15369281669) (lf 15369281669)) (node (lf 128106595131529) (lf 954858784151748654) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8707601874500905631764) (lf 7449976939) (lf 7449976939)) (lf 3408201)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 109955994845208) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 8265096203806836424750) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 9002803822876323872788) (lf 16980484301) (lf 16980484301))) (node (node (lf 2885787659) (lf 107214061027352) (lf 2885787659) (lf 2885787659)) (node (lf 105015240155303) (lf 954875276826345496) (lf 105015240155303) (lf 105015240155303)) (node (lf 1008921229322190992) (lf 9298167931624653324364) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1135041812513980628) (lf 9002803832771928522790) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44533509398543) (lf 13086670900) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638710399027) (lf 900822184887795740) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826971) (lf 7674593206973476683784) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 7010609522600271380530) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12550627467) (lf 1008885487810871312) (lf 12550627467) (lf 12550627467)) (node (lf 2105521) (lf 9298167906335885885470) (lf 2105521) (lf 2105521)) (node (lf 8929278100447367282850) (lf 7010564465713276665868) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943))) (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 12684976293) (lf 1144001175226662936) (lf 12684976293) (lf 12684976293)) (node (lf 8117504253868195217548) (lf 1144024264971190324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144045712696983726) (lf 9002866873271107174420) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9887580933094851559428) (lf 89620801110044) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010555477762724118670) (lf 86864908501020) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9003002018649834406084) (lf 950362884863918092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248887001) (lf 8781505954281794551846) (lf 17248887001) (lf 17248887001))) (node (node (lf 97316510998665) (lf 954870335869190202) (lf 97316510998665) (lf 97316510998665)) (node (lf 138001528610987) (lf 1135019264605519900) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369933) (lf 8781496930589865377800) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 9445588753031174275132) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459918) (lf 837748699420753936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172896167502018) (lf 139646432886824) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 6936714440123032567822) (lf 15906676901) (lf 15906676901)) (lf 3227955))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 846773498378748044) (lf 918829986595848216) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8781650092566125297862) (lf 1135019264605519926) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315726417) (lf 6936768495413189017636) (lf 7315726417) (lf 7315726417))) (node (node (lf 43432789794827) (lf 116559171977244) (lf 43432789794827) (lf 43432789794827)) (node (lf 32439150206995) (lf 113254932480028) (lf 32439150206995) (lf 32439150206995)) (node (lf 1777815) (lf 1044957720908464176) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 8560136020396645777450) (lf 16846315707) (lf 16846315707))) (node (node (lf 1220629) (lf 1008922875703066708) (lf 1220629) (lf 1220629)) (node (lf 1548475) (lf 1008893184392364062) (lf 1548475) (lf 1548475)) (node (lf 2089183) (lf 6567680478356856487948) (lf 2089183) (lf 2089183)) (node (lf 3260685) (lf 9445804925813288452156) (lf 3260685) (lf 3260685))) (node (node (lf 352291) (lf 918813493921480720) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 1144052852273938472) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7010609502809062080526) (lf 16040911015) (lf 16040911015)) (lf 3178813))) (node (node (node (lf 40134926016521) (lf 107212047581200) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026184060943) (lf 109955995058200) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 9298113878533520130106) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846315699) (lf 9445579732637779984420) (lf 16846315699) (lf 16846315699))) (node (node (lf 113810124955783) (lf 1008913529518686238) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 102258474123292) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 6493884492663606050824) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 7674692308155511570480) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 900799095143333904) (lf 2080579607) (lf 2080579607)) (node (lf 11732696719070832476190) (lf 7822257243650597011486) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 942187) (lf 8560027917512914272268) (lf 942187) (lf 942187)) (lf 3391773)) (node (node (lf 88858040197222780681601030) (lf 7600977371862391160848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906121) (lf 7822257252446690033710) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 6567788569145960087572) (lf 7449960491) (lf 7449960491)) (lf 3375437))))) (node (node (node (node (node (lf 90117) (lf 3539277) (lf 90117) (lf 90117)) (node (lf 126455515504802) (lf 9298113855443775946768) (lf 126455515504802) (lf 126455515504802)) (node (lf 8560262142083443769480) (lf 9298059828740921819182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 8781397857995132813332) (lf 15906726059) (lf 15906726059))) (node (node (lf 79791760605869319544422404) (lf 107212047712272) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61027123585067) (lf 139646432886808) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858317001) (lf 9371864833728054919240) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727329300565) (lf 9445795905419894161444) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7600842271574581174406) (lf 13086654504) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 64324987297813) (lf 123151745187868) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 6936642379230459625480) (lf 761931) (lf 761931)) (node (lf 115457138711701987074490430) (lf 9445579739234849751088) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 86871553228934) (lf 1143993478645219344) (lf 86871553228934) (lf 86871553228934)) (node (lf 17114325167) (lf 9298059819944828796958) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 6936723446222775697420) (lf 1876163) (lf 1876163)) (lf 3473695))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 10994736881380318601250) (lf 138546786828312) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 100344827885064449117683724) (lf 9372080992216517935150) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735119) (lf 9002812830075578630164) (lf 8523735119) (lf 8523735119))) (node (node (lf 9597722763) (lf 102265520603160) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 1008919572671741976) (lf 131403519221903) (lf 131403519221903)) (node (lf 679955) (lf 9371954909019137376334) (lf 679955) (lf 679955)) (node (lf 17114783987) (lf 8781451911086266007590) (lf 17114783987) (lf 17114783987))) (node (node (lf 5435957261) (lf 139651063988276) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 1135009369000722460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1663131) (lf 6936768480020026228744) (lf 1663131) (lf 1663131)) (node (lf 8658067553) (lf 9445579740334361378866) (lf 8658067553) (lf 8658067553))) (node (node (lf 4093878293) (lf 711647909451644944) (lf 4093878293) (lf 4093878293)) (node (lf 1614019) (lf 837765192095219752) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 8707709956493916209164) (lf 7315693637) (lf 7315693637)) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 15906201741) (lf 109955994943512) (lf 15906201741) (lf 15906201741)) (node (lf 1695823) (lf 1008922871206674484) (lf 1695823) (lf 1695823)) (node (lf 7449976937) (lf 8781713109969049321492) (lf 7449976937) (lf 7449976937))) (node (node (lf 9887797112474236461060) (lf 107214061027356) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 26941189333009) (lf 927828389891653660) (lf 26941189333009) (lf 26941189333009)) (node (lf 729159) (lf 1004393987374891044) (lf 729159) (lf 729159)) (node (lf 2056315) (lf 9003074048749571244070) (lf 2056315) (lf 2056315))) (node (node (lf 936828446616682632) (lf 918844288233209928) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9224227824150619963546) (lf 1144027563506122780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 9445588724443871952904) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 8560226102284798001212) (lf 3350935) (lf 3350935))) (node (node (lf 6509813789) (lf 1143993478645350416) (lf 6509813789) (lf 6509813789)) (node (lf 5302198343) (lf 1144016568389681192) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 6936723447322287325198) (lf 7449944167) (lf 7449944167)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3473789) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877964951692) (lf 1144009971319816216) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 1712209) (lf 1144030862041055286) (lf 1712209) (lf 1712209)) (node (lf 8657903697) (lf 6936777502612443775012) (lf 8657903697) (lf 8657903697))) (node (node (lf 81605370723237347941498886) (lf 123151745310748) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 92487031319405306755432466) (lf 95661001654300) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023647) (lf 950367286131720252) (lf 2023647) (lf 2023647)) (node (lf 68727329366077) (lf 8560145027595900534826) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46730922074117) (lf 1135030264486920288) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638576148527) (lf 9297942726354516951070) (lf 34638576148527) (lf 34638576148527)) (node (lf 9445746397716005191888) (lf 6493920523659648335884) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260687) (lf 8781713133058793504830) (lf 3260687) (lf 3260687))) (node (node (lf 1466531) (lf 954842291477331984) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485861384) (lf 927837185984856110) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274569) (lf 8781505941087655018510) (lf 7047274569) (lf 7047274569)) (lf 3350935)))) (node (node (node (node (lf 155655) (lf 3490127) (lf 155655) (lf 155655)) (node (lf 26940786663461) (lf 9372080975723843518480) (lf 26940786663461) (lf 26940786663461)) (node (lf 5167996939) (lf 8265060175009817395246) (lf 5167996939) (lf 5167996939)) (node (lf 15772246187) (lf 9002776801278559600660) (lf 15772246187) (lf 15772246187))) (node (node (lf 900799099506311300) (lf 1144021517400522768) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049777679) (lf 954865381221548056) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858284177) (lf 9298167929425630068808) (lf 114912858284177) (lf 114912858284177)) (node (lf 112434676543674628493180980) (lf 9445498668943998795814) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1140973581) (lf 107214061092910) (lf 1140973581) (lf 1140973581)) (node (lf 30239992635415) (lf 109955995058204) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608356753915930) (lf 6493992579054663139336) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358887615) (lf 9445615768031868780592) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2080612379) (lf 79168327090192) (lf 2080612379) (lf 2080612379)) (node (lf 140200551866527) (lf 9371864810638310735902) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892547) (lf 6567833600744187363340) (lf 1892547) (lf 1892547)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 86864908501016) (lf 12550791339) (lf 12550791339)) (node (lf 130305886871749) (lf 138546787041332) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438094895) (lf 8560136008302017871892) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13624270987) (lf 113262784528408) (lf 13624270987) (lf 13624270987)) (node (lf 105015105904783) (lf 1135023662652096536) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728659) (lf 9372081013107238862932) (lf 1728659) (lf 1728659)) (node (lf 17249001705) (lf 7674692302657953431590) (lf 17249001705) (lf 17249001705))) (node (node (lf 44533509398537) (lf 116559171977270) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124557991190806554) (lf 954873077803057180) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321749) (lf 7010564463514253410312) (lf 6510321749) (lf 6510321749)) (node (lf 2105599) (lf 8560226096787239862322) (lf 2105599) (lf 2105599))) (node (node (lf 1302559) (lf 7822131135164449013776) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1144009971319816232) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 9445588726642895208460) (lf 6778560549) (lf 6778560549)) (lf 3457327))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 12685025421) (lf 123151745089560) (lf 12685025421) (lf 12685025421)) (node (lf 100949364644900102929432590) (lf 1144037459110920244) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8657952873) (lf 9445831925420820168724) (lf 8657952873) (lf 8657952873))) (node (node (lf 13758505101) (lf 10939187228) (lf 13758505101) (lf 13758505101)) (node (lf 1369121227842846736) (lf 1144001175226662940) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 974931) (lf 1044957720103157796) (lf 974931) (lf 974931)) (node (lf 17114833147) (lf 9445525692740786323498) (lf 17114833147) (lf 17114833147))) (node (node (lf 936845489248239752) (lf 954875282128011340) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 68723570860085) (lf 1135030259721961500) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232471756) (lf 8781587002582412951560) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3211529) (lf 8707908141265799938108) (lf 3211529) (lf 3211529))) (node (node (lf 1946361873) (lf 7527055287578597376016) (lf 1946361873) (lf 1946361873)) (node (lf 15503794375) (lf 1135019264605519912) (lf 15503794375) (lf 15503794375)) (node (lf 6912794663) (lf 6567833601843698991118) (lf 6912794663) (lf 6912794663)) (lf 3506487))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 112155286732824) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412361) (lf 9298059835337991585850) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380159482921549904) (lf 7010609514903689986084) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 113809185431687) (lf 139651063988252) (lf 113809185431687) (lf 113809185431687)) (node (lf 133052920774802) (lf 918829986595848220) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288981) (lf 1099000917242314812) (lf 6510288981) (lf 6510288981)) (node (lf 114852565098911132447113276) (lf 7010564485504485965872) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10000416900) (lf 79166716444688) (lf 10000416900) (lf 10000416900)) (node (lf 69823216705583) (lf 927828389891833886) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564909264) (lf 8559955859918876213260) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277077) (lf 9003083094431732973676) (lf 3277077) (lf 3277077))) (node (node (lf 10773348921001831055364) (lf 7822257235954015617040) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 900815587817996334) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 6936714443421567451156) (lf 15638241481) (lf 15638241481)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 3489890328) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 8265069182209072152622) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845590604) (lf 8560081965106489327636) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 109960827576452) (lf 107212987154456) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015240155307) (lf 954873077803057176) (lf 105015240155307) (lf 105015240155307)) (node (lf 123709085524113) (lf 8265096220299510841420) (lf 123709085524113) (lf 123709085524113)) (node (lf 16980549861) (lf 8560081975002093977638) (lf 16980549861) (lf 16980549861))) (node (node (lf 26939175854089) (lf 1008913530592428078) (lf 26939175854089) (lf 26939175854089)) (node (lf 11437512784544503578646) (lf 123151745204252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056413) (lf 8781388844198808289288) (lf 2056413) (lf 2056413)) (node (lf 9445881521099733975230) (lf 9003083061446384140336) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10671579275) (lf 918813493921284112) (lf 10671579275) (lf 10671579275)) (node (lf 2105535) (lf 8265096195010743402526) (lf 2105535) (lf 2105535)) (node (lf 1925283) (lf 8781442889593360089100) (lf 1925283) (lf 1925283)) (lf 3326245))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 12685025451) (lf 954849988058529816) (lf 12685025451) (lf 12685025451)) (node (lf 130306155323533) (lf 1135009369000722484) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 9445579723841686962196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42332338626571) (lf 123158389325848) (lf 42332338626571) (lf 42332338626571)) (node (lf 131404458746023) (lf 1144052852273938456) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762089264516544363790356) (lf 950373879711924232) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443580633) (lf 9002857875967457067046) (lf 16443580633) (lf 16443580633))) (node (node (lf 97316511015049) (lf 138551552344118) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015911276715) (lf 927853678659469340) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 7674692286165279014920) (lf 6241820749) (lf 6241820749)) (node (lf 17249050849) (lf 8560145037491505184828) (lf 17249050849) (lf 17249050849))) (node (node (lf 105014031999119) (lf 783705503087001616) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115943859833552900) (lf 138546787024936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 6493920524759159963662) (lf 15638241445) (lf 15638241445)) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 15906349221) (lf 95661135872024) (lf 15906349221) (lf 15906349221)) (node (lf 131405666967695) (lf 1144024264971190326) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657952817) (lf 8707610890496253411364) (lf 8657952817) (lf 8657952817))) (node (node (lf 25840603766799) (lf 112163272884252) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450129) (lf 102258474024988) (lf 1450129) (lf 1450129)) (node (lf 103367511432038938879508502) (lf 1044957720237375526) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114816755) (lf 7010609518202224869418) (lf 17114816755) (lf 17114816755))) (node (node (lf 12013707411) (lf 954876383787122766) (lf 12013707411) (lf 12013707411)) (node (lf 1423205656064114740) (lf 86864908582942) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 778271) (lf 5460875833932270125068) (lf 778271) (lf 778271)) (node (lf 3178765) (lf 8781713131959281877052) (lf 3178765) (lf 3178765))) (node (node (lf 1297053187236364304) (lf 9371729694952907980816) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 1646665) (lf 1135023662652096552) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 9445525677347623534606) (lf 15638257831) (lf 15638257831)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 138546787024920) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 7822347331036307374138) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 8707709969688055742500) (lf 7852679219) (lf 7852679219))) (node (node (lf 96217938911371) (lf 900827138461597726) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661834773) (lf 1135002771930857500) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288921) (lf 1153044112770859068) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513900345000124) (lf 9445534703238575964208) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 116558232961156) (lf 79168327057424) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216672799) (lf 954849988058726430) (lf 69823216672799) (lf 69823216672799)) (node (lf 827459) (lf 6567779557548658819084) (lf 827459) (lf 827459)) (lf 3473689)) (node (node (lf 125355399856260) (lf 7527172381168909221904) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668971721) (lf 1008901980485500974) (lf 128107668971721) (lf 128107668971721)) (node (lf 8255283307) (lf 9002749779680795328532) (lf 8255283307) (lf 8255283307)) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 112155286536216) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 9298113871936450363438) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 9445525680646158417940) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1812062219) (lf 10939170840) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 1008918473160097816) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229322158224) (lf 9372081008709192351820) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 9445525690541763067942) (lf 8523800631) (lf 8523800631))) (node (node (lf 1140957193) (lf 107214866432052) (lf 1140957193) (lf 1140957193)) (node (lf 34638710399019) (lf 918836583665713180) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 8560036922513145774088) (lf 1728715) (lf 1728715)) (node (lf 2105473) (lf 8560136024794692288562) (lf 2105473) (lf 2105473))) (node (node (lf 837756402512576650) (lf 1134986279256293392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140750240579760) (lf 9371954882630858309662) (lf 140750240579760) (lf 140750240579760)) (node (lf 7315726437) (lf 8707664920497642422284) (lf 7315726437) (lf 7315726437)) (lf 3260711))) (node (node (node (lf 2483134469) (lf 3309923) (lf 2483134469) (lf 2483134469)) (node (lf 11476967565) (lf 95660598951960) (lf 11476967565) (lf 11476967565)) (node (lf 8707800064226900869260) (lf 1135019264605519924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1076488969238724782) (lf 9445588731040941719572) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81000833945388945089052676) (lf 107212987154460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715651750) (lf 86865042718748) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117540287063797563540) (lf 950362884998135822) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105577) (lf 9445588740936546369574) (lf 2105577) (lf 2105577))) (node (node (lf 114908697043081) (lf 1008908582051905594) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816351084699) (lf 1144026463994478620) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 9002857859474782650376) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 7674728343549600366652) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552427150) (lf 918813493921382416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7822338331541218279556) (lf 900822184887795752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 7010501416418004992014) (lf 16443547845) (lf 16443547845)) (lf 3277107))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965000868) (lf 927837185984806936) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8191291231262545068174) (lf 1144026463994478646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315726385) (lf 8560081973902582349860) (lf 7315726385) (lf 7315726385))) (node (node (lf 43432789794823) (lf 116553870237724) (lf 43432789794823) (lf 43432789794823)) (node (lf 63225878470707) (lf 116553870016540) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728711) (lf 1153037514895786032) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 8707709972986590625834) (lf 16846250171) (lf 16846250171))) (node (node (lf 46730922074131) (lf 1008922877850550356) (lf 46730922074131) (lf 46730922074131)) (node (lf 16980091067) (lf 1134993975837786142) (lf 16980091067) (lf 16980091067)) (node (lf 1826975) (lf 6936615359831718608908) (lf 1826975) (lf 1826975)) (node (lf 3293453) (lf 9445831947411052724284) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 954842291477315600) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 95661135921198) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7674692289463813898254) (lf 16577781927) (lf 16577781927)) (lf 3244349))) (node (node (node (lf 40134926082057) (lf 89619861569552) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770743847) (lf 112155286749208) (lf 34637770743847) (lf 34637770743847)) (node (lf 5436448785) (lf 9371900854828492554298) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 8781505953182282924068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113811198828687) (lf 1134996726899245086) (lf 113811198828687) (lf 113811198828687)) (node (lf 64324987412501) (lf 109955995041820) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777877) (lf 6936606350433440595976) (lf 1777877) (lf 1777877)) (node (lf 70927023726655) (lf 8560136023695180660784) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 3691192343) (lf 918813493921251344) (lf 3691192343) (lf 3691192343)) (node (lf 12819325103) (lf 8264979101420431556638) (lf 12819325103) (lf 12819325103)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440925)) (node (node (lf 88859811120685952419553314) (lf 8265060158517142978576) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8560262142083443769540) (lf 8264979110216524578862) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 6936723450620822208532) (lf 7181262891) (lf 7181262891)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 9371900831738748370960) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8560262142083443753096) (lf 9371846805035894243374) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 9002758786880050085908) (lf 16846282987) (lf 16846282987))) (node (node (lf 110510650499207) (lf 918841536031588368) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049810447) (lf 900822184887795736) (lf 61026049810447) (lf 61026049810447)) (node (lf 123709085573325) (lf 9371873840927309676616) (lf 123709085573325) (lf 123709085573325)) (node (lf 68727329169461) (lf 9445804912619148918820) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842271574514024582) (lf 113262784528424) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11363716799950764785684) (lf 138546787024924) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1007709) (lf 7010429355525432049672) (lf 1007709) (lf 1007709)) (node (lf 115457101795695841518534718) (lf 8707718983484380266544) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1677893641) (lf 711647907975233552) (lf 1677893641) (lf 1677893641)) (node (lf 17114325151) (lf 9371846796239801221150) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 8707610877302113878028) (lf 1876131) (lf 1876131)) (lf 3490079))) (node (node (node (lf 1204363) (lf 3473755) (lf 1204363) (lf 1204363)) (node (lf 10994736874783047434250) (lf 139646432673816) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939109294114947084) (lf 102258474139700) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735087) (lf 9445534687845413175316) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403029131) (lf 107214866432024) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904807) (lf 1135020364117164056) (lf 105015105904807) (lf 105015105904807)) (node (lf 1745107) (lf 9372081009808703979598) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 9445534697741017825318) (lf 17114783975) (lf 17114783975))) (node (node (lf 44533509398541) (lf 109964249595958) (lf 44533509398541) (lf 44533509398541)) (node (lf 94905178124558541550665754) (lf 1144016568389681180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056347) (lf 7674638242969750470664) (lf 2056347) (lf 2056347)) (node (lf 17249067261) (lf 7674701316454277955634) (lf 17249067261) (lf 17249067261))) (node (node (lf 4093878285) (lf 711647909585862672) (lf 4093878285) (lf 4093878285)) (node (lf 1630403) (lf 900815587817930792) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 9445579719443640451084) (lf 7315693605) (lf 7315693605)) (lf 3260715))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (node (lf 12685025445) (lf 112155286634520) (lf 12685025445) (lf 12685025445)) (node (lf 100949364644900102929465414) (lf 1135023662652096564) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8657952877) (lf 9003074038853966594068) (lf 8657952877) (lf 8657952877))) (node (node (lf 9731940491) (lf 10939170844) (lf 9731940491) (lf 9731940491)) (node (lf 3288719401) (lf 954849988058529820) (lf 3288719401) (lf 3288719401)) (node (lf 974937) (lf 1004399484933111844) (lf 974937) (lf 974937)) (node (lf 8523849851) (lf 9445795906519405789222) (lf 8523849851) (lf 8523849851))) (node (node (lf 7674638247921714299016) (lf 954873085252239432) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9224218816401005428890) (lf 1008922871206674460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832804045) (lf 7674728314962298044424) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 8707800054874742849596) (lf 3514795) (lf 3514795))) (node (node (lf 2080579601) (lf 783705503489703952) (lf 2080579601) (lf 2080579601)) (node (lf 6912811079) (lf 954873077803057192) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 8707610878401625505806) (lf 7047274535) (lf 7047274535)) (lf 3408183))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 3624304664) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 1135030259721961526) (lf 44535523156041) (lf 44535523156041)) (node (lf 8657903665) (lf 7010564478907416199204) (lf 8657903665) (lf 8657903665))) (node (node (lf 87420906365067) (lf 123158389325852) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 95661135872028) (lf 133603213598867) (lf 133603213598867)) (node (lf 1630359) (lf 1004410481660166204) (lf 1630359) (lf 1630359)) (node (lf 114852675792889672658419804) (lf 8707718980185845383210) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46732801155093) (lf 1144037461594194016) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576148511) (lf 837756396002246686) (lf 34638576148511) (lf 34638576148511)) (node (lf 1013431976714764496) (lf 6567707499954620760076) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293455) (lf 9445804926912800079934) (lf 3293455) (lf 3293455))) (node (node (lf 55528894308389) (lf 1008885487811084304) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147973) (lf 954858784151732270) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274537) (lf 9445804900524521013262) (lf 7047274537) (lf 7047274537)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 86863432089624) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 9298077843139431333934) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 6567833605142233874452) (lf 1941613) (lf 1941613))) (node (node (lf 900799099506311300) (lf 10938974232) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91277957943850287122169894) (lf 1008908577555300376) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573265) (lf 9372081006510169096264) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549875) (lf 6567833615037838524454) (lf 16980549875) (lf 16980549875))) (node (node (lf 26939175854093) (lf 918841538044854318) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638307581975) (lf 112155286749212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827037) (lf 6936714436824497684488) (lf 1827037) (lf 1827037)) (node (lf 140204578889967) (lf 8560226095687728234544) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3959660571) (lf 79168461307920) (lf 3959660571) (lf 3959660571)) (node (lf 1144019321196232862) (lf 7822347315643144585246) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892515) (lf 6936768482219049484300) (lf 1892515) (lf 1892515)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 12550758539) (lf 86865042718744) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 900822184887795764) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773485263) (lf 8707709960891962720276) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11476885643) (lf 116559171977240) (lf 11476885643) (lf 11476885643)) (node (lf 131404458746027) (lf 1144030862041055256) (lf 131404458746027) (lf 131404458746027)) (node (lf 1744981) (lf 9372081019704308629600) (lf 1744981) (lf 1744981)) (node (lf 2023657) (lf 8560136018197622521894) (lf 2023657) (lf 2023657))) (node (node (lf 79724190736521) (lf 116561319460918) (lf 79724190736521) (lf 79724190736521)) (node (lf 105016045559987) (lf 1008916274136809500) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321741) (lf 7674647250169005228040) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 9445777898717966041138) (lf 17249067233) (lf 17249067233))) (node (node (lf 4228112399) (lf 8264852992934283558928) (lf 4228112399) (lf 4228112399)) (node (lf 55530505183301) (lf 3624304680) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906709733) (lf 8781713105571002810380) (lf 15906709733) (lf 15906709733)) (lf 3178801))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 15906349233) (lf 138546786926616) (lf 15906349233) (lf 15906349233)) (node (lf 131405666967755) (lf 1144052852273938484) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449944145) (lf 6494001601647080685604) (lf 7449944145) (lf 7449944145))) (node (node (lf 13758472325) (lf 13086670876) (lf 13758472325) (lf 13758472325)) (node (lf 1450159) (lf 95660598951964) (lf 1450159) (lf 1450159)) (node (lf 974919) (lf 1004399485067329574) (lf 974919) (lf 974919)) (node (lf 16980599027) (lf 6936777505910978658346) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 954875284275494988) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 1144037459110920220) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 9002947931467330224136) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 8781695117560772362300) (lf 3227913) (lf 3227913))) (node (node (lf 6509797401) (lf 7822203192758487072784) (lf 6509797401) (lf 6509797401)) (node (lf 15503843527) (lf 1144026463994478632) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 6936768483318561112078) (lf 16040927463) (lf 16040927463)) (lf 3522871))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 113254932578328) (lf 61026184060971) (lf 61026184060971)) (node (lf 5436465225) (lf 9371846811632964010042) (lf 5436465225) (lf 5436465225)) (node (lf 13577380159482921353264) (lf 7231970443788607258660) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 96217938927759) (lf 783715955963707422) (lf 96217938927759) (lf 96217938927759)) (node (lf 1089973376418857106) (lf 927837185984806940) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385289) (lf 1153024867290472508) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527069) (lf 8560090987698906873904) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 116558232961156) (lf 711647907975200784) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705567) (lf 1008893184392462366) (lf 69823216705567) (lf 69823216705567)) (node (lf 843877) (lf 8707529812508821061644) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 9445804952201567518828) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414891845003001860) (lf 8264979093723850162192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912455598217) (lf 918829986595913774) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 7674584206371291693076) (lf 128108541542600) (lf 128108541542600)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 3624108056) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 9298086850338686091310) (lf 1679437) (lf 1679437)) (node (lf 16980484331) (lf 8707655917696434176020) (lf 16980484331) (lf 16980484331))) (node (node (lf 1138699) (lf 13086556184) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 1135017065582231576) (lf 97318524510351) (lf 97318524510351)) (node (lf 1008921229322191048) (lf 9298113888429124780108) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16980549845) (lf 8707655927592038826022) (lf 16980549845) (lf 16980549845))) (node (node (lf 44531361898505) (lf 1135014320159031342) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544503480342) (lf 138546787041308) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810587) (lf 6494001586253917896712) (lf 1810587) (lf 1810587)) (node (lf 9445881521099197104318) (lf 9445804919216218685488) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12550660251) (lf 927820693310242832) (lf 12550660251) (lf 12550660251)) (node (lf 1548465) (lf 9298113863140357341214) (lf 1548465) (lf 1548465)) (node (lf 1990851) (lf 9445525676248111906828) (lf 1990851) (lf 1990851)) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 11879669901) (lf 1008893184392282136) (lf 11879669901) (lf 11879669901)) (node (lf 130306960629957) (lf 1144016568389681204) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773255855) (lf 8707718968091217477652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 42332338626565) (lf 138551552344088) (lf 42332338626565) (lf 42332338626565)) (node (lf 131403384938639) (lf 86864103194652) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 1004417075240370184) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007273) (lf 9445579733737291612198) (lf 2007273) (lf 2007273))) (node (node (lf 114908697059465) (lf 139651063988278) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911276699) (lf 954875276826345500) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369941) (lf 8560136001704948105224) (lf 8389369941) (lf 8389369941)) (node (lf 2105569) (lf 8707718990081450033212) (lf 2105569) (lf 2105569))) (node (node (lf 999886538786652302) (lf 79168327188496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 102258474139688) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 6493992582353198022670) (lf 16443613413) (lf 16443613413)) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 15906152589) (lf 837765192095219736) (lf 15906152589) (lf 15906152589)) (node (lf 131405532717199) (lf 954875276826345526) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449747505) (lf 8781397866791225835556) (lf 7449747505) (lf 7449747505))) (node (node (lf 43432789811215) (lf 113262784528412) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466419) (lf 109955994943516) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 950362887279837232) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 7231970447087142141994) (lf 17114816747) (lf 17114816747))) (node (node (lf 12013723795) (lf 1008919579315667022) (lf 12013723795) (lf 12013723795)) (node (lf 11658900734477227950108) (lf 86865042800670) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1843423) (lf 6051171644292049518604) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 9445795918614033694780) (lf 3195149) (lf 3195149))) (node (node (lf 303139) (lf 79168461504528) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 1135030259721961512) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 6936777490517815869454) (lf 16577847527) (lf 16577847527)) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637904994319) (lf 139646432870424) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436448841) (lf 9371873833230728282170) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 8781496945983028166692) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124955787) (lf 918841536971112478) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299827) (lf 1144009971319816220) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973286937) (lf 1153051255569743955) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513899808129212) (lf 7010609521500759752752) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14228299908) (lf 79168461275152) (lf 14228299908) (lf 14228299908)) (node (lf 69823216607263) (lf 1008893184392478750) (lf 69823216607263) (lf 69823216607263)) (node (lf 876647) (lf 6936714439023520940044) (lf 876647) (lf 876647)) (lf 3490073)) (node (node (lf 1368103) (lf 7600959357463881646096) (lf 1368103) (lf 1368103)) (node (lf 119311039013001) (lf 1135002771930923054) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315742795) (lf 9445471637450629873684) (lf 7315742795) (lf 7315742795)) (lf 3457353)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 113254932381720) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 9371900848231422787630) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 6936777493816350752788) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 13086654488) (lf 2885804043) (lf 2885804043)) (node (lf 131403519221927) (lf 1135019264605519896) (lf 131403519221927) (lf 131403519221927)) (node (lf 1008921229187940496) (lf 9298113889528636407886) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023667) (lf 6936777503711955402790) (lf 2023667) (lf 2023667))) (node (node (lf 26939175837705) (lf 113262784528436) (lf 26939175837705) (lf 26939175837705)) (node (lf 33539064487979) (lf 927843783054671900) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403)) (node (lf 8658083965) (lf 8707709977384637136946) (lf 8658083965) (lf 8658083965))) (node (node (lf 15944730714125) (lf 1143993478645252112) (lf 15944730714125) (lf 15944730714125)) (node (lf 565315) (lf 9372080983420424912926) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 7231970430594467725324) (lf 7047258181) (lf 7047258181)) (lf 3309863))) (node (node (node (lf 4630618117) (lf 3178861) (lf 4630618117) (lf 4630618117)) (node (lf 15906201765) (lf 3489988632) (lf 15906201765) (lf 15906201765)) (node (lf 8707854109071898132620) (lf 1144026463994478644) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696787118) (lf 9445615752638705991700) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 9887797105876965343236) (lf 13086556188) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781442908838841073806) (lf 837756396002066460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9003002018649834406036) (lf 950349691261059092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105561) (lf 9445669805729839185958) (lf 2105561) (lf 2105561))) (node (node (lf 114910844559501) (lf 1008913531397734458) (lf 114910844559501) (lf 114910844559501)) (node (lf 7010609527555859234970) (lf 954876376337989660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8389369885) (lf 9445579717244617195528) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 8707746011679214305340) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140077751713934) (lf 954842291477217296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 918836583665713192) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 8560027918612425900046) (lf 16443547813) (lf 16443547813)) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280492531852) (lf 954858784151683096) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8781650092566125297806) (lf 1144027563506122806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8657936465) (lf 8707655926492527198244) (lf 8657936465) (lf 8657936465))) (node (node (lf 43433863667727) (lf 116561319460892) (lf 43433863667727) (lf 43433863667727)) (node (lf 92484965266054652776169490) (lf 123151745089564) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2023635) (lf 950363986925699122) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 8781496949281563050026) (lf 2072701) (lf 2072701))) (node (node (lf 46732801122323) (lf 1135023667417153620) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980091067) (lf 1144001175226744862) (lf 16980091067) (lf 16980091067)) (node (lf 1843297) (lf 7010402336126691033100) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 8781532989073698357310) (lf 3326221) (lf 3326221))) (node (node (lf 1351843) (lf 1008885487811067920) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 837765192095268910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8560136005003482988558) (lf 15503777959) (lf 15503777959)) (lf 3277117))) (node (node (node (lf 79790579942186610048679940) (lf 107212047613968) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 25841409253391) (lf 116553870131224) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510223433) (lf 9298167921729048674362) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 9445588739837034741796) (lf 2007157) (lf 2007157))) (node (node (lf 6420178585566483398790) (lf 1135014319085289502) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 33538661720085) (lf 112155286732828) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272265) (lf 7674476113383164837896) (lf 15101272265) (lf 15101272265)) (node (lf 115457138711704186634747998) (lf 8707709976285125509168) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3691241495) (lf 954842291477086224) (lf 3691241495) (lf 3691241495)) (node (lf 12819325087) (lf 9297996769550045495326) (lf 12819325087) (lf 12819325087)) (node (lf 1892581) (lf 9002749775282748817420) (lf 1892581) (lf 1892581)) (lf 3490077)) (node (node (lf 88859811084653856798556166) (lf 9371864802941729341456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7969930299079227113608) (lf 9297996778346138517550) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 7010510426915794632724) (lf 16040960235) (lf 16040960235)) (lf 3440973))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 9298167898639304491024) (lf 126455045701766) (lf 126455045701766)) (node (lf 5302231115) (lf 7600977388355065577518) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 9445480644649884631060) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499205) (lf 1008913528579162128) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637770711055) (lf 918836583665713176) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858316945) (lf 9298113886230101524552) (lf 114912858316945) (lf 114912858316945)) (node (lf 13724936101522781798452) (lf 9445831934216913190948) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 123158389325864) (lf 1187857) (lf 1187857)) (node (lf 11363716799950764670996) (lf 139646432870428) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1007691) (lf 7674512142180183867400) (lf 1007691) (lf 1007691)) (node (lf 141304358985967) (lf 8781505959779352690736) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10330573011789929414664) (lf 79167521783824) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911243935) (lf 7822338308443889827870) (lf 105015911243935) (lf 105015911243935)) (node (lf 1925351) (lf 8781397853597086302220) (lf 1925351) (lf 1925351)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3490139) (lf 1335435) (lf 1335435)) (node (lf 10994736881380117200906) (lf 86864103194648) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114897932) (lf 116553870131252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 7010609506107596963860) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 109964249595928) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 1144027563506122776) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728707) (lf 9298167936022699835476) (lf 1728707) (lf 1728707)) (node (lf 16577896681) (lf 7010609516003201613862) (lf 16577896681) (lf 16577896681))) (node (node (lf 3288473609) (lf 112163272884278) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124558541550600218) (lf 918844280247222300) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956932425629850) (lf 8560081958509419560968) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067261) (lf 8707718984583891894322) (lf 17249067261) (lf 17249067261))) (node (node (lf 33537050976269) (lf 6862900443329807499280) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 1008901980485435432) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 8707718963693170966540) (lf 7852564549) (lf 7852564549)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 11879620749) (lf 113254932480024) (lf 11879620749) (lf 11879620749)) (node (lf 100948774286038799349235726) (lf 1144030862041055284) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976913) (lf 9445795896623801139220) (lf 7449976913) (lf 7449976913))) (node (node (lf 9731940485) (lf 4496719900) (lf 9731940485) (lf 9731940485)) (node (lf 3288719377) (lf 1008893184392282140) (lf 3288719377) (lf 3288719377)) (node (lf 729111) (lf 950362886474530852) (lf 729111) (lf 729111)) (node (lf 8389615675) (lf 6936768498711723900970) (lf 8389615675) (lf 8389615675))) (node (node (lf 936845489248256140) (lf 1135017070347386952) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1548349) (lf 1135023662652096540) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 8560226073697495678984) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 8781587031169715273788) (lf 3547567) (lf 3547567))) (node (node (lf 6509813785) (lf 783705503623921680) (lf 6509813785) (lf 6509813785)) (node (lf 4899528711) (lf 954875276826345512) (lf 4899528711) (lf 4899528711)) (node (lf 7449927719) (lf 9445480641351349747726) (lf 7449927719) (lf 7449927719)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 102258474123288) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412365) (lf 1144037459110920246) (lf 53331750412365) (lf 53331750412365)) (node (lf 7047094321) (lf 9002812838871671652388) (lf 7047094321) (lf 7047094321))) (node (node (lf 113809185431691) (lf 138551552344092) (lf 113809185431691) (lf 113809185431691)) (node (lf 102266595197074) (lf 837765192095219740) (lf 102266595197074) (lf 102266595197074)) (node (lf 2023575) (lf 1044951124644003900) (lf 2023575) (lf 2023575)) (node (lf 114852675792889672658288700) (lf 9445588743135569625130) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46732801187861) (lf 1144037463741677664) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823216705591) (lf 900806791724957726) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564942040) (lf 6936642381429482881036) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178773) (lf 8781713136357328388164) (lf 3178773) (lf 3178773))) (node (node (lf 10773132748219717271556) (lf 1134986279256506384) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035271) (lf 1008901980485484590) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 6493992585651732906004) (lf 7047028777) (lf 7047028777)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 2684583960) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893214411) (lf 9371864819434403758126) (lf 13893214411) (lf 13893214411)) (node (lf 8389501035) (lf 6936768486617095995412) (lf 8389501035) (lf 8389501035))) (node (node (lf 109960357789828) (lf 13086457880) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122137102) (lf 1135009369000722456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912724066449) (lf 8265069198701746569292) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662549) (lf 6936768496512700645414) (lf 16443662549) (lf 16443662549))) (node (node (lf 44531361898509) (lf 954870335063883822) (lf 44531361898509) (lf 44531361898509)) (node (lf 11437260579116744491030) (lf 113254932594716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810643) (lf 7674584199774221926408) (lf 1810643) (lf 1810643)) (node (lf 140204578824383) (lf 8781695110963702595632) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 3959676955) (lf 837748699420655632) (lf 3959676955) (lf 3959676955)) (node (lf 1564861) (lf 9298086841542593069086) (lf 1564861) (lf 1564861)) (node (lf 1990891) (lf 7010555458514021908492) (lf 1990891) (lf 1990891)) (lf 3260709))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 837756396002066456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323589) (lf 918836583665713204) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 8781496937186935144468) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13624500363) (lf 116561319460888) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971407) (lf 1135030259721961496) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 1004392885984198664) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 8707709970787567370278) (lf 17248985321) (lf 17248985321))) (node (node (lf 97316511015053) (lf 123156241842230) (lf 97316511015053) (lf 97316511015053)) (node (lf 103916399648939) (lf 1135017065582231580) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 7010609499510527197192) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 8781713126461723738162) (lf 17249050849) (lf 17249050849))) (node (node (lf 86441664369572064459407374) (lf 9297870661063897497616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 102258474123304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 9003074034455920082956) (lf 16443580645) (lf 16443580645)) (lf 3211569))) (node (node (node (lf 11074117765) (lf 3228021) (lf 11074117765) (lf 11074117765)) (node (lf 15906250893) (lf 139646432772120) (lf 15906250893) (lf 15906250893)) (node (lf 131405666967751) (lf 1008908577555300406) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449944113) (lf 6936723459416915230756) (lf 7449944113) (lf 7449944113))) (node (node (lf 918813498284261508) (lf 102265520603164) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702673) (lf 3489988636) (lf 11879702673) (lf 11879702673)) (node (lf 581655) (lf 950362886608748582) (lf 581655) (lf 581655)) (node (lf 16980599019) (lf 7010564482205951082538) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 1135019269370642508) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810909) (lf 1144052852273938460) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 9445669789237164769288) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 9003056046445689634876) (lf 3293449) (lf 3293449))) (node (node (lf 6509797393) (lf 8264925050528321617936) (lf 6509797393) (lf 6509797393)) (node (lf 13893165191) (lf 1135020364117164072) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 7010555459613533536270) (lf 16577798375) (lf 16577798375)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 34637904994343) (lf 116553870114840) (lf 34637904994343) (lf 34637904994343)) (node (lf 6510223439) (lf 7822338323837052616762) (lf 6510223439) (lf 6510223439)) (node (lf 13577380159482652917808) (lf 7674692301558441803812) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 113810124972175) (lf 89620801290270) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089973376418857106) (lf 954858784151683100) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973385241) (lf 1153037515701092412) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345131228) (lf 8707664940288851722288) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14228299922) (lf 79167521751056) (lf 14228299922) (lf 14228299922)) (node (lf 34638307647519) (lf 1134993975837884446) (lf 34638307647519) (lf 34638307647519)) (node (lf 876645) (lf 9445399575458545303564) (lf 876645) (lf 876645)) (lf 3375385)) (node (node (lf 10773348927598900822020) (lf 9297996761853464100880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668906181) (lf 927837185984872494) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 8560027921910960783380) (lf 1925227) (lf 1925227)) (lf 3375433)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 102258473926680) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162629) (lf 9371873826633658515502) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 8781442893991406600212) (lf 16980484325) (lf 16980484325))) (node (node (lf 1006739467) (lf 95668450738200) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221931) (lf 1144024264971190296) (lf 131403519221931) (lf 131403519221931)) (node (lf 941365585509941392) (lf 9371900864724097204300) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547861) (lf 8781442903887011250214) (lf 16443547861) (lf 16443547861))) (node (node (lf 3288473615) (lf 1144021519413788718) (lf 3288473615) (lf 3288473615)) (node (lf 1531963) (lf 139646432886812) (lf 1531963) (lf 1531963)) (node (lf 2056415) (lf 6936723444023752441864) (lf 2056415) (lf 2056415)) (node (lf 9445881518900173848766) (lf 9445831940813982957616) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12550627475) (lf 954842291477118992) (lf 12550627475) (lf 12550627475)) (node (lf 2105533) (lf 9371900839435329765406) (lf 2105533) (lf 2105533)) (node (lf 1597603) (lf 6936777489418304241676) (lf 1597603) (lf 1597603)) (lf 3211559))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 15906250923) (lf 1134993975837704216) (lf 15906250923) (lf 15906250923)) (node (lf 130305886822541) (lf 1135017065582231604) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983758) (lf 8781505944386189901844) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 42333143965709) (lf 139651063988248) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458745999) (lf 783713199668314140) (lf 131404458745999) (lf 131404458745999)) (node (lf 134704470204565) (lf 1044957718224109576) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007257) (lf 8707718977986822127654) (lf 2007257) (lf 2007257))) (node (node (lf 114910844559503) (lf 918841538850160698) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015911211163) (lf 1008918473160097820) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 8707709954294892953608) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 8781505966376422457404) (lf 3187075) (lf 3187075))) (node (node (lf 999903581552459926) (lf 79168461406224) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377215173) (lf 123151745204264) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 6567779558648170446862) (lf 15906676933) (lf 15906676933)) (lf 3195187))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 15906349197) (lf 900815587817930776) (lf 15906349197) (lf 15906349197)) (node (lf 131405532684431) (lf 1008918473160097846) (lf 131405532684431) (lf 131405532684431)) (node (lf 8657936489) (lf 9445480653445977653284) (lf 8657936489) (lf 8657936489))) (node (node (lf 43433863553039) (lf 116553869975580) (lf 43433863553039) (lf 43433863553039)) (node (lf 32439284441139) (lf 112155286634524) (lf 32439284441139) (lf 32439284441139)) (node (lf 2023641) (lf 1004406082808283184) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 7674692304856976687146) (lf 17114816699) (lf 17114816699))) (node (node (lf 12013756563) (lf 1135020368882270286) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656064065564) (lf 837756396002148382) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1827023) (lf 6493893502061884063756) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 9003083068043453907004) (lf 3244301) (lf 3244301))) (node (node (lf 319523) (lf 837748699420852240) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 1144037459110920232) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 8707664921597154050062) (lf 16040911047) (lf 16040911047)) (lf 3522875))) (node (node (node (lf 40133852274697) (lf 89619861536784) (lf 40133852274697) (lf 40133852274697)) (node (lf 61027123601455) (lf 102258474139672) (lf 61027123601455) (lf 61027123601455)) (node (lf 6510223437) (lf 8265096210403906191418) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 9002857874867945439268) (lf 16577880243) (lf 16577880243))) (node (node (lf 96217938911367) (lf 954870333990141982) (lf 96217938911367) (lf 96217938911367)) (node (lf 29140480991253) (lf 3624304668) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272277) (lf 5460866824533992112136) (lf 15101272277) (lf 15101272277)) (node (lf 9445872510601273245884) (lf 7231970450385677025328) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1237015) (lf 837748699420622864) (lf 1237015) (lf 1237015)) (node (lf 11732412989545260630046) (lf 7527109338470707314718) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 843843) (lf 7010501415318493364236) (lf 843843) (lf 843843)) (lf 3522841)) (node (node (lf 30239724216359) (lf 7822320286348798918672) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 1144009971319881774) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742763) (lf 6494001592850987663380) (lf 7315742763) (lf 7315742763)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 116553869918232) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 9298167915131978907694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960527) (lf 7010564470111323176980) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033287691) (lf 10939187224) (lf 5033287691) (lf 5033287691)) (node (lf 105015240155279) (lf 1144026463994478616) (lf 105015240155279) (lf 105015240155279)) (node (lf 696403) (lf 9371900865823608832078) (lf 696403) (lf 696403)) (node (lf 2089207) (lf 7010564480006927826982) (lf 2089207) (lf 2089207))) (node (node (lf 44531361882121) (lf 123156241842228) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638576115755) (lf 954865381221548060) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 6936741458422261956616) (lf 1728667) (lf 1728667)) (node (lf 70927023841377) (lf 8781496953679609561138) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 33537051025421) (lf 711647908646338576) (lf 33537051025421) (lf 33537051025421)) (node (lf 581699) (lf 95661001654312) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 7674692288364302270476) (lf 7047258149) (lf 7047258149)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3244397) (lf 2483200005) (lf 2483200005)) (node (lf 12684976269) (lf 3624206360) (lf 12684976269) (lf 12684976269)) (node (lf 8707854107422429315212) (lf 1135020364117164084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712428351662) (lf 9003056024455457079316) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9887797112474236461066) (lf 95660598911004) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8781505959783715651726) (lf 900806791724777500) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9002984002601856041108) (lf 950362885400789012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1908953) (lf 8781695105466144456742) (lf 1908953) (lf 1908953))) (node (node (lf 114910844559497) (lf 1135014320964337722) (lf 114910844559497) (lf 114910844559497)) (node (lf 9224227824150620029098) (lf 1008919572671741980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 7674701293364533772296) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 8781532987974186729532) (lf 3285391) (lf 3285391))) (node (node (lf 2080612377) (lf 1008885487810969616) (lf 2080612377) (lf 2080612377)) (node (lf 8412670170696942895236) (lf 927843783054671912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9002749776382260445198) (lf 15369543845) (lf 15369543845)) (lf 3506485))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965000844) (lf 1008901980485435416) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8781650092566125265038) (lf 1008922871206674486) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8657936433) (lf 8781442902787499622436) (lf 8657936433) (lf 8657936433))) (node (node (lf 81604190059559036492267526) (lf 123151745048604) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 92487031319406406334308386) (lf 138546786926620) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728663) (lf 950363987596787772) (lf 1728663) (lf 1728663)) (node (lf 70926889558125) (lf 9002857878166480322602) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 29139004497941) (lf 1144030866671910996) (lf 29139004497941) (lf 29139004497941)) (node (lf 2072765) (lf 783713200071098398) (lf 2072765) (lf 2072765)) (node (lf 8657838161) (lf 6051198665889813790732) (lf 8657838161) (lf 8657838161)) (node (lf 3162383) (lf 8781587032269226901566) (lf 3162383) (lf 3162383))) (node (node (lf 1368227) (lf 1134986279256490000) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 900815587817979950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 8781496933888400261134) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162431))) (node (node (node (lf 79791760533807327459983364) (lf 878288798419763216) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 61026049810471) (lf 123151745204248) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436416017) (lf 9371954898024021098554) (lf 5436416017) (lf 5436416017)) (node (lf 68727329415253) (lf 8781695104366632828964) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7600842263877932630150) (lf 1144021518340046878) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 113254932578332) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843417) (lf 6936615357632695353352) (lf 1843417) (lf 1843417)) (node (lf 115457138711704186634616894) (lf 8781496952580097933360) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671546515) (lf 1008885487810838544) (lf 10671546515) (lf 10671546515)) (node (lf 17114325179) (lf 9371783745845017919518) (lf 17114325179) (lf 17114325179)) (node (lf 1925349) (lf 9445471633052583362572) (lf 1925349) (lf 1925349)) (lf 3522845)) (node (node (lf 88859811120685952352403462) (lf 8265069165716397735952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 9371783754641110941742) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 7674593213570546450452) (lf 16846266603) (lf 16846266603)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p28432 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c5d7c6bb1a9d183e18b814f1a1e341c01f81d5044634841978d3313f2079c3c688530fb6068c1a84357829e343c0a98d07007e1e7c3ca8d1903aa15bc2ba81fb03fa002402f8d0106ae0c5c5cf8d21065e34cc4fc81ed0f1a214c3ed835106a6069c67e860f048635225cfc1d504410d5e2b785ef029e343c0a98d07007e05540ab802503c6075465a82e90b0219d46a6830303da1e3442987570fb63ecc6a48b9f175e0d5c69085f91a960adc69f8365036e2d4a7d9c5ef0bee3fa41178d2086af053c687803f0486090467e8d33034e0d5c06086dd1f653fa62fb85f11a420abc6a54fe78b523f962cf8fa31a993f8e2cf8fa29fc313e42744fdf8cee3f7635f84e89fb7053c68782f91fb31ad46a64fd180e2081a7e2c5dd09d11f760ef814f1a1e34cc4fc82f105fe34b46a686751ee106660cc8197005d1dde0ec87950f3e07f400482248ecf048467e475590b21d523acc7a31f821e0239fc5f91a951cf62c786388e6f043416546f18f2a215c3d682ca8d5f19d46a641b3836603f22d0c1d704ca07ec0fe830900be34fc1558d00886b045c680442b895a12bc6a282ed8746094621b83c0848b10d42158526829f1abc6a682511a661bc4018804f00ae014c67e8d451a0e09143718d490b72094469986af1a9a1bc400b8031009e33f402b8d4500a6341c12286e31a921b740d385a103ba053c33886731a5a0bb418b823d06a234847e88736829f094469986af1a9a1bc4018804f19fa015c6a280531a0e09143718d49095e069c2d0823d1a42076439e8d2d029e0c740b482e30ece215c3da473d8d5e35341288d330de2005c018804f19fa015c6a280531a0e09143718d49047a3f4469081dd05ce0c5c7e24245834e16841228d2506ae12bc3ed87dd0e7a1cfc3b4875902d200347e447478e8e1dda7e7c1dd0b7207ca3ecc68b082a1f6237bc6bb1a8d1bc60ee8fcf03e51ae637885130ded1aae2e9820700de01c435c86ab09d13f2609080b88fb312b425783c11a891cde04c81d90fb21f7439b873f0f3e1d6411280c10bde3ece20a861a8b4f0e8c1e042538b9a17b2128c2451a4a09442d985b91f9109463578d4d1f5e35142d3839d03ba07cc11c825104a600c40298d211fa233f46a48d0703b202642fb841d095e08941d987e78f3e215c3f346af8d5e3ecc11c8d329faf01b41024fd590b21eba7e9c201040600742c3822e9f671abc11d85bd047a07740f98cfd1a92168402b80531a8a10ec683841d034e2bf2357c6af1a4216f40ee82531a663ecc18b831d1a5a3eac00b81f29fa334841228d251f3609ac7e8806d1a013ece12a8cfd04a634cc69081d90b7a16840ee81f30026014c6838fb31fa334841228d2503ba09947cd826d040a17646a54fc584aa33f41298d3300a6341c0ec8fb30b4307747e285a1062e3f3c0f980171fa235343578fab047a094c6968d21063a34ca7e8c1dd1f9e07cc0298d07002e3f142d0831705f60b9c6964fcf8b723f3a7e4cd471083196c6a447438e8621027e3c8570f293f160ec8d21047a1abc7e38d4c8b4307742d085b903e6094c00b80531a66341c18082f31f8a35327d1c6b51a8d16867d78d45073a07746a486af1a9a16847e48fc71a423f3c0f98031009e014c67e8d07013210747d1883d044d3f3e6a482451a4a16cc7e6c65b1a8d3f2e7b88d069f5f077402b8fae9f931abc6a68d490bee34847e3c1dd047234cc17a83011a5a341c02981f30b023dc2357c2451a92349432d865f1a8e1abc6a74fc59a5a3f0e33a82ea9f831cf43cc478790861e1a7dfc5f704453ef63ca88570f593eee012822d05d93ee604c82209f6f1e5c7dac8590f413ece0d3809906a2088441e87d89f6320f43a94fad8746015c2df83bc907b215c3cf44418f2e21643db443b8882144421d424583ba09241228247046235246998cfd1a423eb441e8d451f5f16fc0f9475b90561d6a7d2c7570fd3214c3f4483d848e33f401e82491a9210742d1839d048a34cc1188d211f5a02642fb81d903ba07cc2c085bd1a9a1b8c309883d107e1cdc39e879f0fd2089c1d98317063a12bc6968fa51a0d3eb604c85f703b2077400b803100ae014c6a28d07073a168c20e81a701821d4c3ab87370e7a1e7c3f4822707660c5c18e84af1a5a35347d5c67505d93ea6429878c9f4f169401f81ee9f4b054c1764fa38ea61f9c060816707653e8639e88390af51e060ec805f04fa07f2081c86b0f010406080801d020527e66878d3305fa341a4fac9f508fe11d44fc49f59f4227e423489f49f4311ec2388c8093f327e423689f29bdf3e846f783011ce13e8617f83031c553e7e02e85c503f93e760548603045d1fd642587f49f37346469282671a413e662aa84fd09261592688c213041634427c2c5571f093e5e1548f929f2b0fbc1f284e89f27182431d4f918db61b642cc4405832600ba1ffc40509aa0ffa7c7c3a3096e16ec1e046058c0e18142934f8d905e3e2e42f880e8e8b1d144054f898aae0f24207848308b53e1e368822b06ba0d0a7c2c3c908bd3e0e1e485550912116a7c0c6d70e2918fe304822e8c7b18fc2c3863c867f06341a48324867b0cfc292833c9eff0ad41044f7d8c2a185c2cc4f7b832a06da7bcc2d706253dde0bd8165030d3dd66a58d490c9234927b9c1d905060c6c1114f7182a60baa7b7c1d503d5) (q (ReplayFast.packedGroup 6 0x5a60018d2d029e343c17880071a7e0c6413281d503de1e2442b87950f3e088c0b48d211a320a54184868b1a0107a60ff80090451001e0f480071a4107a6104814f1a1e0a4c1528d2504163462003c209029e343c0ea800710a61e8c3718d250416346415982b10d0d001e10480031a5a053c687878d107210ac0f48299054234646a5820f0bf2171c6a38fd903aa0be4339800703dd07a621587b90f1a08240a78d0f1a4a08646a380031a5a053c68781d50d6a353417c867303de0014171831d03d108260018d2d029e343c0ea82091a320a6415282b3056234846a58d010ce21e8c429878d00620be46a68fe3000634b40a78d0f00620be46a681d503d609447ba45a183aa1e343cc81eb000207e2198c5c51f4508260f480031a5a053c68782f10b4234840a78d0f00620cc43c48d0110ae0adc1048d4a800f001c2bd45a1800634b41568d4b0b8e16843ca88570f12000c696814f1a1e00c417881e9871e34ca018c14f1a1e07540f381e90062010c01f803b0b4a16a46a28d0719fa35246a684371f1d1db6026802e8ed30b2c7ea878a8dc70a8439f814f1a1e0754132829f044a0274680416984ca0a440b48d20841317e410446ab8bfa0982343cd4b1a0219c62fc8285013a0892307c29b0ba63f5a198c05f04fa075430781fd0ada15d40f483310495183e0ea87950f2e215c42c87890f4207a42b7824a8783292c0e78a0e86ab261c1a9c1cd137d0cee4df872313810cd62e686388497027413e8224841309fc2e38776834f14fc25e4169829e343c0ea860f0442352c04e82a31a01055e2ba81fe80070824355814f1a1e000c67e803b02d235240ab87d91a9a16a40d3831703aa0f0437181ef0f1a214c3ed8686800705a46a4814f1a1e055c3ec8d4d0b52069c18b820903aa092c11a8d331a420f0437185f7000607bc3c4878d10ae214c3cf883f0fb6089c3098355012a027420a8d01025e033c02681a31a0d000e0b48d49041208d469085f702ae1f646a6824b1a661b8c1e0814f1a1e16a40d3831703c60754001803f044e341c3d18f7110a619c41a94331907a1e220b4c14f1a1e055c3ec8d4d0b52069c18b820903c607543b4816906620cec19a8d331a4234fc1e0876d0fd607bc3c488570f3e088404c87dc8fd7053c687803b0fbb093c67e47d983c63f0a3b6c28104f61f64680806d1a311da60ab86e183c619e417546af90561faa0b4c1a70412093411b81688d0f06941aa43c183c6053c68782ff0d5e0baa1a9c84f0d0d0d467e3878882d30e441a14157829e343c0a98d07007e069c1728157029a00b400b831703aa32cc65a87dd1a6627e41a98d4903460d446a685b50dc21b7436883550fb6214c3c6876903de05a42d584ad07811b860a78d0f007e075434c86b5095a351c0b4859f0eda07bc415879086a3053c687803f03aa16a40f7878d10a61f6c1a8435382a6053c3ee89f91a66341c0d383171a1e07547d3878d10a61f6c1a98d4d0dc6068c1aa435382a6053c3ee89f91a1e07546838fa70f1a214c3ed8d33034e0c5c3588d4f0dc20d4a3eec39504111f66132827b040234620d3c2090d5608240a78d0f03c60ba433a8d4d05ce054c6838303034d1d9e0e38b028d570e54699468b80be07fa344c5f70c25069e338858f0b02053c68781d50b5200fc0f7878f108621443c688530eae1a1c34486dd0dc612bc6a48d450c36105421b823719fa34840d3825781320302104cd25029e343c104820b1a32078c10c8d470ba6081c0378071003e32cc65a8fdf05d5082669281e304ae1a2c18b82091a421aac103814f1a1e16242ec85d31a96351c2cf87d88d570c5c009801f00da1dac68086750ece3532104cd2504ae1a2c10481e3196632d41548d4b0c9e194c6a386ab1a9d08260f182090ed608023ecc1e3029e343c0ea826d0bf2088c3d188530f1a07ac01f8fca8ed7078c00f82ea865f02745cf4209862e078c65a858905ca19d41048d4d002601bc0368d010ece3484197833306761f7469f81bd04ea06b45af4767829e343c2d481d504d6027411087a310a61e340f4830302d6341a345c1e30ece1a2c00f82e68ecf078c2c482e88d17095c0f182068c1f17e47b942579a4a078c68c825704ca09c47cd827304de34046a58d3f01521824199822e84af053c68781d504ae215c3c4842b03d600c401f8d07096f054c0b5442b829e3f9c68742518b6a053c6878031008600fc01d8d451a0e33f41d184b704a10d5e04b810d0171095e68c8d2503c6095c17382eb0cea35340a78d0f0b520c5c3cf81d5085634841978d3305fe07a43c5878d10b2214c3d787db05960d5c6a482430ecd10ae3cf8795044608842ba800903f90d5e18b814f1a1e07547df8d21065e34cc371835284af1e7c68c8d2503c6053c68781d5002e00b40a6815702aa054c683803f06ae183c17485810ce219e433b86751a9a16a418181ed0f1a1e3c4298843107e1dac4288257085634cc1208d490fb21a2c36f83971a9d1f666598cb5095a12bc6a283bf1f2a3f32215c14f1a1e0c0c2d4842b1a921b8c3ec86128857053c6878303007e32cc65a824319fa069c0b484ad095e0f066a282450781095e0a78d0f007e075418185a903da1e3c42188510ed61e7c6928d210eee088c11285c50132351c67e82571a66096c215868b069a05a212bc2571a92) (ReplayFast.packedGroup 6 0xf0c1f044bd89f612f2687c79906291d06008882b0e81341e2d685988ee71fd43b94d01906a205267ecd511a26083c68e480590d6201265ac371175d12f625284bc898f131c26283148973129425c484990962122659c5590e4a1a7c38944bd8d2a12f2405c55b1ef51f1e2a887cb0f8e20d442a880b10de11242838704975f07dc18a47ab90961eaa5afc40f0a4d1df63be883510c927e61a586e68fb7156439387da90bb144c28a834090a3114c080484f831e2106189883f864a20e63e2883390be1f4240cc49f075612c2407c6c50ae11f0e43587c28c5f18bc3f5480990d6206426947eb8d461a942cc47df90e21f7642588088fb71b2c389433f85ae0cfa3e6c55b07163dea2eec55106ea17723ddc4f108fa15823dcc4a90a4d1ede2e985ec8f2b0d6c3ca47b58ab61ed2271c4e309ce1ed61be8f7a897b151c25e47ad81e23e220d3c4a5034d1e962a084910ac91e8629286f28f3f0bfc734479b86261e6642a87c68f2f1a8434e85988f2b1b44379478d8ab20e143898525036d1e1636a86d30b311de625486d30cf51dde1428efe8eeb156436b838b0e311dc6077845a8e7f129425e44b9876a12e239cc4a509711bee41a88328127054c17340918122004c04946f78b9a1b8e2d685ec8d1718bc31985988d0f0d94174834b05ae3c622eec6250e01170e3f287cc8b8321ac43445a186fa15e60ca855b1ef60d040bf82ea8ae71ac41cd45718aa21a6c1b986fe865f155427d853f065d11061b18f288453155411444358792100a215c85f10b90f8e43082dd09690de640886e710aa2182198c2d706090cbe39a856685c70f8c170c80f05bf217c3f842dd90aa204214ac85d0527217c4364251901e217c3b8424d8dae1a7c2ac872b06fe1c4a114c4ff02ad088e2e687108413129434b86050b3107ae34686930b3107a641a878482d3217c3bc41578a861cbc2b340318d8a1b9a007c04303d50036040879510ae1d22005c6090c71001e0ef85dd1fa100163508fc48007055c0078d2504ca000c696814f1a1e07540028007001634640b48d47043200c43c488570f3e1ed410482e3001a2e7c0f44209800e003c692814f1a1e05a46a3821900621e2442b879f001634640ab826503aa15e41118d210552193c6a541e99a420a9c21a41e5906a1dd20b4c007001634642e98005001e34940ef81e4800f00140078d25000e34640ef81690ba60796103806d086905a60078d251a8e05a43328d4e82d3053c6878003041234b2003c0031a5a053c68782f91a9a003c69280071a7e09940ea8309041605a46a3859f0b8a07ec3ca88570f1207ac128884082d3000c7ed8d2c8017003c692814f1a1e082c0018d2d000e34fc184815704ca0754018878910ae1e543da81f900160b72002c157001e34940038d3f04ca000c696814f1a1e07540028d0102d2346415a82a71a9634842fc82230f4221643d782cb0432194c5d78d4682d30c2410582cb0f62214c0f285a0800b003c69280071a7e09940018d2d029e343c0ea80051a320c24105805f05963ef40fc4005800634b40a78d0f000a353c0b4885303d2082617c86b11a9905a60028d4f001e3494132814f1a1e1ec40b482ca83d3003c692814f1a1e1e34018816984321bda002c157000e34fc13280031a5a053c687800505f235340b487ad10ae1e7c3ef832f1a420aa46a586fb035a0de2002c157001e349413280031a5a053c68781d50ca6352c1548d21013a2e7c3d187a110a621643c687b90f5e05a46a685a90ce607bc00282e282d3003c6928265029e343c16582191f45055e00780071a7e000c696831f1a42055c1548f751a7e000c696831f1a420c641208d3282af001c69f80031a5a0c7c69083191a66003c6928265029e343c0ea8d190612082c0ab8d01055e352c2e381fb0f2a215c3c48169047e33f20b4c14f1a1e082c0018d2d03aa00ec01881eb05f23f920abc00f1a4a053c6878d190416000c69680071a7e0c2418c8d33063e348413281d500be07e43ca879710ae21643c4873900620b6411f8cfd0076025c0f585730021003e0038d3f04ca000c696814f1a1e07540b48d4d05f216a4339800f063e348414a8291052e340468c8d4b00be0c242e381ff0f2a1e5c42b88590f121edc170800503dd003e0018d2d02d23534339814f1a1e16a417c826503aa32cc65a824d1a42055c68c81df053a0a6c1048d4b1a02027411487a310a61ee441c82e3001e15ec2e085c3040e351c038806f0d5a3f720abc24d1a42000c69681691a9a19cc0a78d0f05f2001c69f826503aa0c2416f87bb10861e6c3d281571a020a8c6a585f90b8e07a20abc09d00be055c114424d800634b40b48d4d0ce6053c68782f9000e34fc13281d5052a0a4414b8d011a32352c184805f0b8e0b7c22081fe83cb15c42b681d50f321ee40fd81e505bd05a60a78d0f049a3f8c0b4424d800e34fc13280031a5a053c68781d50aea082468c8309049a352c14b82a31a42340418f805f013a07fc3cb88590f420882126c5f90be2348411b8d4884130a4414e873f1a4105a60b482091a960a741988d188413170c7d1416982d2352412682091a9509360038d3f04ca000c696814f1a1e075414b829d0546348468c8d01049a0c2402f87a31f8207fa126c1d5063e3efa104c1691a921ac43228d4e82d309440b4824d1a65))) (q (q (ReplayFast.packedGroup 6 0x101c07486571f71415e3cc886f0fa10fce1f983e709d141562e885cf09d1414e31b82bca0a3414422d42e388ea0b8a828c2b708b13cc616b89e49d0f0764007479f9d0e3cc43cf8f229e630bd417c8e789d0f3a1c7988f5aa09f1a6c0bac1750a9941362ad855907194116539904516dd412e1d58d1c9a8b351401850498cea32ca823c6d10dea090c1a25045838a277a821c8610dd5410604e826b04413cc61788f30a07f0dec81ec22b068521d61cb8d188b87170c43a47bf9a021efa198c34b066140ee26c81b6a0730594711503790b640d62e087d0a0671f441b3817b05ae1e6e34d879b10dd40c60bd883985ae0d9c34d8d2110720c4a7dacfb50f5d21a6362836d1eee0a5437f417590d220b20b7c175002e05ba817c015011540b62768fb8a0570e143bc50298d8a0f8a3c1c7830895409e2888562a04b0e9c29350238d0a27e2810c3830c6a1c5a80fc5cd0f0906f627381bc9fa70dac7e9501d8bfa166280dc3830e2527e636389f8856b0ad431d5019853a18ea80bcfa5075d40563f187929e173c2c2578e1a8c5b18c43168598a02716dc1de43d187a213a2808c1671c65403e258884d084d40364008872a0171b1c3f650098d0a059c1a78e30a00f05f440790058d36134c43750038b760ee2800c32510cf1f5c4334fff879211627fec50708493fee1578f929ff301441dd40f7878632d2079c0f301ee00ba2b0c06d0ac1102620584090e813fde39286cb1feb1a7c388466f8896044c3374ff38d363eaa2dfc5bf0b4d3fc63ee88309fdf0f2424c4fed8b82201436286230dfa13342254feb8fba21c438142e3875614cc1718d1c9fd305ec0c34fe780a20ef27f2c67919653f8e6a286e49fbf11143ef86fc9fbb139c0db4fdb8a6a059434284b4887f148421f4fd987163f527ebc01f02d53f5636b87128f071f743c14fd38c4a1c027e8c5070df9210e27b88429f9b06540de4605804a05aa170c2e109610f7e26783de88ab181422a84129f970f2422d4fc59a5a1bca223c3c3088d3f0e02583ba9f7f13fc3d2472f89fe1cbc2b14fbb8fbe11127dcc3ab1a3a107c426c7ff102503a629983ab01d234723a2c74510990b7e1ee82df083d3ece0bf802e9f571b1437f4fa78c2219b27d1c5bb07793e7e17083de9047176410247418e82208a7cec5b107793dfe32184449eef14f4363834d0dcd34463658710996b101c222486b80aa0ef242fc62506e21c0a42cc6230889177636285dc90af1e443ad80c290ab0f241fd4853808e012c25d484b80d213a2421c53f0ac51a3e2348611083e111440287f884131a3c1044687862e1a1a41dc69b196920de2778f76801f16ac007483583c23f4a125c1d7049520ae1088d109053009c7dd4827842a3e7a412c1d91f7120760ec8fbe8fcb07547d341f983ae07e22b0c1df1efd07f60eb81fc83ff075c0ff41fb83ae07ea112c1d9044908860ec8220844f076411343af873a0eba1d8c39d07610ece1ce83b283df07540f744478a9e111a25ac49f096912c624f84b08a9b15342b046ff8aa21bfa0d7c553035d1c062a887008dfb154437e47058aa21c12225c54f089511162a784448893153c22441ed83aa07b20f3c1d503cd1f5e3f287d68f831f943e0481b906a2072008c85300211d36429874c8f1721643c547ff90961ffa269c85509a51ef642a87bc8fef217c3fb47fb90be1fea3f6c86b10351f3e43587ce8fc71f8c3f6440d905610323b2c82b0ec91d3e415874e8fc3210c3f0457b90ae15ea3afc8570ebd15ee41b857a904720ec2bd450b9052142a410c8250a15207e411850a903b209c285481b903e142a3fbc8210a15134e40e84d28e77206c269440d8fee1032008c73b00211eee2a687ba9f3719d47cbc15505d512e627c854509711c0e2a887028447156411147a58aaa1e92049c1e30125055e2aa81568ce307643384f8f83be3f5a7c0c1e11f393dee0f18faa9eeb17647cb4f718ab23e0231fc1e10c7d07ce0ee81f287730e8c1dc43bf87460efa33dc4a90cf5081e0ef82068ad315542b445658aaa15922b1c5550ac508160ef82048407077c101420183be0802260c4a5098112ee25284ba897f129425f4413874e104a1ddc3a307750ef61d183bc88b7155c22d456b8aaa15aa1e8c3a507a108be0f0822e88bb155c22e44598aae116222fc55708bd11862ab84608e33156438c47118ab21c4238ac5590e290bbe0f182ee85d7078c17542e783c60b9a174c1e305d132ce0f18f708377156c0dd41b58ab606d20dbc55b036d1c4e2ac87128e2f156438b47798d9632ca351c6a30ef1183e0ef860e8acf155427e85669ee7155427f8566837b156c0de4d4f879613a26a6c40f0879352e0768d49832a0e1c0dcc55b0371351e0228088902b01cc0c342238d4a088a408c557079213a23fec3e909d10f8e34283e2896713b424f853d0c220eac6a384b3102a204441a885510ca1ff437481a5084d351e29e81a303421ba42138865100320d440043e3893e14f41a783e29a8b340443242df85be1fea69fc5b30bd90f8e373816707c503a617083dc81cb0394074802e9a5b1b3c36685988fe721543f94d258b3207ac34e86c08eff1f943bf486990d6154443486fe8fa31b242a883670d361bfa149c2930fa134863648367067d1dc62ad83c909161dc268ec49f096534662aa85669a27) (ReplayFast.packedGroup 6 0x188c48b4d519aa23afc1068e7e9a4f349c44781c510f9349e0df81c110f1346e47581bf116d342646a81bf115520ae6848d271056394410b8d1aa27b08a4865d0cb038e070c44750df91663a4e0e588e4866f0cdc2934e5ba1be096a693cd091a4e396c1068e928b43168481c8598a27713ec25d50398e4640e447381cd116940e681c8779070a44ec45d81c7111d44ee3bc8385038644e60e68892a0731c844758e65839a22da6fcc16502be23722d0c599124237e42cc85a1072a00b4177893d0722006c0f9871b0746008c103890712620b5c73289670ef21a7c4b190390e260d2c27d85131d3a398c39c820f0d6a3c6a732c2d70746006c016871d06ce258c78c8e6521d20bf40b88e1e8b4309344b3871d12c61b441ad85a111f323e4865c8b3037e23926fcc599003600b401182eb124207cc4838207126237e448981f7058a3a3472682d705e224f41ac8e8e9bf3248438d801b005a00a40118df912c61c744b3869f049a0e0c49e871305ae144c81c84fb219540e64b188b31242006c016895b0d3205c434290389bf322cc49083a3003600b4874895b02e205944a482d7127a0d6c1bd839a929338346f4820b1bf110464a889490756257a073c0e70822116a89bd0ed0c3617fc3884f7f878614ec27a83ab02c23474074880d100a3dfa7f1c4eb0a993e9e29a8fe3096933ae23d8fa699cb14fc25d432387123f52190c3230a120c82176c0510b6e0bb2660ccc119d612bc6724ee38aae155477151358aae156c082c013002a041284dc96d039e2832658c1c3038e426a413c1d7104d32be6578cb0a267174c10151318e9a1e8a665c74f0f2132de3af80e28a33146428b903c995f32bc65b8217199532be10c8caea25f2c4458f8367169144b60e68a36a257070c55751298bb2081a893c1bf155d44961fb808c99b33ec43384cc5a22e07ba658ccc51962086c66c51238ba6081a890c5d300ce081a88fc5f7044932be10e8caea23b188c60a511b8bb2080a66bc06d0401334650881c7156d33266648cd704163342669c0670409333603382009987333488d8cc30432334a88dc2130416332a666ccc519b2083c6665119821602e21bac37516ba0dbc5dc437586ea0dc45aa5117a0c202e288ac75b0171444e02e9108a2230a0404e8224839307244cf510f88664222886c5f904492d465d08b5106e62eaa885c5cd0aae15642fe8636a213171c0fe5101815218fa7dad1011f6a2b72883c1c916b2289c0e8899e8393441c0e381c912dd441e52581c5137d44060df9100a20b07345135103941e44060e18a4aa1ff2ad47dac1c7141d2d5e5ab81c315a5134604e826b1f6a0b2a188c03b03cd0c3e18884d1061d43f6280808ea1f700f41d78fa5017543e601a8f6e80e301c4036845a856b17f42ec8453056943de01d8f6ea1eb0fb47d64fb59f6a0892879c7e30ea143c604c8267044941ee1c0907aa1df18ac380494d8c4e11bc224494b929a252c017501b8b2242dc80d8636a17f011409690be990311dc237847d190143b62fe861aa1d704d424e50e989f6151c34a8738a1cf0fc42d8804b077d403e276900ea1cb16b42da86c089e313c4235854c9fa71b247e950e388de188c26186fd098a13342a68ff10889130e43888730fba1bec22284c30a993fae31188590d363faa870c4f108fa05d286fc22f014e098a1dec04b0b620fc41de50dd9596434e0e68a389a2b0b341cd4d0b8a8e15242d345bb8b6e16ec35c4d099a160864109821d1a11342e685821b041e3452685d0d31a15436e10782131cb13b8e21984989db33b8c18f83191db13b8e799831d1dc543661548202a1af2b940e789c6a1ab420453f50d3842a3932868cae5039a294a2b0c5d90ac1433e29f84f71a3143360e688cca19705ac01783a3097543260e78a12a18f14b42a650c5870a0392861c52d08ee1532860c051217f028c06750bd8cfa12e285dc053098142e60298057097542de2c585910c7540362038623084a403437e50b38e7242cc39f467785d219e433b8712a16b1cfc39c8153216701540b550b18a2614541a150af8456096a856c4e50302116c208802ea1570dc47dd50a9809a014425d4fbb8c560f0c2038fbb0e0903960c880e49f673ecc0da4fe586863f9419e40e581ca10160c881bb0372060420247eb8fd61c5a853c0a301fd18be3c287130c5e1c52852c58105d1428e2378174a1430df41cd509f832a06e284ec1c71571426e0e4896a832306440bf81b6a1331c6c1cd509785ea0c4a84ad015075d424e0bf87b4a123152430c86f4a11f2a0416b8a8ea11b1b5c2718712a117348414987d0a113114c24c5087808a033a842c4070891420e1758340a103072c0e689e4a0ff073453e4fb982ce38c27d9c1811f65216623a8407078621627bfc475080e3dfc7dc507d86fa0d641cd507b81da06e2833c54120cd12ce23a84b2a0e71cb483947db8d961f6a83cc17b02f22aea83bc627183941d61c080ed037541ce7ee8d1920e3135c26c878ca0df0e6c1c1863a9fbb145428983851fba41b61c28712a0d706fc5ca506989fa124c2b547db8de60e3c3ed5067892215a2832c6c70c221ba2831c0fb03711e0e3c181aea01f14cc1d5900e9037206c43247bf896a1efc18250619f521d5a82fc7bf0661417626c8d18a0b718947b24025802a00940b850598a66)) (q (ReplayFast.packedGroup 6 0x360c1058d8c85e70bcc6af81a51bd50bce17981a51c1e082c6fd42f39ac6082c6b042f185e60bf417c82ff05e2388a17ac1a1034635d2179c2f505e639dc17d8e6285e70bcc1808e6685eb37a46f582f51be50be617e8e1d05f238c217ec30305fa0bdc79051d7803a00540444e6d9cda00fc0218e289cdb37ac0208e6c83db16a4181803f03d9332e01b8ccb0101475604e867101c61d943d3506383fa00241124fdfa18242fc1fe48598702418a265c7f710da1c120cfc611080e14f431186c50aa20f0c42c8fdf100e132c3fd842b0fee10940cf86e8a1b3123486c47df88d21f7a8e9c20d042e3a6a76dd1cd1db61272798c9ed1e6227728e8d1d123a637d41798e68a3a70bf41788e24a3a339e471982f71e45473e69e83d91e810f2e1e58400a39b140427f849ca39700548e54fb98d0a3ee28e5c0a9232547260be883896ab070c5aa4ccb9996003a075c48b01d5471e8aa82030ba632ba8e2c6251d71470e7d781f30b6610028e0c0a9045d46fe7e7825ea37b350c1ca8f38a37707dc75d4f6181de2bfa73ec8650df63f8a3c6c72b0d3e1e326a1cf091d76084c108820b1ec2350c73e91b9809246de2d981f2a36b07dc5d851b38cea0ba28d8c18f02fa0d940d7519180b600cc0848080837b02ac0de445d83ba46440f94449900a170422444598e5a433a147c1f7051d0f3e22c845d079e03f28d7d13b0d3146b610c90f6a357017c13881fca353019c04751a78d360c5242ac48310a91bbe2a386cb0ddd402e8058a9e8897129425486988893112c22484cd1fa1436607790d90a22145422d84e503693ae61b881f71d713a6617e82ff05e237dc74c90491d19469600b801305d6162410351a387b20eba8d0c09d0441467e199863ea33b151c34a8794a33713fc3948d188bd717ac2f48784a09713b48255147825a451a337c4710cdd41662369058a1c31c848704fbb88ca3eea855c69b215542b60bf90aca00f154480345799a0215e27bfc4691efd466633a8698a32f1c8455951958bb218ea8c9c25f1f9e09628c8c01b0b312f164de80771789463e11582cf04bd463636286e8895712ac25482ea81cf122c0735025894e40925afc55716bd462e1638ceaa313103c2418ffe8f7316647c887b8a30f187415e50af859e42ba8c2c3cd09d1431e29690c6a307058425a5181803200ac0b5517f8b6e169a8bec0cb1fcd3ef67de81f8a2df1524065861922dd45ce1679172a2f70b3c0a041a78cfa069a8bcc211222545de5838165169134060f181e106792ebe289871286df05f41b78bae8ee7061c3b98d1286d311b41e180dd06d10de629a83788f0734047ed436986d2189c3c151638a6a458a21cc48f076a10e27d3c60d1f4d45d60bc817d150145ce1158258a2e32d1c59783ab16713e0e2888f82a2df103c243843c9a13167c0f74741883e342437240f788ca03da06cc0d90e8145b67e091088acb12142b2516b8f7a0c128b4c5b70771459e1e4848b2291182e27e84890ac5104e30584129e773cec20e8d9e834f13dc0d3474588f60b1c3a24fa389ee42a47d151658eaa1d2a684c3a90cfa34228b1c16506f1458620388d8801b209c02e800c8e331a9438c4f8589163e1237fc46901ba1bfa8afc407100a1fb4264c4c9196945760278fd493f340044fc515b800a081a2c3c57d0b0d38fe70c8e450cb638fa18dc1df0635406e2c583a50b220e9c80d5159949201e44be45bf80ae16fa8abc05303e5076e0ec81db06554556100820300de00127d1c4f7034e3e8c672442783ba078412c44238846140c2134f9d87d63e728a9c2372161161e2c3861aa2a3018c044500b955a0eac54b458f8b02163c30d45538aa6402a863c40708ce18ac829c4c30e053ff60fb8ebc9fdf119c86340eb81d605227eac5bd03e53cd611582ba9e4f0dfc7b84f1d86c20e6a772c37f1fa93b6e2008fef07fd039e1e480e69da3117423083c90939211e1c187788e8b189c37f87450cd91bfe31390848b27004c00a80fc8b1b211442385c10ff61bfc2828ffc863716340f0859320a50c6618c8ee51e4e0c7479a431986363b6c18c8ed086370c7c18d8f1ca29f0e9425384e8a29b0314063802ea2973bdc78084af1c1d452620183fd0b62169a8a3c063008a02324ffc47b08ee11a44ff48dd90da20cc19248d9893e14cc3fb48cb91b2237401743dd919a232c01742e185c20f723efc6230e061f7c842500b831e402a47dc8fb11fa00ba82ec1b90376145482e514589163f2a871c16501d14366246856509aa136422d85230369412e299904aa11b1c8487150658a7241923edc7270fb50b8e27682e29fdb1c747f640e989da03a242fc69b10bd40fe1c5908ca01b0d6481f45dd8e3a1772206c3a108193f8e2958fe29fc3176486c4fdb89de3f6a007c1d5001d339627b8ce48e5f150c397446b894a3f8222ac46b07861112055c52701561152347c4070a721a3a75fc1950ab61b442a485269cff06540da4d518e66433a693c4f309de256a1bcc68506f212d268dc4692019342627b853f0e7133f639a84ff1a32144c2b5801b0b22162c2c180231a4e41a42468d091d7e18dc68d86231cfe023c2f6820703e6354467e8215043639528a1c73509fe45062a08d189d7f162c34f872b1d7d44fe36486c5127d406e31c84609d7f406c3884e7f912a06fc45e4e518c4e) (ReplayFast.packedGroup 6 0x3f543604bfd97fa26ca928cd23249f045c67f51cb88c647c2868c0a323953efe5748aeb07562bba5feca3b03962b325d2cbfd147601dc5d24c0795e6072c5304bfd80ea01e452b4bf997e6494c6104bdfa1a22f7a5f4c1d113112f7e1c08a5f06fa0e045fd8bf317ce0e149278c208e770df41c0838521a2496439d8bf317f64944610473b8e7649641be8381070a2f7c5f48bf70d921c741978bf115ca2f6c27783e297bf436439d925906fa0e041c2836117fa2f7c38d871d20ce305c92e8c071efe303a5efcbf9180e3fcc4368f8b0e6a2f7c7ed925697bf1cd48348bde980f489c6024bf982f613d45fc8161180e305c7bf873520ce303a603c49f0aa21a6c7f9886d10de3e2c269904b07863efc6034bf9a4ba0cbc5fc903117c949761978c1ca46b0e4c8674bfd95ea2b9c38e923515c51cee92c90d107020e1439d8c21184643640ab8733182e13f427b9067180a30746078f7f15e91cee92c90d106fa0e0439d8bf324a22fea39dcbfd0e36154492c838121b2433c834906704522fd460a8c1b180630340bd869b093e13bc29983c307561cec7c58d1d15e52ff6868837d070249745fd822917f9497692c90d107020d8492e90d9065e1cd41148c1b15e641a48338c1518063dfc606525d97e648d45f35259a1a20e0452f925924b708a45305259870a0e04531837d14aa294c1b0871d14a2490450850d1a1a20df41c0838506c2496452a8a6314a2496c3909240a4b70e0450892598702073457183850702073457a838106fa434492c81cd06c248d45735259839a0e041c2872115e943461c090d0a4af433c8348c00a4ab30841148c22a14b42940f9525394be49465f3924fa0622bc2926cd0d0422393a925c4eb02e9492671981851a79491e1628e96a48b03bc3b885230371490e0f081df01da0e0416882b8863b07dc1b18ea51d163aec18e838f1d6946f61b891bc9ad706940d18d6a9b573ce40d28daaa4830634364834911b948fe2798174a47b188c4d54e6788de188c733523b86fa427a91ac69b246a1f4291cc371218d48de0ab84d90f69113e227863ca46b170c7bcc17b1ef148ce31192319356216a917c6c50a72184423d84070c4621144d58121245b1fe4212481b903641921a8c35121f148ae24491f0a45304343ef52278e6a41a27cfc53709ea3e7c68e4fbb8d360dc47dd42e189da0eac23283c305c148961fb849c85271a6c3648d2105261c12420c17d1081488e0bd883aa0c700dc831514f804600b40c1914ea0bf1a1482f501f8d3e37a480f8712a443144c8cd521f9d1e373413e8ec6a43b156488d9155243714747fa520f83ee483a908c1f724214866159911aa42f0e443bc49eb80aa0eea1a0c6d106fa06541ad834306821ed41cd8f9b13d534460c882e71d3d210616b818f0696210241fc83f061d1a96101911b0d4a344290ac1bb0372139c292906ca427080c66b82010b16004c202521185ae483e1b18e9ea41b072c4be520b838225f2904c17720e909461288186909f0b5c42752078c5647da82fc16520be3f6a902c3eb0bd93e762188f9ca40716c47f34823853a208a032c065011148060259012a3ff1b0434e82eaa3fb19f485a50278cfa13ec39f4fff89fa12248138ffea3f716ac1d89015a02a003a8fbd1f7209542ee02b90baa09f072c5384e679cce3f8a7e8c52b209d3116295852f188913c63648c3288ab13c4315882d100a17047e88454a3f3152430c835c9a3b058468e51f7901a201407b51f581da03948548853028147ce0ca8526a30714dc8c1408b808a022c00e80cea3e313fc39a856a8efb1df40d451ef867a0d0c0cbc1970fb147b62d886c0a3d718ec8f4c57d0b9a1a643604f218a5a119c79051e786d618ac36487048807140420151e588a618f28f1c5bd22ad47864e1871d0e42270411489be975f1a7c5d7919aa3bf26cc5d381cf1599468e390871d17a9418e2ce91a289c3065436b838b0685136e2e385f904fe418a26acfc7107a1e042ba824a87d3138426a84e509b641541f485ec8e33080c88d8718a3bb16b430d51db89fe15aa8eccf591dc209fc75a4cb38e3e2672153c4ab196619e4293406d80da0a9c10040a5814a033a8accfa5018144461ec90fa998b025c0858cc49ee7107487d4cc58b4a33126f5c31f04f60c245f445cf8e6a3dca1dfc5cf20aa3e5427d83be99d707044e74a05a2aa3ad2501c71d183d28065b081bf14bd27ae11b83990d71278e1bf877893b7169487b48458c4611c43628ceb108a26ae40285c1196a133437e45658a8215924bec9ab12f927360238172935728044cbc9db132e13fc39a89eb049a28141148d191406144c28a834f1bd626ac1be89e312fa05bc0af89eb06b240347138371139937ae6f58996a1df0a548324deb837e25f2500ca01039a265a4f5c97d1bd6278c4be89db13d6265c0e69031140241cc50248dd85ae23743e8502f8d8e0d340c683249e130e3c1cb83951e1140061c88f389e4318ac20384c321dd39de36390010dcd27e636382d7069627e2733c44910590d76368835d0de937ae4d581bf132d1d663ac824a9bd31a7c38b4bc5854e174c7c749f79bd22f1403d807513ed37a68ac8a929ac317dc8884d5f882e0f5c1d7430187d60ee217fc4d905f10bf62fb822685f3001c103806f09d10bd600e902e85e70bcc17a81a10346)))) (q (q (q (ReplayFast.packedGroup 6 0x179c68945e3849a40e42ae8171003600b401480230bc621f445a846f11d60f741b9869b117e1b1443c48bfa27a239a45ac1c310fb21f489c88ba9157059c72448a78a8a44ea191c69f064521f60b883a70b22129c2c58ebf1a962114320887d112a073445a871f116d2256473871f11d521fe499871f126921f66a583a7094e3afc43e887f039a228243fc3a7094e3afc6a5887d1cca21fc0e6889890ff1a6c2ae85e306e218ac22a81cd114e0df4237848f1ebd21f62ae85e3003600b4014802311ce11bc47583dd11861a6c362837110f348fc44748458d3e42dc3ba44bb8a8e0e8c00d802d02d612ea40fc1cf12f9206e4b1894f1e4225a239dced91e55142e363854f080e206a208d067219e10421b4c18f06d10bbe28582ef21be0bbc39d87f3839e223a39dc1d105df142c3f982ef116e259c0e688ea85df0bbc39d88c89003006c016816b10011cee177889d0a160bbc0e6892085df142c2f183170036165401682ef02d6200440f8df91a4e1cec498895b11ca0b5c1a487bf1c3a0e3c342877912c5207e01683170b2a0bbc00d816b10021cac2c885970b16160c45088af111e0b5c0b385a11c491cee016801b02d62004285873b1bf2073401683170b2a0bbc00d80290b16160c01183dd05ae081c45e81f305a62522400c69f0e5615641d184fb0976144c836914e8fe7207c40090cd0fe5207e3f9880106ce1a6c27986c90a1605c42c885950b2e162c2c185e30b42428a400c7f30a162394498903112411fce3f988791132200483a8177111e228441c889c8fe71be40b885910b16099432087f30c56099418b8595005a162c01182ef11420814422881f1d4521160fb8894903f0b5c44e48018a16432c44947f382e2142c3f9817b219a24c23f9c01b005a00a401187f3126207341ee47f386d61a6c8f3886f0f323de441d89028e77221c380c879039a21f2341c72b1bd119be1d1801b005a00a401188f721d223ea2f1c5e311ca14f429b866e8cff0d3483245e38a5e19fa285c4ff02e2006c0168029004633f439a85e30e021cec28588f7119647c4839815708c61a0c4af85cf125a14540e5897d20d241ec4a290ab121d142e3808533093e05c467e873b080e1cd427f854f003600b4014802302ae476c28588bb11f606340b086c7103e0b740e5904b10fe124c479450b82e233f439a84ff02ae1c0439d801b0bc600b40b690730a1623ac473841502e216442c585830c6e186c3ebc6110e3a188c7b6450b89fe055c83986830a66127c20384150e6a153c2c88583031a2364285881f10da1dfc16e861b0fae25a4499862306ce1a6c38247d782c214cc2778d1d031a0d347ed81a9083a391c38e89228e77101c2f184ff0a9e22bc4478893093e14cc0c6907302ae1a0c45b88a10a160d9c3eb833f11391c06380914311511c060b88cfd0bc61c048a188d303962212380c73509fe153c00d802d0052008c0ab87a520d2253c47a894b128641cc24f84ef0786249c4a8871d0ce51a3e31183c48d071b2436389688cff14c429586288ce705ec80287d08cdf0e8c4b190e912b518a61d1801b005a00a401188cb21d2239a2fac49b0005178e1d1801b005a05ac67244d38da2132e2ad8195204905c6494891d09a6254c00d8595005a162c2c18023115605c40b284ef0996255c34c86851fb6205c3a38905040e07cc7f48e05041a37ca265c8ab0452132c4aa44d3865e255445584cb839a235223fc51d0a2e13a2211c50d0a1e4152206c6d110ba1bd2204c5430ac500063ad8765017a000406f43c789fe1ca436043c587860eac34743a18b7a46621cfc52f1cfa408a0b1c0a117bd056e0e8897c8143450c05092590e760e041c281630d92056c1cf832f0e6a173c8ed899717e23004604926315de14a4244869b0c2202dc68d8c10873f0cbc930415b870a0e0439d92590142058c1b0849f073e056c34d86c90aa21cd42e7822923b62bcc2948c03181a12240c68c150c46101c265439f893e14d41c283810e764964050816306c21c741cf8bed074249045f0439fa4b21b24050873b07020d841cf86110e3a2b944c48ae90d361cd48ed848915da21149148d1a873f1c743648551031a0d34832885b0b821fb43e88701080e2fac30e8bef0e6a3ffa0b1c55d13a649746029255181e127c39a91db0d8e14d423d861115ea12240c680b7182e153c20387ed2459028639d8381070a02844e98af50396298a050c0a10e760e0438e85e282b708a45fa40a1a46a496439d83810142271c23f822917ea173c5728541069a2fb48328611075602dc43288010845028692c87d110de21b42158f8b0ff61a6c3648551246a13b424f873b07020d84206817b09a60e7c1e383c50bea14d439a85cf23b6150423180a120ca18441d5904b069a1b9420f816302b622fc33f8683081102864e580a1074117d639d83810bc708a460389d0881b0e0492d92590fa21cec1c08971246a49641c08361014228421d0d14315d5076e01e80c0814311fc436842b0a6a21c442487dd10de1fcc41986c90aa213b424f818d069a40bc7bb81db0fee419437483270ce61a0c1d085f5014208943d187a71f4210341e286290bc619bc6895235a46a1cec1c0897d24be2972931c71d24c308a460d525f83962bba92cc37d07021cec4e48a5503962b9a128c4ed04a2412a92bd1b724a7) (ReplayFast.packedGroup 6 0x8e411f81e71c9a360474a8dc1007e0684662838f05ee06441738e8c83cf079c72983970cbe395a0f3c1fb071e064417381e705ee0c0c1cb865f1d49079e0dd84d9037214541cb8875242a079c0f681a10cbe36120f6cb0516061c7c58341e7807e3b146c48dc7034233120ebc1d3046609041ac8239047e075c0f38df683af0e3c0eb81fb035606440dc81930c7e0b9c13281ed1ac6379c70a8db31c22383401d85a50216025c02f830901be1d843b18fa91f821f840f781ff06ee0b642bb801083db07b46f8865f0b1507b610581ed1ad235946a982778612045c02f8fbd059507b6105812100760b2c3d88fa91ede276c2b681ec83f70abc88041e7848238041cb865f1c0d074e119824103a6079c0fd8e030c9238020fdc239048208cc0e981e703f6394c3248e5483f708fc0fd8d87047e09043248d8483f708cc1208359024206840fd8ec10606262c13b838502c62c1c13c862b1ec2371213bcec11d6e09dc160430385ee0c0c7508ec31ef60e3c0c841fb871e08cc1ac81910a5a0bdc17381fa8a5b068409082c1058a2b3a0fdc6491d45079e74a83971d2e191474d41d3871e079c0e9823304820d7c11f819103f63c446c98e1703420e5c78a852d05ee0c0c77887d91e2514b65828acf0dbe083c78986b51e1d0b6e18482f715ed07ee0f381d3046609041ac823f072e07ec70d86451c2907ee0c882e705b607ec17b8af7034236443228d9485b7171c0eb852d1b1e06847828eeb0be2169417b87e515f2231c3c482db0af514b618481fb9de6191477741e783a608cc12082391cba397c1cb86451cc1074e119824106b208e411f81e704e209bc13981d3071e39ea0e9c24106be08fc0d5820b071e36a471b8de31ec6048401d89db03421e3c3c887870eb6074c0618661030a18447af8d41026a266a0f3c1630322160c0f381fb1b5a390c09081a105820bdc1818f2f0fb23daa0fdc20b03f604843b489da83f7197c1cb8db083cf082c0c885c70b22079c32481ed841638d46b6812121ee0b2c2d487b11c8a3f047bd81fb061238820f3c20b007e07b40f38f6f05ee16942ca812105961ec43d78fc10eaa4424004852c8b2b366c3ec8dae8b23171c3c4878b1f8e1ebc0fd82cb024219241738d9b0612369a2c1c5830b210b06571898b01da0b022c8ce810cbe0e5c742458b872e37d22c1c6490ca60e5c741452d83423f22282cacf03ee2bda269c37d01de427a261c41d1e81108627583e285df0dec0cec2d1073505ce416854c82e31dd427387cc82db03dc40387fb0a76101c2a783ab23ee23640ce842081b7130c0b680db05de23c412688ff02e216442c586370c46450c12688ff0e6a16442c1822911fa186c3f98172899b0bac42e44c399fa036a208c5130b9d036e06d88f902db05b40b885910b16160c26184ff20e61cd40ab85cf0c6e150430d8411110a222c3eb8888882341cc20888eb039622da208c5cf0a8213fc0ab82ef02e2104449b893f09971c7491744118b2200a42c590730c6e008c91d837d082203fa261c16d01b622cc74988868823162c01182cd040e3cd20b6c0db05de05c42c8858b004605b449e819506fa093483d89671262244c32082050c563ae4483416d89fe1e940b684c30452160c2c884ff0f4a186c17781710746162c8398735128218dc4b490690822352c72886111ecd130e839895082db13fc3d2822905de05c42c8858b0df218dc0b6894f126e249c1be87350c461c746a58f6506e224320b6c2290b06164427f87a50c3605b46a5893f0c46130a0b6d1cb0452160c2c884ff0f4a186c31184cb02da130c49f44cb922a130e39a861102e71c747b6416d8452160c2c884ff0f4a186c913816d12662334492871d033d05b61d1837102da42ac36186c5099614fc1be895d07563d720b6c94706fa18447b140db8bc61c0406d816d02e6130c0ca8171080e15742c885950b2e162c2c184cd0b420df483d81b9116e245c06884f3129a3fc486144cd9a962112261c2ef12820e143958de9242a03b485b41738bc61c0406d816d099a05c417790390df2119c1d1801b0b2200b42c58623098644fc87487311272246c46881730c6e22aa17fc4e705fd133637c85e30e02036c0b68171099a1c6c2698505068221fa269c71f0e360654315907b09a5141638f85910b161c6c37c80231a96190410284d306fa0d0475c890889a70d0448a44cd88ce14b420384d3099a1a6c3119052899b13346a5890a89a70d8426684670a5a352c84f889901a213cc2a6882d0c461122266c4670c561334863836106e2427c0688449105a3fbc27988a0899b119c29684c5099a15347f88cb482db0bbc0b8893709a6352c4938845121a254431583710d3614140b6870310e61bec2a684f31151141638d871f0682253a269c46f02e105b62ae85290a0a14bc269881a81b7178c0b680db0386234a06dc5e302da0bbc33786fc81b3036c06c466f8bc609340b6866f038623aa337c17110fa44f40e188e682db157417781710746006c2c88595005a165c2c5858311ea23c42d0824d0c6e23fc43e862311fa19bc8748731112622ec0b681611c911bf60e188d0898714b420384c313561bf441684c50a991fce47a861111f91c063f9870090fb14b420386c52119178e3f985e30e011fce0e887f28bc70bbc2f188d105de178c0e688a490f3)) (q (ReplayFast.packedGroup 6 0x1b5c5778ac5070a0ba4588844185ae11023e0c72b0d3e14742898559100213ec39f87390d8242cc02a85eb092205441df85ec82b714943e0907b11fe056c0e8887a82b723fc29287c120f61b5c0ad890583a2263a0adc72b0d3e40841c18de9076e23fc29287c120f614141e886c30696056c279872322c523fe3e090730e561a7c81080db070637a428283d10da61b5c36188e116421a2c1db834b02de2d1429a868502ca3f6c277916305ba218437586570cbe0b3470c85af1c251f06395869f20420e0c6f4851311fe1f0448283b723362d12482c8ff0a26466c47047c18a0a0f447ed88170f82059434288ff1206144c8cd83311625240e36b851323362c8247fc6d711fe071c55e48ff8a0a0f441a584f30e561a7c81083831bd21b0c39191630ece0edc0e388b8876f13ec31980db0d3e1b4c29285130ab21a2c10483b70e7d1d9e0e38ac48a0b4884581872b07a21d9c55c83851bd2240c39188ff15c6446c2828eba92071b5c57c88ff15c60d8c57b48ffa4421d9c55c852511fb41ec16c4767a4421d9a47cc1c5133123de0e38ac887a323e436583d114461b5c47b86d305d21b2c36b8b23162a0b5c56f872b1bd21b2c58a86d716461494289919b16960d540e38ac90eaa41ec2b0920f15e523ee56481c5133523e636583d114460e1456481c724422d2a469cf1f1dd209b413c88d2892316c42d7873887a312440e683d109221b2c91087bf837e2e621e8c3d10f7d12461e886cb092228dc3dfc3850d0512463659221225510e60e18a3687a323dc36583d10dae2a3c21c8aaf0a4a1b0c5408a4d038628dc248836314c241ec383c1cf130112465478a81211e070c51b833f0fa61e6418781cf03ee260483d8a608873144c36186cb0c3a1c1c1e89073146e07042b490cf0ace26042318491091a2aac54a8a9d02da2a921e8c6cb0dae07341e88c7d20e606fc5be43d1839a1c1c38788f70da61b2c36b8525087248841aa81bf173241ec3aa8c1f05d231940fd856105ae0d8c7678d111e4a099c09b8eea876f15f428e851321661ce400f8151076e0f42386c1cb037e26ba21cc8f90886036c23188f7069207340af870d0e0e1b2c29085130ad22584236847108d2322c5038c990872329c29b84ef0bd6140463286c105ae19f43df4439819610e247cc1cd0e0e1b2c47c8ca10d960d540df8b9901de1d5247cc4630a2615a247bc6cb160a23dc5b7907314e6073462448f78d962c140df8a7291eb299c0e68c3091e72edc16b8bc09187230c75648f19db23c6a3bec53d031a1df47bb402d805a006c1d1816b2275239e0e68a8a91b3158475a45bd9f5e16f48d748d59d1e0a2c77f48d39baa470476648cb82ca389a463cd23042a3bea461c21b1c9d22fe7538ef50416084c1088e6b1e6646e469748b5831a142a455c16f202122a608e80c2860316c418048998d6a1bca449c1210185129e0f084a9094e180c683488b8552334a422c2131089222600e863e807300ec01c8cbc85630ac466b48878bb20acc102488584da443243fc049237d21162e291aa9047012c8bf481b859a44ca40cc27105951fce13991788fcb173425484a70b5a40723f0c11101011f5e2fe863a8f9b016c08980808f1f09c418847878afa15fc31c47759efa0d723b9c4ed10311aae31c800b0d550ce62fc827f22263edc112433786720cda3b1c033023e02021eac3d50aed0ee61dc900323d91d8614291d48b2f0f0c2cb4577808615da170c53305c10a4e1b382928eab0e1490a4745808647ea394c5a31abd03ae04280ea8d13169434443b38b560eca1e3c69f078d1c0e3948bae8e0313bc8c146fd809246a2337c2ad233d1906398919c8c57406c06d441380923f52057c0af082517c627a87728bc7153c8af459789da41622cac0d70e891646299902c8b1714d481144398a8a10e22c1c53f1f450ece02183b28af729d40b08b068aef16ac84a800e8adb019c411452d82c60e321e0c5a51edd0dde135809d223d02f601d841b021e02f21aac35503a2072c5a54355940e07344cd42db83a625ba16cc2db13ba0b644b942db85b6413c58142dba1920b660e881cd13150b064b78987138627044da89bd23c213bc81442779e163c5a120c4972282126a11fc20f04163c3211cc515207508ce53d8a1b150e422c54f41e78b4a43e20ebca4d03962b7a0d5c1ab03a70f040e581d115b906ae1aa896e807f09cc1388de4805307841ac81d303f6075c0f3803f035618fc00a8029071e10120d5c23304820d641af8239047e06ac132838103220b9c13b82c11aee35c46bd8d730612084c6bc83971afe1ad46be82fb0dbe30aa160c03903420b641608db51b6e084c17d8dbd0d6a36fa13bc2e704ee00e40d082c11b7636dc1848ad084ef35dc6b88d7304ee355216cc03903420b0457b8dbb061236da01fc1e703ae0d640e98233048208fc01f419397622b3c0e68a3c807f0e3c01f81fb03c206ac0c881b9037614540c984d90c7e0b9c13282d905b60c446c78d8b06120bdc532891915ee06140b0840519f2214c61343118416045c16587b11f523f04181cf6f0ada46aa16dcd571aba3564105830905ee2eb216cc03f03420b0416c820b02420b2c3d88fa913b60c4417b8dd685b3373c16d8dca8583042c04b805f0172037c0ffc75f0ea5079e0eb835903a607ec119824106be) (ReplayFast.packedGroup 6 0x22b41b181a713f108260c6853d0d86144c0e68319112e227c456872306c6409c4fc402d876a009c1e886d30dae1b0c343802d0412070c17481cd063228cc83f8a5d070a1c8c395844086331c8c2104209805a1a1c1da802707a2144c10481bf0632466c55443198a260c642e78a7e8633059c34286c306490826016816f0d0e0c6401383d1076a082491083291726417c5ba432982be1b5c36982e9069a063436a86cb0a4a1b0c1c2832905ae317c277916321021c6c0dc90710d3e1a0c07791ea8653387c70685bd18be2fcc7ed8269101a1f3c19445bd86c6417c60c42098dae1b4c1749221146a297c53f8aa9070a0b5c1b181671c3d00b601682090b7a1cec22c8a348e771b5c36982e90b7a08243438319004e0f441da834d031a14f439d82d706ca05f481787d50f9e11640f4885b1166297c0d787c101ba2a8c33e869f0da61b0c2898e770e361bac1ee865f0c8a18b4778473b88b229fa2dec209005a1a1c01383d1076a0d340c6853d0f8219f40e18a2d14520b5c39183631ced082601381cd004e1a1c01683d1076a1b0c28987c10cfa466c0af834d031a082416b8325122d08260df8b74805b1a1c18c802707a20ed436986cb0dae1b0c289838520e6082417481cd0d0600b43e084fb0cfa1ad42de911b0ef62edc0e5882b0e7627923bdc15f069a14f416b83050f7a21847bb86eb0cbe195c77642098e5641cc343802707a20ed41a6818d0412297c83986c3122a29fa104c3d10e461b5c36983b50d0e0ba418c86cb0a26082452982d71de61f0435a85bd14763cb410c8e6884130e1401383b50da61b2c36b85250a261564174844111421a0c3e084fb04121ad42de81cf0bb228fc4ba882b0e77214c86246878632009c1da8907070a41cc343872b0d06446c3bd81cd14a2299439d8a3c8ef72f9c6148bb10e770d8c6a14687920e41cc16c871b120e41cc1c2831907a21b4c36a86cb0a4a144c0db81b920e2139c077921d0d06036c31d80e50b9a47a442990b910561c8c5d8447f9182240c515445d94d212cc5354319872a0e4418c433191a628d218cc45d05a60c6411b872b0c1a009c1e883b5069a14f436986d70d86144c198922108fe0ba433e88b90dd61c8c42d90d50f9e1a1c19f836316c10c6616983190a260cc68cd82d886330b4c22e831907320cc423fc02707a20ed41a6818d0d861f040b78fb9241a246a198c02707a20ed41a6818d0da61b5436586d70d86144c2de922104c208bc4148605123a441c39190d50d0e0b5c41f8b6086330b4c11a8247073202c401383d1076a0d340c6853d08fe19f4910831902b206a43be877b0f7a1c8c19890d48633488401383d1076a0d3436986d70d6a0ba448e83190cae23c223fc6d30dae1f040b782e905e111761cc839508fe1b5c36982e902de41cc1c283b50daa1b2c292851320e206dc0dc84e723821c5c8f4863b01de114c16c845d0d6a1a642de90e5123a0c6432e86570e75117617886c10b66117223fc39520e60e1401383d1076a1b4c36a86cb0dae149436185130d3e1a0c1ee802d09f61f042cc862d0cfa175c174847f0b7a06e40c091c1069a14f416980ff214e1814130860d0dd621843de891d05b21c8c86a82d7066206846cb491da3a20b6245ccf3911723c8a48dca5d14fa24245244919839a247a48bcb61107e2d62485c1bf121524564848a4a920f009c28989071456070c8cd8a70920f009c0df8513120d244e1c78e1e921f242c0e6905f1726243627f8874921707348cd8b7492130b5c41f4907839a466c5b64903839a2db2477c1bf11dd0c7e71c8e0b063e388a47fc0131fad23d60df88d3838607044bf48c383862aa2460c1bf038629c245cc31f1dc120fe1b181f7107d0c961a6818d05ae0d94192916b0fa516f68f185bc90f7230c68b485582de1a64718480182fe42ca302c0150c090f7627d83dc8a0b072c4f643b5804e1b5c1da850516ca41cc47a45058a26466c01386d7076a070c61843b58a26466c1da802703860ed401386d7092306fc54643b5804e1a7c36986d50d961b5c2928513076a466c49d893d16f61cac3aa838520e21a0c5468561039627b4862907b01de18ec5e0857d0b9a1b0434c885321720b4c41543dd89221a5c36043b587a2009c1a783d10e46009c36b81cf039a28bc39586d7070a1d54341897714ee03b42b08a5514820b140fb8eb5072a3a6a0adcb65037e299a013c6d7004e285c36b86d305d20f440ad834b2442009c4468a21142a0b5c34f872b0e463c8c1da870f088228448108a1d076e11bc1cf8a1e876b0e3c341415b9426009e28283d10da61b5c0ad802712060d2c17483b50e1e1b5436b851307220e3c8cd8af116260b5c46943b58dae1b4c174850502b6009c481872b0a2637a48cd8af116260b5c88d920f15b9009e0ad872b07a21b5c292802715ce07440e3898f157a2c241c281b91bd215840778723163a2b4c23781f7058a3af409b8e9a863b07444c6402b838e2aea013c15b0e5614141e88723038e0c7401081e3004e006401588c111720f741c28440863b1414395815b07a21c8c361834b09e6458c0e3887b09f6200429786d30dae1f04174867d0d2e1b9c43286fb0f761534861846f063a2afc5618ac10bd60ed442a431d8e561b4c36a86d70a4a0e140dc8de90ac247043168aed161e0c7456c487b8da6))) (q (q (ReplayFast.packedGroup 6 0x3fb4384c24d16911be60e680c982de0e2c50f8a8b14fa03241268aac81932a2c37c88af115a225c0e7819506fa25f4072907b09a6032452e863d06e218943848e3688931d9c1c541738c4611bc22481728ecf24bc3b3889186b60df436885490e6224cc3ca47679122225c3b348919122287a496c92d126a24dc49c892e92770e1434549398e3640fc55681cd169124de38f8b47039a2aaa49ac549125a1c6c815872118f61b443ca835b06fa24ce3468578925b1c8449649318e4632aa496c92d10ed24be4738b1e925b093458f892b96f206fc5454929955a278c545438b87162a62493c36d031e1b24494419784560dec858833d0da21cc437981971f0d0e2e59a838b039a324a1c5c735071506f636b81bc871747c41c58b87153224ac604816320ba03b4493492b845232541c58b8720e6325c38e8a99125a48ec4958c6e925b0e2c5c39073192e18941328229192a1c748f2892d18de0df462a83711ec924b61c58b87045232548398c970e3a2a64495cfd310de1e6462a9223178d249e493897c92530d2c46e438b87162a62493c1cb16690e2e0df8b34837b06542ad838b1fb206f47b84925839606fc4be90d9172d1b960df8b9686eb0dd457045718d8a1a6c0be83730ae221b4437842b0f321b9484b86e88e83188c36285390c22101c4d587f910b61d0243cc4f500f621e2491c91f194a189c611491f8c4a447248ed0150765078e0f081e306f60cf233cc55b05d60b9c255867923e5246e0248fce9233013c8db49179a7a39e410d8f50922b083c75a4143809a011c0a14913829201140a349118da21e5428a834489cb11645ab82d709c9243e66b8ccd0281242e0df8adc920f3b7413c8dc884d3241c75d82691d15241e133826f1dcd240e07187650f6523f635a86b891e740c45cd48f182ca09423b9c1cd038e2ad2299c5330ee51b360df8b928d23151c36686910de523be0df8a7091db153c8b048d384e23a22461cadd149606fc5ac48c1943e2b140e38b449173225c44dcb93037e2aa244bc1cd1123070c51948838092050243bd0dd038621da440ca0115e112462488b7a90ef071c51248758396282242ac1cd145d10160b3815f151503ce079840490a7072c4da483f97ca2b8c0b08a50905302b40da47eb82ce057c55643358bfa0cd23ecc7d917ba0d9c5ed47d986d60dc461247d582c2299a3e0c04702d51e363908af08efb101c2c8477b837e2d6a3b6ca6116c606fc579473d80c6475c07f473b8e46465a39cc71d0b791c260d08da8873f1c8c1cf46e18c4a0a4a36acadf0e3a2b82361c5890e790b0619e86e10685075e2408477137503e65a98a3d037e2b3a07ac2cd05a60e541cc839103ae03d438185cf01f20b0428a81b7030241740c8851309fe476c858885d0af20ed43ec91ff0b02162424485ec86eb2d740df8a4e85830b045d08ba306ce2eaa160c2c106d60d8c5dc42c1976a0dc45e141d787220e641ca82cd05a60dd407a90cf20e641748ed822923ca05bc5fe82c103ae1b0c38e8ae10396293a361cf391c763d940d1862515c103d61ba839107320e5416682d301ea1a2e34f80270e2503d607a862f83a6478207ad1df03a603d416d437586ea0b4c31746878e462f621bac2d306e918ce1ba862f8c66289a1bac3750c6625ba1bac1c50c5d03e61ba8b5081eb064444088831386261c4db862506e207346d58f651e7226fc31e81a320ba03d407c876d1c7518ce31981c5037e261a319c99f03962ad2317c1c1141d17d62a284fb0e7116f63e885af869a43ba2c2c71d096514967da8b59220a2ad228ec85b0dd513965aa8ad089bb13fc2b2445991e62ec20dec4dd03790f46157806308a604d41da43b78b4600f41d743b5815203fa19cc59f04363dba192ca110c4e287218fc05d041a0202006c21504fe003218cc099041a0ce211fc5590aae18f2104c68d0cf507c630c8822801b00cc00641b3825e429a0d5c5451a9901ae03581b2834f14041fe40cd81b618ec3178636805b42fc69e4027805a0e0c2928319037200b41c181a70e561a7c81080db04120f4401383b5064a488434183b702de0c64292907b0dae1b4c174878d09b24394319851d0ab20bfc0bf84e5054607ec07981f104ba0144066804509320ff44fa85f513ee1a140b3831f1bfe37b40d585af047d0c660168383034e1cac34f90210d060edc0b79221064a009c1e883b50e560d3436986d70a260ba422c831905ae389470f8e1d06ca243c3918a3486331b0c289890b14fa0c6453f445982be059c194c8c314650c96289919b004e00b429288fd08fd082636986d50d161faa0d3c1a71136082401341a7805a009c29281a7039a070c448907b039e21da0d3c513034e466c45841a787a20ed48c08027034e144c27d873f0cfa1cac36186b51a32057c0f1834d125e0b5c3bd83951c39069e289919b125e22c482f8958805b00b401381a71136082648c889b20e623ba0d3c02d230207842c281e3004e0f441da834d0da61b2c10481a7095a1a140b3869910aa0e3c18f41a7869a069c38d832511621164456432583c6057c19283291256433c497432985ae0d8c4898e1c864b24440df907311d9069e0f1818d0a7a144c0d3815f06520b5c1928e250e5a2442194c1dd03c624ac497872d09ee21d48e8432585ae0d8c71287091c3d069e44b889f1162) (ReplayFast.packedGroup 6 0x2d2438e819f01561cd4064838b01ee25f4055804120e62d2438e80fb245e2cf20cfc0f7015601048398b4901920e2c86c907b167a1454588912f1f323fac5954041815608a407b8ac50082252206cc5210a464032020c0f700822c7c56280f7168e03dc055824d169203241c5819f15de177443887dd0dfe03620cfc4c90155010607b8ac5129202ac07b8ac5244e03dc5958b470156010406cc50b167901061e180c90716101c23a80f7143e13d4308818f0d8e14e40bc88db11ae2b6c03d88790bce1fbc2f882df100a154c2f18041075a111c25084a30c3e188406c40f781920e2c30e897d016e02ac07b819f246e0654839853b08f61b945558329155a29f430886c50d36346c550885914ba0b1c31283710b1a19b2372c61d241910460ca84112019187607b80ab033e1cd41be880b09b248ec2b5813720f9067e055822901ee02ac064819f1466482c51984c90c3a2972194caab049a0ca230ec38b1556093455685dd10e21f7437f8aa10a1712348f844c985a20dec1ac873507350f1e244856a833f48340cf80ab037e489c5c0419f81ee067c0df8b950e3a09345cb419f81561cd405580f701920e2c12681bf172a2e5c0b88b8d091a476a0b8c469033d03ee1c080fb20b903de0b880f686d321b443887f70fba13220b8c229015503de055850b02e203dc5558c7920e624d438d80c90716173c28a920d18c241cc65590d920d241ec64e8c871f76306a07bc0ab02e2142c064838b20e60ca407b871d18f50ca638e8aac81ef483436390730b9e145438d90d920d241ec4a1871d18c6322460e83630c4e03dc4038833067e311a0b8c94b0a161c7449581710a1624f438d80ab20d2476c246832914662ab45498aa10e060e0c53e836914b90ca638d91db091a1b1c1a680c907160ca437284070e36476c23185cf0a2614ec7fa861d0bc61fe442d86110e060e0c2e785130e363fd48ed848d08c641a429d86eb084a19f405883c7071e0e4411186f71f26097a285c0ab0a1641cc064838b10fa2a2c5558aad0b7a29f243ec0ab0a1641cc064838b0e6a173c28a887d18f2318465587d110e21f74906907319564364834907b123e327407b8c8690fb173c28a91f108c60e2c43e920d0b9e14548f884630e6a41cc86c906920f62244639819f18d122461a685bd20ca0a54456487da0e614ec63d818d069a1b1c49290650396327c42d897d0bc641ec83b450b8a162a2c5558a330d8e0d34064838b20ca216c3e78a7d06ca0cfc537450ba0d6483405584ff0e6a05c4064838b0a76476c24681bf16f22dcc5c6834d0c2216f42858b9719ea207e34f8709a1ca44da194c1bf171905c60c5818d16f102ae44880ab168a0ca44f18b490e4202ac448832913c62d2450f8b45103e05c2194c0ab168a22445a383290e3e1c2240fcb110d360df40ca80c90716074484f897d20f603bc577923916790ca60558b47143e2d1427980c907162244861882d0b8205c40ca8b11049a2d2443e885f167a21645774171918202ae44880ab02e22aa449989e3125905c6055871b11220ca41a0817086530ca412689308653253c65340ab8156224418b881f12522aa4064838b065222bc53e4329903e0ca244dc69b2471225e7688498903f224405581710d9b1cc41a04171912e1b32055c0c91122152c45c889b15522aac40f837d032a156c1c5909f036e134c26f8aa110fa2ab436b80ab02e122be34d88af14ba48e455081cf09a625f2457c19520f6207a44dc1cd11222aa46538c5f113630641268ca906e21a6c4a08faa9137224445c8aa9032a41ec906489191222d1445788e7168e226c81587211691239e45788910e462d12457c891168a287c2798b1f01920e2c44d8b11218624fc41690351691226e46088919122239c448889b115e24bc44b902b125924be497893f112d22be4488897127e22ba44dc1cd11232aa463b8891129a226a49dc5110a421bca448cc771552317c448871b037e2e4c6219031127632a2448cc5f194e2aa4064838b0b7a251c65440c9a2860322050c0a120b90326448871b082a03245a28aa9128a254465381bf06822e4a4a8c41501922514448894f849a1c746544945882a03245548b45128a329c3668c77129b40ac62f8ca92062310a4a2c41501922d14448871b0e3a25146544943993a1c7464f4891a28622424a0c86f0f32488c5e84891882a03245548b45128631dc4a0837d18be05bc621815f06b209344488ca9194e0d3c7138371039630646a5897c928310540648940927b24f44be494b972a06fc555493d927a072c5194943a286250a4a4c93d12f9250e20a80c915522d144a189478e5625160df893b1725250e6218aa9195240cc62f494195521b345a2493d838a070450f436982fa0da2456cc631fa62fc2064c0c9115a1574460893d127f0e143b3493d943e2d243908b1120662c0249cc3830ecd24de1c0839a926b1b243638caa92671c8c55548ad819224d4499872b115924d64578933926607343918aab2056225a499c1cd125924c63908930925b1c8455648af915e24b2497caab0e3e2ab2496c1cd155922b645688af839a29f48458a6e915b073444b893b15591d9e395868a8df31c8442f444988c2036a064c449071624b406486f9168e2c7c29784f30aba23040e8819506fa25f40dc84d301a22cf4237854d105a)) (q (ReplayFast.packedGroup 6 0x9c413382731bc23b840fd8f5880531fdc16986c50dde010427d84a50ab6057c1cb838f03220b9c014816b009a011c0a080ed096645541348f291a861162134c36b06e2313a014c4fb094a386c266855b096645540148268899b41ec28a8447074644ea036c19506fa0d6427d909f21260b04115806d0a3205ac02a8053009a16d42b98263216617d42c784cc8b6b0b4c07a839913ca46f44e7451989f638cc7138dfb07321ac435d8e0f097e38ac1378faf21b62e9a259cbf917f512ae0e58a0905a612ac63f86c70dde010427d84b318ce1b1c0c6890917ad12ce4b38163184241ec28a844689570b4c4b3896506b2352c26987b5212630846518181229a18f4487880b0c4e3ac21bcc2d320f90c1e27f8735060e0de45b78b710d8a072c4d1832f20d21e94259804087c701040b781611c650de6183873509fe0de40e589af065e41a43d291f100822e0c5c4848d1efe2e3a1bcc30706f21b1437788d686f31cd419780410f861bbc1ac86c716fd0c1e39a9143065e01040b781611c66072c1838379189a277c615835921b21ddc61943798e6a38cc2e7851506f20f8c86c907b0c7a3924312862317c50f8e8a189d513b20d642de89d686f30cbc020849f0b9e14a48a18c3d13c20d6486c8c35116a3102183c735065e01040b081cb1c66173c28a837906b20f8c18390d920f618f44918e4887c70cbc02091430e6a326c1daca0b21b241a46528f7f19190de639a832f008205840e58e3309de173c28a902906f21b1c1d090d920f618f4724835911590e861ac89f0870f08ac1da430793ce422c4f742a788d21d02002c005045208ca147c2c5051d08ce538873106be1f0c32085ae800b08cc18380050b5d078e36383e2800b08cc1838a3504560dec1ac833d095642c428c81e301b20b340ca83870cf20a9c4598aaf14e21b6c36c817f000a01047dc83a10d3216d412d400589f642d434b87b90f2e001427485d71e6916563588e32860f200416685950702064439a9143065e0b9c07d804102de22bc41486c5060e29945338a6b14da063437f87d0860f1a140b388071c96386c43086b50f7a39041838219147e422c52048af82de2a0c5488a750fd60b5c7124829951e2a048458a72900f14f4018480184560dec1ac90b10b9d162e84986788acb40a42c584c51052216a119c2330aca16be5588a7f11722a322b2c23306b222cc5588a7f155e29c44588a3514be1a6c29e86c50ab60df40ca83711f56337c436842b00621ba433e8685008213ec31286111e6e2a6c31e87870a8a200445742338aca08ca2caca2d147228ac8458a2e8467236c2ca8a7714a6299454091431fa616bc119459591b647c48a1832f008216545338a730b7a29aa2cad08b100e08cc5478a550926122430889770b2a2a22403d08b151e201c54248db9566298c5418a9114ea14f40c6836313f21a1446bc32f008122ae8dc8d3c8acb0d642b28a2b0e6a0cbc3e1c8ab008115961ac837d032a48ec3da909305821594169861f8e6a42822b2c18109b20ed42b287c323e21cd419791e51eb201040b78e330c4a187a3e1cab314c6260c54f82c70e6a184405b8da51e06093c7aa462b9eb2181646c8de083eb07d4687458381b603bc315453b9a4604246e645378a6e14ec1c544f789ee14fc85480cf0c0a160a1b2c3650f851196364846491ab04dc84444df8b62481217fc4df05fd0ce601a8338876f10741db42098d3a0822394c0370e5123062cf91ac909f01447ce4841854604dc428483f86ca213a1dfc57d077d1f0e363884088cb0d9c46e416d88ca05b205ec09701791c960ef92128ddf13bc8b141718e3a05c22ccc7c3234d111e076883f23e9097685490b904b90f762038446862b1a6c36487c30f9e170418a832707ba1c12224c3a5074e11221eec1f5043e461a196c0ef1cfe244c856400180021e9a111d0e9074612f434a854709f61a7c3bc8ff70d961c9437783dd0d821bcc2fe8223065a08248c08598865b0cb4049444788ca111a45cd08b14e11c0e3818c7c915f2d7c36d8f910f2e4612456cbff0c4e31d2448cc0d18b207dc5e5487d9816315c0fb8bc890f3116c06d48598d9e12f434a84fb094a42cc8c081511a5a1e5c82a86c0907f077c0f082b8905317047d5480b98ce2f5c0fb8c20900f13b4814461f895a187a3fbc9dd13ca422c4f647df9f06182a3c2c63d1e6d0e1e0ca8387207915ee0b3857a8eef1b240c687d1211621b461d88ed187d12ce5b484b316cd1c0e8458c488dff23b443646e58b6217b2171cb8916b60b8c5c1466d97162d741718b848c4316b43db42e38bce0b8a074c3c308ca03a230fc167107d18766e687771d8d17c646a8dcc8bc70684707458d8c7e07ec414450b84b613d648c825e8993096c8ae825e8947197477c44a182ce165a236c1f71bed10463c28ff4860b059c3428304875b147c0da43699d5a195c7574329a36a30a216fc5010d81067e236887881ef101c234853b0c4a15440c68fd30d920da2064c20b1cdd02ae3088570808303dc055804104522d1a020c0f7015601048398b4901920e2c38e819f24760344588869b06522bbc312885f06e221c43ef8849167a436416f432981560104208819f81ee02ac020907316921c74064838b163e067c5778fd310da10ac832834b16010b7e8c5897c833f03dc055804120e6) (ReplayFast.packedGroup 6 0x76c69e8785048e39e427e8ee11eaa0c5c6778cf3037a158c132881d0f463ea40f38917041a0f9c75a85d305fe1e9635684e88f0b3b847aa83171b4a026401982fd0f4e182e3ad811b0171076e1e98103062e076c180c04523ae033a0edcee11eaa3694130809905fa1e8c3f483b71e8216fc87a884280f303fc081831703b636940458d3d00f2182a116c6ad05f101e67aa8079072242c20edcee11eaa02c404c826105fa3eb43d38f410eb610740ed40ff9eaa040c1158231045a08d473c8da5060203fc69e87031e9212240d790730ad103fe07f8f4107da0ef47a487778cb23d4207fc3d3007610741db87e30eba030404b8de100c648ac07f4301846a369408182311eaa024469e87031e92182c20e8f4100f214fc1808741922e03d203cc35d0c22266c56f8079165d182e4c98ad700f22c9a2bfc8430afe3d220dec1030c1606bc0de85688e07106c38147339e82107408d89928e13025c08480b88e07047c4c946db91b23d622e5cfad1e8101862e5806103f915fe20d84190afd1b662298ffa8d2f433c6f086d9132625ac4c8897d07563d047e186da822f045c6f0462b808a454211cc889110d040e081862b04724364839819d0ad108e634b82388dff11ec23a8990878f13f41e346db93d6492236cc111021634f435ec08b1b4908e6839856904723c0c1cd8163058e19e616289868ad318f47ac845d0c4618945764239a0e60e4479c905d19ae3ad433c856b047215a233cc48908a602447ac8d3d0a320a245d2462b820619e4315819d87020672315caf116422c4c1b1862a8d633c0c1dc83268cf3040c33c86978702345233ccb37133211ec7a48b2102062bc433c90891eb218945a683851e720d8c589467995e22c843aa8b4d06d618aa0c5c63d1eb219e4312818a8cf3328c3138c2088e312647a489ff08e116be63f8c6706c63082016c125023204ac01641af8b5e06ba315cf3916262bc456e81f71d6a486466b88351eb237841428ee08b6b084c10582111ea222ac73c45af820237842d7899501ba26222d7c0d301aa2bb22cac383073506be55b8ac3130a04040d744c595822afc1d58ac4835f035c6f04103820608a40d7445d95ea189c5a141af835e28845a68b21162640cc58143e38ada3ad20d7c103045206ba1dcc26704d609b431541af8206211c578877907223c0c1628adc82f316fc7a0803d083a0f8c7aa410388ba040c2da8ac6820711741dc8b4b166e2c84510818f0d8e41940e2817910b6266408187cf05a63c0c1cd8361070606bc193826b15e10ee68678679098a41a434f84ff0b2a0ee47aa8f410c2245c2262c4c50b5d19e62558ad705a63c0c1cd82c507062baa2dec69f239a1c22238c9fb0932323c2388f488b6b2b0456486110b5f16547aa449793ea125c7a445958d3e13fc384457f9eaa45a47a044cd8a72463222ec45d099a41a41698f030afe3d542c385951eb21bdc2fe8f510c6e199c2468f488b2b193c3718f508aff0b4c78190690a7b196c32486611ea23d647a485cd0bda12342bf8636899b11742628f55219e133478184b3008214f408b8121024e00b66f0802d1b4914f64b5898f0d8e1bbc4c544cd8b0e093c12482cd0d563d642668519038a2b2c3128ab68a3326743128988899b28443128a24898b12ac30884b393362b240e28a228957286c56081c5132511765a58b3716422d34563906510b617044078b1288b32d2c3088b3687c708f42dc8ee121da02647ac80b906633ec4442423384660cc21b7c6c50ddd08ce0df84588317188c6094093945640a451b406d82ae2aca002c005037e024c03685ae82d3189479b409380da29c4002806d15620d640c5823314fe2abc0be83730d3614f4407857111ea21b443788730c1a0b4c0b4842b0f3207a440381af012603440d480b1231e051c52f80dd154618442438a9a85f70b1477a42e18d36217c2e1836e81270bec189406d845200140368735065e024c53987c306b220a2049c0410e6a070404980410f8640a43428359098a13b44348a8520d225da049c6c50e6a13fc4b987a520d21172036ca75000a1cd427f8ab30382260c19787a520d201040b787eb20161a1472590031c7900a62f3868505c100160028029012601b45b6835f0ab6248439883e30a8e43a434a85bb10b21bca22cc1cb135901b6002806d00510c1e16286271dfd01b61af815f0e621f0c719864121d21a5403641f59dc209ac6f040938e660d7c6a883e280db024c02a85bb03e61e7a014c005060e00a46248b6d18962ec4614817b0d3607d422c84ab18620b641b387d105a601b445f44ab985205ec0fa8bb1032a0b64169907b0e4a2f9c1b888be88b30d840b18ff30b86488a0fac69b17620d641cb8395071e30c41b387d11a8601b60fa886e805300141838029173232b42ad8c650e060d641be819500da09a61159093058101b65ea8c65183e0dc40fb8cdf1e723a9c35e9154805300140af830700522e6c36286ef0082129427d81cb135a0b4c5ba8b5902f6422c5bd835900da09a411590b1067a42d4824859484d32d645ba8b6106e233848aa88be80db0d841bd8ff316c2011e4378799107500a625586c50dde01040af81cb00da1b14377804109f612943fb82d30052011c0c885732166145483d81b9096603bc13486250f09011e2ad816307020e4c8aa8f031d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x106c23e89f281e3082c7a880dda2423ad2042c5b71fcd01e61ed83d71ea2480c7a0402f81e23c0c06e811711c22cdc4728079020605e40978f490cc2199c234865503163d547a88b3f1eb2021404385ad0b9a039c876802f1f223df41728208825f3c0c2458131028a04bc6f0418b9a7a045c0788f0301ba19847aa8255068905e608b80f11e06037459b807902062cb423a8f49026212546f081f5025f352456381ad06f63ce2078c0dd00f204f47a4812f022e2cdc23a8469165a2cfc8a285110a42093c08b8f550dea116206ec11700f2040c0bc80dd010e03c47818add058a2bc4115919281e303746d28117166e01e409f8f4908323d041de8f5102f206f47aa85b7035e040c3268f590c8243b206ec0dd1e06369469e803302f2045c03c8107020603c42458221028b2cfc578818b0c4e3d641dc8ee51dc217547c940f1822e03747818da5166e01e40818f49028a106c20c866708d219547aa8f411ea22cfc7ac85b701e243b44f1833481bb05e408b807902060b3c2458137167e378406e8d49158e06b479c832305422d343118f5881bb2cfc578818b01ba40fc56342cf822e2cdc6d28f4908363d5420c8f4102f201e40818d3d0066041c6778cf30442092456e8e79122e08341f78a04844f106c20c8f5524023d020bcc179022e2cb46d28b3700f2041c08184751e9204fc09a84951e06378429f81f595e209ac13c8ee105d63d620bcc1171a7a2cb456e807b1441045e03c906902f201e408b8da50276476a08bc179022e3c0c03c8107020607d424681350a7e37848678fc31e823efc113847082f301e48348d3d02f2369403c81171e0607d48678ff91e8204c46f0848d02060c5c1138ee104d641047df87a31a963ea426281ad059e3d5412a8e79042e3a1a167cfbf02063ce41c481171e0614f403c4227820608ac7df827104f23ad47ba8f5883eb3d2433386550cc23d447ac8f550b5a17f4397861a82f334f401981171e0601e40838103062e05e4770809901721d4c41e83b9104905e60818d3d006601e40838221022e3c0c8678179053e08f48b48e791e82085c00787910eb602e40048ccb075601020bccaeb058a2b5a08bc079022e04fc8ed411780f241a469e807902060c5c08b8da5027a04bc0638235049e433c7a48de107763b847aa8f41013a1ca43f382fc822f01e41678d3d02060c5c0198117091a04dc6f080970e121d4c41e81791dc24684338822704fa3d642f791951d6905e669e80330e121d5c7d48cef19e608dc1188f551cf216947b7820d1d6a13fc8aa41178afe2c9c50d807b15ad01e603c8f0302f226640fa8da5022e07d46d280791e0605e44cc8d3d0226378405180cf009e0d1673c821715b907d603c8f0302f204844cc41af837a10647aa88231e8105e6261899308f601e47818103062e159c0fa83451dc205e46d290bf04aa378473c904104d61e8c4c48fa90ac60fb41fb8f410a323d420bcc34508f6130c081899303ea13f403c8f03016209640bc84890a7e06bc270856882f3210c2048178868b130c08180791e0608ac1a241f5932601e47818103092e1bfc7a481f50d7a14fe11580b10442096401e90f51e81146610c800e898701e4781847b0986369408bd0bf022d130e03c81211e0511ee69e847b1b4a14641e980791e06040c18b84c3132614fc132822b1dc2159c12a8e79042e00d42c78de121823d040078ccb0f12002441e8b9e8b1f1f3489890408acf3d54308899b0a860d722b1c4fd1e92158c2348511216226541e490508a7f34f42618079068a3c0a28cc69700f23c0c05180cf009e39e410b80fe898701e40938f0288f701e47818d3d023a040c0198221068b19e44c44221862e09941158ee1013208847d880b883eb26241a2845305d607d2238c26b1dc10d167ac8f270a310bae2298de104e209d475a8f390bb20dfc005429f81623d54131841d0b950a660858de083b3048c4c941bd883610747a480b587da3d02059d1331d6901e6081831719de01e446f8b3711c62664238847b1e9212741e98add037a0fb41fb83f51e823d442ce85e503b208dc12782491dc2369473c80b3016a083c75a856d1eb217e411387a31f521fa47d08d0907621a042568f5b0d5220447cd816f23a1076656e8b371eaa116420e86430d7236947ac915d0ada245473c41bd95ba2cdc23d8f491a7a06f412782491b4a39e448b8109041a37843078eb4837b2b7459b81031eaa116435c835d0a8e06f40ec8da5048e1ad448b41d99eaa02c420e82610b7e3d020dec231046a245c6d283eb098501e6081831700f208dc12782491dc2369473c81d9013200ec3fb81bd1a7a159c28985150a8614fc85883450b1e208c3f58299053e3d041328eb51bc20e74110805f0f4600440a682ea8acf159c3fb41bd8fee01e41248e79049e369411b8ee1020606f485887eb05420a643dc41bd8fee13f403c824f1b4a092473c803b046e3b8404c8103062e06f42b1826504421e8c3d38fa90eb60ce43848f511bc20fac3078f411d6a083400747f780f209240488d3d0f0a03fa3dccf5906323ad23c2cd3d1cf2245c10681db8b5a1edc75a40ff930e283c03b8ad480f3040c18b8f5501fe3b8403c81db1a7a1e141238e790f7242c43f5826505420a6440e8f591d6a1e8c02e820d22d91fae1be83c7035d1ee608180ff00f2) (q (ReplayFast.packedGroup 6 0x18c14c40b3805e15740d780b30a7a3d440278da51eaa040c1e981bd07da125c7a04103827e0242059c1af009e36947aa8d3d0166040c08381371bc2025c08b8f51028a07d208bc04f1b4a06bc08181371bc2025c0838f55022e0f4c1f58f410b463dca08bc1af020604dc6f080b3009e36947aa802f0aba3eb424a8f410886107408b429b87d63eb2081c0b3009e369469e8f55020637840848993083a07d67d78f4083af0a6c66b41039eaa040c7a881af005e15741f941039a7a013c6d28f55005e040c1f587328167013c6d28d3d006606bc7aa802f0aba39e40eb8103092a041c09b84431bc2016c04b87090eae1d4c7d4875f13b6038c48b820d04ca02ca0ebc1af009e36947aa83d308e20b3c7a041af9eaa3c0c1f781d7009e36947aa8f03035e34f409a8de103ea43d47a0803d07fe0d5c3ab8fc10c923d641048f51108a1bf475a41f5809e098a0d7c46303ae041c0278da51eaa3c0c13181f507a60c8c0d741f5809e36947aa81f50b95075e781804f1b4a3d540eb8f49005a106c4c941d783ae34f4781804f1b4a3d54017855d04c643d47a083ff0939075e0278da51eaa3c0c08e870313263d2420e829f035f3d041f58518809f3d54017804f035e04f409c8f49048e0f920d7c04f1eaa00bc18082471cf2157469e83e5006a3d2417f81e70f221d3c0d78de100b612741e987e0835f091c73c81e70f1220f47e382351dc223547ac84db1d6a183c028c6431ea1013e7aa8f03009e014409d83ee80a3013c7818f55005e15740eb84fd07dd013e7818f551a7a014411d804f1dc206bc1f781070bee04c46f0805b06ee027413587a70eca037c0d68f3909a2087410886491ea23ad47ac82b3226506be017855d019e02540518de10226016c1bb826b13261e9c3b280e30886119c24c8f4880a334f47818f551cf2085c0f3878b0f5e01442358519020e04c46f081af0595014669e8f551e0639e410b81e70f221d3c3578035005e157412d80a7019e01447a087291e9219247ac9089093a37841e987cc81bb082c06e40b19cf23c0c2ae813b244a3d4410c84630c1a02c41218ee10ace3d64844849d1bc20f4c1f6826b013a3d0474387450aee1e242958fe3107a20bc11287fb0bf610922b3d2250ac7193c7a8453f842e00d43c8874f0f9a193c6f090891eb1102e73c8f03109e3d042d5855d093a0f4c2318217006a183405890f90e8a15dc3c487910a563f8c41e874f105e1f343fd8de1084a42242058f59110a090c770453d87ee05e227ec04519de33cc09d84fd1ea2084c75a806700ca02341fa915a89fb04ec91241d78aba13f40eb8f4889fb3c0c7aa84fd07ee146632d8f5089fb04ec24e44e1808a04ec892446b9e063d541f7c6611e910bfe73c8d3d19de33cc48b820d1d6a126424e85d30d7e0bfc1e487a487cb39e469e8cf308c613847a0805109fa245c106920307de0f9475a91490ba60bfc356846a89fb118c69e803503ce1e443a7848109fa16c43bb44fd80a234f47f385a707a613e4040805900b601746f08eb50c1e0a6c21a81b289c339e469e83d7082e15dc48b820d1d6a191c7ac829d226511e605c84790181062e019875b0e9e062c05c44c580661c248b287cc863f39e46d28d3d006616dc1d183d3063e047c7a482eb07d6167c7a8431f9b4a04bc73c803301721d5c3a98fa90e9a20f419c8f51098a3784307831f1d69131611b8ee11cf236948c88671041a3d6475a85cd03be0a7490c901f0d5511c669e803307a639e42388f03023a085c0f387910eb6130e3a780b900120202238ce791a7a00cc017855d08e23d241f58f5106721e443ad87091bc20fce46a83f288e339e42d28d3d006633bc679811f0836191c0618f590eae3ea47b78917041a173475a82ff0d5a3e521ffc3d3037a168c1918471081204347a480991bc20ffc77044978b4600bc2ae84090c86025c7ac88d51bc111ee1188ee088eb23043c8875b06ae193c6f08f59026a4222238c03d024a106480b80c288d3018c234820f1d6a0a6c10044698bf2003c3c48fc7107a136c1128eb504ca335a22cc8d50ada378475a820f09aa1e240074409807a45641d7412382463d221ffc3f707a23d441f9c6431eb10eee10e874d0c9e02043e68f5900ba378415a8eb487530f4c69e811d06463d5401e83a91e920ffc20c80c30eae1d4c3f4883d07730ebc2b78345071308f47704345813243c41128eb504ca09ac2e98f8f1bc10c8e01e841d076e3e9406143179b4a3c0c08e803d1cf2085c0078ccb0f22002488a42fd8236030a175c12f05d63d4419c860b0f210bae097802f0aba33bc67982371dc20bac05c87571f5243e41068eb50ba60bfc35683f285d7041c08484991bc2114c30787b885cb047c20c90fa859f39e469e803d083a0edc2bb87e3122e08343ae8eb50e12183c6f042a1826a0232110cee101322212078ce79001e230407841db9b4a00f4781802f0aba39e40ed87910eb60d5c6f0822121d63d22110c125044e030a0edc00f1182082c0ed8f508413173469f41f59e9200cc08e802f0aba107406187570ea61fa43af90630c923d447ac84950886114c6f0805b012e038c0d7c26504e202ca0c5c0090ec505e609f849c828b166c20e9110825f026411b8ee0822f025c69e805b020e00cc05d87530ebe03840d690008207157424e8f49023e) (ReplayFast.packedGroup 6 0xcc406040dd80c200242198da5085e3d0401e802d1e06105407887910eb6224a030cf031eaa146403080b9a37200b2058c0630541027e1fb820880f3049401d8857118101867aa8f0307de098c7aa8f03005a002420a84311e82146402cce7900863d5478185e1009e3ad410583c10aee24743c484ed1f8e19247ac825b08c601cc6768cf1014e0f446f0827100be46ac03081f90b920f843f78809061a0c2c79c866f1e45013e03384e0805f00cc04b919122ca02ea016c02f005a34f47818009082a013c7a4812b04aa369401980c30eae1d4c3a6883d00b201e47a8821d07b61d8c262805d0c0901e6004802d005e3c0c69e804f04aa369401984151e9204ac06187571f821d4c41e805900f23b841a28575013e3ad402e821104ce07f204fc5cd0bfa16e40ee85610dee3e2431d809b8566033203cc02f047a00b202ccda51e063d6411e8220809f002420a842f08663d046d28037023a030c3ab87530eb63f043f4883d0f66418c7a880591d6a017410887f31eb2013c770834504ce15d40fe4059886636942178f41082a174c37183d3077100be0168d3d1e06002420a8f55005e3694019811d01861d4c3ad883d0f6601e4770805907dd01e62fb83450a3101663248f590a32013e08e85cd0db237840278eb504222062027c5cd0b663dd47c485ec805f3d547818519123200b669e8f030012105473c8035042e00b40178da5023a030c3ab8fa91182061487c402f9e0639e410b8415086610dc7a48f4107ae15da016cd3d1e0639e410b8035001210547aa83c10f221d6c01688a91b4900b60048f031cf234f410b802d1e9204ac0658986805b34f400484151e063d5473c85a5006a085c1e086491eb21e4435784311e82418c7a885cd075e0f4c1d9878b0f5e1d3c12d80cb0c121b646f0811300b601f40168999090a18ec13282ca805b002420a87930e86118c6768cf10aba14ac7f1849b105a20bc2218f8b005a027c04d87ed0be6184c7ed898a805b1e243af81c701c10026027802d049201647a4807907a639e40278009005a093c6d2803b025e00bc23c87571f5202c47a083bd1ea2167c87b820f1d6a15b43268f58816316ac20c840880f3013c004802d049e3694017822708fa2c9a02cce79001200bc2ae802d009e05e41f68f410a7a3d441278da5007604bc11b8ee108b23d642348de10ce21e9c3ad9118805b00b402c8009009e012411e919280b301e4016cf03001202c47a480591b4a00b47a083bd035d00b673c803b005a002420c80c30eae3ea407840599e0602c47a481af1e0639e40588f49001200bc02c83bd07a63d0423b80dd0aed02ce32a8f5880b30024017804f1e0602c47a490bf1bc200b46408443022e01141218ee10ec2016404740b19cf23c0c004804f005e15740588da5007602cc1fb84751ea102ce0178009009e02c490081db1e81002602780090492002469e804f1cf202cc7a480e31b4a04bc05c8f51026e0f4c18f8f410b560b9205ccd3d01663d240718da5023e0024027812f017239e209bc5ad0f6e08dc75a8ee10632045a071c009049e013a059cd3d1cf200d4004804f049e3694059831f1e8216ac17540b38012013c1278da5025e34f473c8035005e157424e8107026e378402d80b31ea202e601a9117067102ce027802f0aba127409b8de1092a110c083824f1b4a04bc2d687b7046e3ad4770827d01c607fc05c40099e06062c7a481af1a7a00240598da503163d240ec8f03023a00cc02785b903ba08f40de83a91dc21d4c7a08099107a0e8c2df88851eb2173487686911ef907667d68f4108320f5c593418b9a7a3c0c0598da5023a00cc004804f03160f4c14c81d91ea10a661e984631b4a013c781860d005e17841f5823d1e823b8404c80b90eae1d4c3f4883d068a22142b783b11fc620c4424866a831734f478180b31b4a0474019804f00123eb40c58f51239e07661dd8757037b08f405c80991dc1062e6d28f03009e08f4770809901721d4c41e8885022f1bdc7ac40b3801201e612a804e80133c0c69e8e79042e01e408380b307a6045c7a480091b4a062c3c888c121ee06160c28f50801334f403c80b3022e3d247818009035f199c7a840099e06013c1e98e79042e00d41218ee1001243e40c2c5a9028b1ad47ad4009820e1e243c8883d0e9e1f340408de10012017444286da822f0f4c0838f031cf2085c01a804f022e369418b8f4107d63d4446083bb0f221d5c26141179e0639e410b8035026237843e6874b0f16045c19c8f50822f3c0c73c8217109e003c7a040b39a7a02cc7a48f031cf2085c56a8217005e11cc56b40b380f2041c69e8f031cf2085c01a804f005e15740598da5022e3d4446087910eb61d3c05c800900fa02048e781850b6e21ac7194117805e157402780790166369469e8f031cf2085c01a8495022e43dc00785a91e823d6c8b482590c061a548ee4117820e00bc3c8875b0e9e1c2405c8de1001203bc3b9807c8167041c69e81311bc2016c0428f411e0639e410b84950486110c0078ee10f1202741358cb680f334f47818e79042e01e46d2811d130d01e67818d3d009e00bc03c83d301663d240168477132502ce73c8f030aba102c7a8853f067101e67818d3d005e02cc7a4802d00f22642059c55d0939013e0d782d3009e3d546d280b31e92106c0ec4103811a))) (q (q (ReplayFast.packedGroup 6 0x3867168d67083a38a2017c02f1d6209c46ef40a981520aac03540c39d663aa42578dfa818333ec092814e817f02fc67d810d19fd02fe089811d1ab502ee10e82111d5902d668180b51a7634c42578bd2817333a467184af197d02d669b86df1a7502ce093924e812b174c35f822c80f3241c136826b1bbd010e0218efc80e301c4686821d1ce101c610c82171a69018e009912280c3493410b820b1a2d00f601e8efd0012010e3228efe807b0044004402f84e609e46e1402d8256044c6ed40118cbe194c7a9400f854a0e6a004c02d00220924030802d0022002420a8cef19e639e4007802f1a7a15b475a820f1ea216b41f486f707a60fe41f886ad1e8213a401e80430b560ebc77087e30eba017c03c8da480bf011409c8064805f39e42fe8073041a245c3c28eb50b9a183c7c49018801f39e40088061005a002420a802f1a7a00f4770824f1b4a00ec03c87571f523dbc007859f1e823d441f886f6805f39e40308011001210540178eb500ba017c7a4803d1dc2018c6d2807901661d5c7a8874d0b5a17343b183d30bd9018e02e8035082a10dc7a085ab07ae0ebc3f187510252020202fce790022002420a842f08663d046d285ab007a3b8403c906121f100f60088237005900be0398061002200b4004829d0bb21f5c207802f00e20812017c02d002201842ec829d0fae002421982b5090636946f08621005d00467aa80111ea20384030802d012a34f42b68eb500c601240048f5500223d4402f8da5082a04fc05c82311bc23b8404b827d223e1e9c3ad8257017e00f405a8102812b02540318009005a01847aa80111ea2017c6d284150066085475a8561046248646f08ee11e72095c7d88d60812b018c01680611eaa00447a880951a7a15b475a85c501c215b475a80b91bc208c477085f70eb102e609f82a308a61cf204acf5500223d4407080111ea202e475a85c5001200b40308f5500be36940198063082a02546f08097021202ec3ab8fc10f0211ea04ac02d00c200247aa80111ea2017c6d2803300c610546778cf3054621048f282311dc2095c3ab8fc10fd2209c831827b1e823ce4214842d03621c3c293406380223d44030802d1cf2018c48b820f07c5018e004802d00c23d540088f5100be369401d841513b61e443ad80790182030c7708095012e0a5c31f8de102460a5c42086d923ca17547ec405f80be091c73c405f80be34f42b68eb5041e15b475a85c5046a3b842fb87591bc20a8c03181b308a6038632c8f4880bf105419c87910d5e418c7a0865908623d22008cf5500c200b400485cd01723ad406e8da5002234fc078802d00c208c477085cd1a7e0f4c00484150066095c3ab87e9076e07d2008c009005a018405c8eb501ba098405c8eb501c239e41068d3d001200b403080dd1b4a00ec2e68415052e3e4c0718de11f12017c04b85ed018216c43ab80111e81038e14b8f93081e002c09980630db202a407e8fdd08790386004802d00c202e475a80dd1b4a17347aa80e11cf234fc1188ee101c603c669e809f07e210ea071c009082a017401980e30eae095a071c3d30fd21d341db87631e820fac7a440e1801200b403080b91d6a03746d285cd1eaa105401d89db0f221d6c03c80c301823b8404b82971f26378422981ab1e9210ec08f90e71a7903762e68f55082a091c73c82351dc217dc07a820d1a7a03846f0805f013a092c3d180dd0023010c00840e1827218aa06ecf4107e21b9205cc061005a02c614e911a80c300b40308249016100be7a88009082a34f448b8109005e0f6c8e7842f1e9102ce004841506721e443ad86af00f2418c7a084371b4902c60588e7880231fa47d481d5073a16ac1d9801103de12b40a6815d139a38ca058c0611eb200b40048415049e08dc6d28ee1025e17e403c8753107a0894141900080c33d647aa806100a101e601d825680c33d5403088ab005a091c6d28f590012105401982311dc202640608753107a19c488f8de10c1e4762030c02d1eb23d540308d3d0c8e3d2409f83f70121018673c85a51eb200b401a80791b4a02c475a860f00c237847708cd90e1102c601a8009082a083487c87910eb60bf203cc5a51eb200b400480791dc2023475a91d900ba08342e3835103f9023601a85a5082a183c6f086710f461ea47d487e90e8607bc32386891e9210c47a083b30d0a051203cc235005901860168291226500b6781808d1e9206bc05c8e791e0600b47a88219011a3d240308009082a01e2016ce791e06002401680610162037475a820b011a3d2420a80b31dc203846d2803b024a030c3ab87531f5220f47b7856f21e1038678180dd1d6a082c20a84371e8215dc1e986f681bb17342d685fd03be1bdc66985611f12026a059c0b1011a3d24030802d1e06002420a82431b4a00ec09280c30eae3ea47e080b31bc2037475a820b060503762e6888a816707846778cf300c60abc0fd8bc5066a3ad436b820b001e3d041d1804b0332091203cc0791b4a10dc1ea8f40816302347a480b31e05023603080dd0b7200b40248009086636942178f41007a3c0c20a80e11eb217f404f8f510b3a038c7708099018210243ab83d31f82023475a884501623782046c04903ba019c2ec8cd3011a0acc24380cc81c7037411e806081c3018406e8009086636942178f41007a3c0c20a83890132) (ReplayFast.packedGroup 6 0x33ec69a85b322ae037205ecd231b1a085477d85b322ae178a02fc061040a396201dc03b01e9013602e80f08077017c0268eb500760b4c6d281231a7a01240de81ab1c6500ee0268f551d6a017c6d281231a7a002473c803b0b4a083c7a886b503b604cc09f8de11e92068405e8e330eae050c7d481ef096e1e7a0edcda500120b640d0879f1c66054c3e041bd834200220d5c8ff0111048e004820d042a39e47a885b322ae0684719404d848a013204bc0971ab6044467d40e1a3ae18fa029c0490d3e0b94929404d80be0134091805301c204fc08dc1ab059d038617580e1059e046c15b81ab05a2121c31e41ab86aa1c7439188751699046e7d783910b661ad48ab85f505a60b341188041018606ac1aa8fb905b1038617581db0379014e091804d00be0b3c029813f0a7a0da416683550e3a1c8c405405385d60b3c1c882d3059a127424c91cd037a0f247d782312386100402986b5097e0104061811b03560b640af80e0837b09840fa81bd0521076e13082970521048e0ed8123047d095e3c68af4847f076c35c8faf05a6013420986b51db5076e35c804d00be098416982cd047e42448fc86cf03b608bc12b831701e9095e1f682f4847f0b34169805f04c21ae4026849d09320f242ab839101ea0c7c1fb83f5056e1aac2ea91d70c7e0d74206850f1f3613a2026c05f04ae0a0413e805f047e095c1668faf009a046a13eceaf0cba3aaa0d5c117035601d413e42819f5e10ea12bc2cd050e0a042e686aa847f1ae435a8286845b095c6c1411b8236224443e871f179a07dc62d41db8a2610fa02bc057053616fc7d684f924a503760d08d0280bf08d416981db1d6a3b8412382cd1cf20e4479c827b00be477c106820f1a7a3d4439e9147217e03748c4405f9d6a3ce413d82cd048e03d46f08f391cf23ad4004820d1a7a017c0d681bb05fa2d820edc22d008a454411f81db048b0e4434541db859a0e4411382f703b508fe07a92170d7208b4166824711fa0a1c15b805f0d521adc227823f09d20914663422d859a091c1c8830106461a2c175829123ca08b2191c24706450c061c882cd044e0c8c0ed830105ef0bdc198c1cb059d0c8e07a831f8d720c5e35a81f4861b05846fd8e2f0512389a185c39121050c0e2578e2e86031d5417e8ceb16c10bf60e781c313410bde4e8871d13a50bae8d1868717ad0b962808090859f1cec557871d15610ade15b8f4b0c8a3d3215bc64b0cae3d4a094c39102510ad622f89f51dae3d1c1428dda85432e9c3908baa85332e9c3918ba8845b08b432e8298853f173431e86390f0e181c7e58252845b08b4699429d9d563b5c13f8f4685230a4432282999ce63abc1068d3685233ac473a820d1a710a1e1438f450cae3d0a143c65d0cc63d2a140c2811e8e19147a242818ca219747a9427d9a3e09ec697422d9cde0834755410f9a6633ec0878cfe844f08b411342799bba083c6dc42579aea083c6d0424b9e8639bc10d8d32848b333c1078ce6847737bc7a7422d845a370c13d8dc8845b0a1c1408e88844f3764753827d1da5046e6068c0f0e3e302a04bc10b023633fa026c04d1e8a025c6d141f590f607d410782151a19085e68f8d39050a33fa0face711a6a0834756411983ea0464758827b1db907d67698f3704fe3a9a094d21b0ab21c5c26b915482330a241418e88812f106479e404d9e76106c20b8d9c807b2b7c10b8af28017013477e800903fe002c05a8119007a013477e80090cba3be427a85cd0b6617b41f58ef70b460f4c7c9823b0db2120c6c68dcd0252025c2044119801600f412681f48017013477e800903fe00f42e6800b009a3bf4004865d1df204642d985ed0a020fac77b86b522ae3c047078219897e0862005c04d1dfa00240ff803d0b9a002c28542218d6a1afc8ab8faf1e0212fc7078ef7043312bc020421783ee2c52102c20d1a4507fe32b8efa83b314ec6c641d5822a37320e9c2f71c1d0136004804d029d06c626486b8835f074c4c3404d91fa01320aec1dd03c2096a07fc6090b41033e3048f9301ce08ba026c009029e013405a803d03f20136004814f019e013401e80090b9a04642d9825302ba122c31b86090a15033e00481d9058a1b52026c1d5009a02d61c1868a809b00240a780090362075401e85cd009a16cc12984f50c120abc3ef8636809b00f42e680090362075412d82630c120abc053863709ba1f7c35a81af2406033c04580ff09ee013405a41b1822e0b240d841d58012053c01e81d503f309340fa84f5049a18241178015236d07d612d86091cb5076e579872315e1075601e80090c7a075427f84dd029e1e1c31e85cd04a6002c3ef848907923f7c12f41d995e61c7457a41d5822e0b1c0d541bd8b9a002a0d9c01d002a023a0d8cadf15ba1c7c57041af84b6098c15480a7210e01820d5caf315ea1c7c57840b981720102060c1370181062e0c5820b042639c20c5ce4f04323ab20c2c58923d105e61bf81fa82bb197c3348f44829f197c3328f4a829b260c4c0871f12fd046608c825a827304e46e482671b85051615b839a827309ac4694137825604746cf4119855a0e6a016c02d1a66046467f4129883a106c77b829b1df1048e7d785490d721bd48ae843e822f2664659899a821b05f441f4103870637a207ec0271fe903c6019808081c72884511871f1449)) (q (ReplayFast.packedGroup 6 0x442c2e686370dee0f247c485ad0c360064025c05900fd00662d69225003a116c288851b0a420044379801900ca02f2005c2d3000600042fe800b054618e431e83cd23ca028c124804b03ea03d2025c09122a2140402583fa80170b4c00080a3049218bc0058391049e08b40858237059a089c026409f822a027a051c00100060b3419a408f80a202cc034c04903e500be0488d470a0201a41fd401d874a0e9c43c40038002000c0518f27003a040c7c0401d81be003406f802f0892000c000860301463c9c11e81e11fea040c2f5822f027a007400a808f009d028e05180df001903c6312845c8153005c17340a38002028c11e80028147000400180df048602a430c82eb014610bc35a85f5008205bc16780f105e605940f640a381be028a054c001000602a406f85ad0c06186c08d80a307ee125409a81010dc5046e05480df244a028a080c5d108c203f62888521113102a606f804f0002000c175824301fa02a435a804f000600041cd814105563e041bc8641066605bc17880f88153000417582430b5a180c0f0807f017e186424e8499239a17a41f38557094e046427480a9073503f605d814b00fd03c671786531c1d037e0008237000502ee05d80df1df204dc69940df823e049469140bb9b1a04dc67d400d8176037a001c00300020034124804904aa46fa006c0fd001a03c408080b305d503c6080800d0002000c2dc82eb22ae1ad435f8faf097e03c4020400d8006000412a811b1f5e092430c80b30266041c05d800d1b1904ce76d80c100fd046e00080030b7204048ab86b51f5e12f4020914b0ca63cfc1818f5682331a742d041018002092400140f18266030a04bc049012d02ce07880b31d1d037e77f864b1df502ee32986651e9902ce07880bb1a2d00367478ec71dfe348c77d80b3001903060608d231b1a047c77c40a382363be43298f4680c301843908a0280c330843918c2280bf180444b400380be037c12c80a3000604f405a8061026219a414e40038146041c06f825900be099415e8131025a040416587b11f8219a40018eab0fe63d1a080cef90ca23bfa051c0df04b2017c0008143027a02d408c80610146053c7fb8ff5070a148408083cf02bb10cc2de414f858e01fe03f89be8287017c06f82bb04ca058c883413d974e0a643908ff71755037e02f80f480ff1c844e1405f81be0964027807f0276017c08dc6510cd23bfa03fc0df04b2013c0228051199201fc06e8ccf0416331a06fc2d301be0e44341811a822b0b3c391872103a2282a06fcff70722046406f82cd14be01340e5825681bf0e4408c8721059a2bd40e7804c81932ac40e58b4c813f282438e8a068133093c000407f80a2013c6648cd501b901867478ec704fe3bfa02fcef901923aaa028c18b1d1e436c77d404f80be0184747401183d63f12005c2791b8500060088f55009e00040058f031fc219247ac404f801600047f080111eaa3d6408a8050800300440048f5500163b84000804f1e06198432d86491e923d447ac809f041244cc2b08d3d07a60fac1328de100b63d0404e8377022600dc3d187a70e9a1d9403f808d837e037a027c00100223b847aa800b028617dc32186471ea23d242e9860f048e34fc8998de11b4a0f4c1f58265013a3d0411287e7076d000612d80f50022002c0a180111dc23d5400586430c8e013c7a88f491b4a0e442e9860f09be026479c8de11e8206b408582831ac21074000404f80223b847aa8e790016190c3238f511e92013c09e82ff011a34f20a1c0b11eb104e6152823880c7018c8db410fa23601e603c861c8023002c008911b0016043c008c139002104fe666807180e23964691821b1df5043e09c82b3073502ce77b83d91df500b601680b31a4500ee01d810e8273002c0588138812f43f4929407380e6025a09cc2b7022b206c00541118abe092a05fc0bf03b103fe020854b1982149a056c527066e02b431f405980b24942059c1d51df1022e77481d31cb1016605981111b9901364e7872113a500ee01d8d9f0212376a01dc11f022a356a005c03b00163d5478185190076002c75a804d1a7a46e40268d3d1eaa3c0c13186611e920fdc09d884f01163d0420a8058809b3c0c2da8f5501fe19847a486491eb208241e983eb1e8224646d2811d009a43cc1db40ff9eaa3c0c2da8e7904b603fc0f383d30f121e443c58fc70d5e1ebc3f98f590b9a094c2d88f410e523d2436c8de10226206207fc05d1e063d5473c825b006a079c3c487911f8e1d3c3f980810f9a3d640958de10b9a1b647a440b58272487a017c02f0be1002e01d813f001600ec0a185cd01fe0bac05a81f881ff057435c868d0d2603fc0d8414391fa0bac29283851bd1010e1c2852480230044021400b8076002c757865f1d1d002e01d800b027f053c0ff8efc8017002c8dc813e817b1a9c35980bc827f002c01d8cc9027e082c32f8e72827f098c0228cd51dfa037409d84a281bb1ab435f8065017b1ff4048400b8076002c05e8e8f1a2e018405d85b322ae03746fd40f1918e084c1088d3481bb246409f40bd8076002c02f80f101ba00ec05e805e827f06846c141338266084c1088d350b661afc35a91571f5e34ec68182191a6104ce69182151df616cc11040bd81e202f400540f181e2084c10889191a6903c6691821512323bea06ec2130422) (ReplayFast.packedGroup 6 0x20c0e58080801f17f422985cd001b41bc31b400787a60fac3e680371e81000e001800d03ae001a006c003000e002e158839a800f000c003800f1999001e006801f000e003c00580030002093c11b812900c2027c0398216801b007c2248007001e002c001800100223fd401c800c80230184008809e803f003c0274011817e090c03c40078002001c12780010006002c00780072266028c2198ee31db6473417684a522a9001e007800b0006000489980110076028c11b82490c3203d408880072236273c20182b480230004001800b001e44cc0ef86190c2e185476d91cd09320e8c2ab8d250bb23b4428d9154801f0b34001801f00ce004400582070bb6025c6a3800e803f007c008800c803f0004008800b004209540388023003e012a011c00b00020bac19d815d0059008600182a9000217f400580bf04b216e40178021013d004616680010006174c2d685ed0016077c00391232242004c01180430822004401681a7013e342c696804d02021bca008c00303be00042d685d32246008c02184112242002c008809f017e10cc02f861a8023448c0118010809b448c01185ad009a018c12c4043a246008c2e985ad0bda14040ef85fd0fca442c3cb82f880170004005824f008500960f5893a8017000402182550006002c12180250016013e88d8002804b01e409e9133027d002e0058025020500e60ef85d30b5a17ac2f640258072000a00fc0251fed002e000804304aa000c0658243009e0bac2c38207003e019c037807120ea16b42f6800b23ba0afc30085ff06f60524062819b0a02031c06583eb0d6a05ac25f80b901fd013e0008003009e112400680118c2a185c0ef85d30bda3df400885010f2e12a428682f8809f000c00080218bb2185430b81df2252065c00f802305ce0082007c00f04b1010e1698043121e000a021c003001e010a026c60303be174c25380110a1a0252021c25910fe050201cc2b30d1500be2ec81df0c6a026a012c00305661de2010c79703d6036a005c5fd01964772001c003048a002a001c07f001615640018001004a010c028804d0072014c21b804f1a8e011401780210fca0372027c04f067600b405180578bfa173437b863b08ae069a029c003004a014401c804d00fe002c12c8053049a0382029c04f01760cea01cc04d00a2010c012807f001600042dc8255047a455c34f824d03e63ebc02488a7018225f408580b50072164c34c86d320d9013602180250016000c02980cb009a0962029c025000216e412a81f30092052a028c0430c320002026c39b02f2051a021c02500fe002c00180010086028c34f85fd0b9a477437b863b0ef20f2428086b50fb624ec287845b1022434403540438016009403f80010006010c051824d0bfa17348ee86f70c7614040678259018e088c8b3812d01fa4512021c5fd0b72186c051824d0bfa1734066863a8073452c06182671daa38242578ede804b01fc0058001000617f412680bd004a00e42178433008618ec24d85010796014c8eb863f04b1010e21984531f12024405980bf137e1c8c30c89c080731a7c2ac80010bfa12642de91cd211218c481586c121ca453c04780df03d5009600580bd00fe000400185fd004a121c31d857d0d16023c0214025801602f4126869f00fe156400080030bfa013431d84950bae161c04285010d961de4376869500a2009409881fb04b1009602b813b04b202bc31f80ad004a333c6638cbb19aa32e401c878e80af1004176814080a3140402b84130795013600580bd0002000c2fe84530916013430d85b900a21d54292404d8006002c318824d0002033430b800b00fe014406f902b0002000c2fe804d09f61adc8b4804102de452c332823b01f1033631885fd0b720332085c97d1392271c4b889d120be271205ec00b049a01fc00080030bfa16b42e6863b08a602f437183f71f12186c81580cd009e01640e440df83c202d448040cd83ba07cc00b801b05ce18b40f586a2817b000c00085fd00fe173431d848b0ded01fe166807e810b1a7c16f407f8b2a002a034c5fd03ba16e4066401982aa0b9a005c001010a16e403480010006002c00c808500fe095405982eb1f5e1864099814b028a4792042c0190016000c000807f010a096415791e50145022e022812d22a10216042813101450216000910f014501fe0a283348033002c000801900fe09544418fce80ff037c00c800b0006021403f8259028e0e6c156863d089a45140d9863f06f2230c390837480ff01fc00c800b0276028a042c0df05d6000430b80190016050406f82eb0002186403f80190016000c12180b502920e6c0b182a106f602f42269145010a43a40b780411cda03e4272808b236608ec332914a8117398c0458e9d0622375205ec5fd0c6e0c6c24a80bd0bae140420081018d2a0bb2051c0a30cd2198c77d40df80fe002c00080510b72023a06dcd2d0cf63df205ec0db092a1e5c16f40a39df219947a1407f8032000400185fd0b5a0cd42e686f70c6e1eb48a280fd0c35006600580010146095400c807f123602fa00cc001014616e400c800b011d028e00c800b00a218ba026c1190d821a342d040198016000400185fd0b5a0cd488585cd0dee18dc28083c91f12186c00c804d009e1ab40ee823d236e1f9415c8013002e20441c08182809b000400185fd0016)))) (q (q (q (ReplayFast.packedGroup 6 0xb41cb90cf0082127c2e7852923e2118c27f815709122a9c55989830c22153c20380b7084a1fe402e835915210176363805c8073003c0168a24805f003c016804d153d003e01685cf0a2a0e5c867804123e2118c017803900c641a486c907b00e2058403c8359001e3dfc63a905f1881003e308800e80f3314c61c905f06b231b2038cb31168611741e24063872e433c0208063005a00bc01c81cb13d2278482f83a080c70e5c016802f00722c5c8678041160e417c1ac8b248073433c02084ff02ae2d3c0e583b4805f0e5c867804109de00b42e7851523e2118c27f8157009a2cec64d8161005e41a486c907b1906324460783c30c4e30f43428039033e2f32017c02d009a2cec0e589fc805b173c28a8397219e010427f81570aba0d1c016906921b241ec038802f00c6001438e807794e62a545528a6102ce481a031c063144500be038802d09fe055c1ac85cf0a2a41ec86c839720d2433c020855d068e00bc002871d00e20e5c8678041068e13fc0ab85cf0a2a00b483490d920f60d64017816100ee412c4068805071e41740db80d102ee0f74128807b179d01de03b8c02805f015c0178b2f162a2d047dd8af280e313fc0ab804d0aba0d1c0388a1b00e60012038c02d21b20e5c83490cf008213fc0ab804d0aba0d1c1ac8069005e01ae38e8004805f1c7401740699672316461d903118e1018e50e8a19064a0f12016c4ff02ae15741a3802d00c60014034871d130101a601683470aba001438e802d00c613fc0ab89e700d6277a031c02d0aba0d1c002871d005a13fc0ab839700d247c412080fb00e2018a03bcc3718a21b84635406394c22a04539862500c501ce38e8a9c80e3072c0164069805a15741a380050e3a01a401684ff02ae279c4ef898100d740c41ac89ee80d300b42ae8347000a1c748f88489005a13fc0ab81cb15022a94539862300c70a4c1ac8a8e80bb06343f6402d872e433c02084ff02ae0d1c031802d00ba262c4cd8053132101760168063072e433c02084ff02ae0d1c02e8a2300cf284c50c80538e3a014a02ec397219e00b4031804109fe055c1a3806706b21c741b7805d001640dc57c4067965e2c54582807702f623c2017c49f00ba13bc1b78afb15fe00bc57c402d80c613fc0ab91f1068e1224033898b133626544b5871d0059019e1cb90cf23e21224031804108c613fc0ab834706b2019c38e8b4100d2034406b80a080d3288c5918b1516822c1434d83670c461f1c7bc406780ce002c2658865143a1e0c57f406794462c8c58a90331609018e27f8157009a2ce43628afd072e433c02083470e3a1bbc50d40338e3a00ca030c6c50b09002e38e800a80bf056425e917680a714e4029405d95ee2c541b78b10805f0f0c01740578d8a1b245914053875613b43428d45096101463fa83de809f142437540398fde1fc44028f8b00721112026c5411219012e4d8871d135d010e5c1871d170900ee0e28ac28073140c25a40078a6a001a006ca9f0a72402c556841f109a003201ac61102ca00d201bc6c9064d00d629c904b0b220b7428388610dd100ce918800a805f1544339402d86de0a9c4be402580f60942011c295231900860c880f2803f262c4ce85711319004631383c4801f314c631877d18b900363428fdb0a662a5a005c61109990026076917a800f14e41c540018012001c00180010016183c1248740801700240018d3d0002378400580030002002411b8ee1001e00240018001001a092448b400f800637840078f59050a002416682d31365003e00480b1000d002e084800e8013001c00580031e0634f40068f51000e3784004864f1eb100260018f030226016c10e80010bfa17647f0921900123b8404e801100063c0c000825500d23694221801e80131764132827504d618e40048f38803f240c39b40119cf21da419c400d8006001c6798cef01290026770837f0271001e0018eb5000e00240068f50801f093c6d2400d800634f410a80f48013001c0018d3d1d6a000400482371dc200347ac80991b4a0c64007400d8006000411b8ee10b5a34f4151801f066a004422980570746008415183911202407a004c00700063ad469e8de1001a3d640018001049e36940918003000200241278da500660424097828b00ba444c3ce874f0eca023403e400d800637840038eb51a7a0044006401f8b9a0b343eb400d80021bdc1e98003049e00346d2401180060004106800f849239e2006d191000600043a4823709aa3b82003c0031d6a34f478180071eb209cc2e387f30caa1e747a4874f0ac6000c781821100ba00040078107023a36942198010800f000c75a80071a7a3c0c0068f510b8a007c3338f48803f084402e80030002007c0078107023a443c6d2401f80060004132826f04ce007c8f2400f8de207f2006c0031e06084402e8001001e1bdc7a483d3025600343a787b30596099413383351dc209347c0400d800600043b180811b4a00d412a8e78800f000c69e8f03042237840898271001a3d440038f590de21fca006c0031e0609c469e811304221bc44224007800217f40018de11e0634f42d686f70b9a001c006801d0a0217f47c483c908b643b41fe893b004a1a541768426800f09c408982110006001c3a787b30595008613d9000803f3ce4770837f1f0100460018009093a0f4c1f58f41006e) (ReplayFast.packedGroup 6 0x189437c87390d92438443882d314d602643d580cb091e051c0198a3c806f07341698037032a0d641be84d31a9606e431e86bb00fe02c403e807314c62a9c1838a4e80fb026c1a7892300f901ce039813501660dc40b440b394b628ec3118eff1e9a087469c40b195022a0c5328a53147e18941a782c51dfd00de169871b006e0e040769243015b007423180b101662acc5488a75116e02b2059c5310166422c54788a50d8a00c4210804081671a6c921838101da0074231889d14ce00c41b386c924960102058d243070203b400e8463150229dc4508a65015b0e7c0188040806f0e4c01b40a18a622a0453b8a8314ca3f4c2b2886d10e6010421586fb0cfe3ddc3dd8a7b0cfa12e453c403785a61c6c0c882e7072e1c9401b809d0146028405680af95660d3c53a40ad813a1c9429886250df221cc37d87bb0132491403ec63d01360d3c03e40a386e20d8c54840a1917e3c6452082d7147900de5408a65069e00da04eca5114c6422c52a40378b060b4c38d8531150229dc44f8a8314ca294c363818d01ca3f4c210886d008220cc21584fb006e19fc8c6821f14f618342a2825c811f29d40478a6c813718f451e8a51238a29d204cca69152e29e48458a84812f14543d0402380461be204ac10f016900c61c09075006241ea048c35f032d023e3908e66811b001c49b408586ce0c52041c34f060902061ad8910803b007448980e480ff335c10081811f99000e0018f0280fb29845268eb9156501ce0398a5b238a291a03cc71b000501ce311846f1e8d00de1b58036809b1b24026406d8a0a2a32035cabd038e285a01cc039039e07344bb4067944a071c565406386ce0dac86b405d80ba07340e8899c80bb289402bc1cf1305014e1b3836b14a5013e5ba81bf14fd013623181748097286c5088a190f5a2872021c1c310a900e64828a16805700ac50a403381a20a3a018c51509b2111a016d09b03a207344c24011801a10e4511400d839a23da003c007072e0032007c0d3058e3742006c38f0d15001e02683970aba0d1c0078229000e00448ed90cf08c6010429b800d000a00c4016848d006600d462081670d0a1844825859105ba141c82140358af6165a019cc4d09423292016c011000e00d41a38397009a003c11480070022003401890cf008214dc5ce8b7102ce1a1482582dd10c20d640168b7e80632e2c0df8a9e801b0e5c86791db08c600440038229001e01342ae8347000a00c4834848d0086320c6468c39190a184420381bf001900c60268011072e433c29b804123b6001c114800f068e00c40198035838206fc4c1403388c626c45ce8b8516e202dc1e381670d0a2e443088407084a200c3ff877f10c6013c0d44031971607044fe4011872e433c020800704522d3c5838685009a2cec0088b310a660b744308539068e0d64592802d8d8e18443754011800e08a45a78397219e01045838685093e013459d8539001e2b2c1a383c7168618442038359164a1b1c2a9851c800f15741a38011000a1c741a38011005a0e5c86780410066001c0df91db0aba00140188229130212341ac8aa50c46165c0b6816709e1001e00883470aba001438e8229000e004401981bf152900ce1cb90cf0082476c00883470aba001401680070452003c0218033091a1c745b784a1171d00ce0078229006200441a3855d00960012016c011045201342ae8347005a00140df8072805b0044114800f009a15741a3802d000900c600881c1002208a4007855d068e072c002871d146d00b638e8b888023001c007804d072e0d1c00891db219e08a4020802f006200cc01a802c8067118c4c88b2f091a1b1438e800b24662ca2018c397009a003c0038011005e433c02091db068e00c40198039091a014c01dc68f15fd00e6029898a806700c41cb804d001e001c008802f219e01048ed8229133612345a0862323ee05945824031872e001c867804104520d1c0188b2e805f433c020849f23b608a45938ac11672264c276871d091a2ccc1e19007161900460038397068e433c0208011005e019c019403580a6284a019c011005900be008804d143500b61148a2280230e5c867804123b6118c003800f068e004401681c5005d00c657d871d06dd00be55f8ab90e3a00d2016c229020e003c2594011820e0042003c55d068e00bc03583970452001c0169069130100be003802d072e41a44b540078aba0d1c003806b000e07040078229005a28da003c02d072e0d1c01786c5000e476c1e3846300161c7442d923d1439001e017800f009a0e5c1a38ac1219e1c74020800723b60f1c2318b3301aa3fb442d80310d0a2bf2017c02d0aa2003c02683971436476c86785cf04520f1c23180410a522b245a0849f080e035431190850fba0d6402b8b23031e2082016c55d068e00b40358397045200b4834800f0e1900b6016839720d20d1c8ed8229078e118c01789951336188c3628032805f0e5c8ed8463078e08a40169069001e0d1c47d86c50e3a002c42d923d007500b6026800f072e41a401681cb037e26a2016c39720d20046007804d0955003e27f839702ae433c2e780410a2a00b4007802f007241a486c907b15662a5c553801114c500e601c802f001e00b41cb90cf008247c4231805d00c6260c54b8a75016e1a14308900e80c713fc007802d00d9017601c802f001e)) (q (ReplayFast.packedGroup 6 0x9345a68b4b15ba2bc458980c38e3a031203ec01106fa06541ac82690022002c03e80cf15e62b7c51180c31629033e1be807f00161c7c067839905a603d4068831d0e3e03145f440d1942a28441b891ba819f1c7c362852f06fa01fc00583591a02028427980cf159a22f456883710d3605d40e88463130e0cb42378ad8819f0df4005807f014213cc38f852f00160df40e8909f01a2033c4c684d302e62c3a067c37d213e03440e884f30e3e14bc005809309a603140b98aec8127024c4c440a1941e2854508809383ee0dc41628e9080fb0044126800b15c22c5c1be807f00fa0b4c02e407d80162bd40fb800b15ea0174269863d01e2491a008c24d06b2028411582cd0022024c03e40ad80f2001203ec37b067a0b545638b4b169a2c4c84c80ac80230d64050837b04560cf485882cd002200fc27d85732169004600880a1049a21dc38f86c5019e283445d8ab909e60b341bd8359005a0e6c2b986bb00fa01040b7868502ca3e9c71f40cf8e3e0d641bd822b067a0b5406980ad82fa0dcc3cd880e814309341ac80a1019e024e0498079019a02b43df40cf8142093456e8ac715e22d2c5a68b1301471c7402340a1819e028c067803f09f602841ac80d5002202b403c40d5807e129400881c3039a02ce5168a2b145207dc05940cf849a02ee87f80bb019e2b2c38f8ac8819f071c07140bb81762b2c5068ab7019e2b2205dc0bb10ee03540e38a1081ab011c069c1c71429033e55d80c5a4460dc42e18ff281670d3c6798a04808f05f4023880e8143093405080c50e36024e00280b301260012066caaf069e29c2065ccad069e312a062c71b15ba02fe5638af1017e2d32050c399072609341ac80a1018a028e0519104818b070c8698011015a07345168a2906e20bea050c24d21fe02845658a0d156e2aec061d2230b861be2050c71b21fe21dc0e380a105c22852060c0bb159102fe1708b128177071c51140b7999a471a052c9dd069e281a016c0a5005902ce5b6834f173102b61a7847e814b32c447a88f91441024e049847e8147440c3b9890a805b00b41198ac68143297c0e18a1081270d3c893407d84560cf48588d0100fa3f9447f8153012501f611590b109823ebc03e40938332453485d917280fb130439f9173215e16dc27c917c808702cc03e872b0d16010c2ae80a5069a024c0e1872b0d160d84363800b0aba073423f8a2d14620cfc433867e81270e3c03c407d814a070c05b81c301421c7c00590d28087070c05b8723015a002c02181c3007e151405b834d031a00fc3b3872b004e3fd427d800b0a6215740e6847f145a0e3c03e403f839e070c0518093007e02ec0e189e300161c8486940bb807e0934049800b03861c8c3908b9c8127070c05d816f01261cc401f835b0082059c177800b039a28a451382d3017b0b1470d40bb801602ea049c03f049a0104275800b039a024c43b40b9934626c481889a4813b1c7c43b403f814a027439180b30016157401f847e8167002c008409d814a02740e1872b0082002c05980b706be02e41a480bb839a28aa05cc00b039a1f0c51540b7801644b2059c4eb001607340f18a2a813b02b4390809c815b0284052c00b0085028e00581cd12d902860e1809d001615740e6847f211628b204ec00b10ed026e1c08020813309548ae86b8811f335c41a81b504b2096c30c80a480af156c66b83ad22a9008e3508d4e80170734011809906fa002c3b3872100ad008e04c837d0ece02641be819500460d6c32087310da201040b78343011e1f0c0b381a5073608d46b740238046002c3834023839e023c00589830d8a1084020834f0132424c0058975130602641be8195004625c41ac822b0581008e34d86c50a620dc442f802321c221b43088979085625ec85e8806813324fc005803901321574047834900f2002c1af855d039e053204cc00b0072023c00581cf00ba422c4ba408f8016157416c407d85ae0d8438589f923fa3c8a005c93f001500de7c68fe280170734005803700e71cc41af819c806f002c366855d006e1c845488a75007f0d241af8078806f002c398800b006e01f45488a7506922a0c16b807306c600fc36182e91e520e3c791403f81de0d2416b83630a623e1401f80990f7620b43e78321050a09b41698dd280fb2a4453a8349150601cc1b1863d154e189c398803f9eca0e3c7ac4037806e03bc0398583001614c4398803f00fa228c53b86f910e61bec3dd8099091614043b880e71f0a0a7c21a8523010e3eca03ec18d00a63f4c364834910da0b4c1af88330d6100fe39880730a62299453387d90d361b2487082d3013245bc24580eb14d6080451e84771ff900de005863d00e618942988731011e014c7e9807d10de21cc5328a6d006e0b4c3cc86fb08de034478a854d007e131a047c6250a622a2453b846f11361a6c7b48a8708aa123c04c407d8c4a0d241af8f58806f1cc4533808f14da010407b869514d60d7c30c86b8801700dc1bc800a80670dc482d400b839a1574167800b070203b492182d10159002e2ae82cf00e6002c5598a91150629d4057818d0d8e2424527400b8aba0b3c0398531006601f434d908b01461be4547886d0d8a0d3c215842121c2002c3738041013242f4543407d80e629dc02980a080e7027452940338aba0b3c2988a6514a2299c53987d90d36) (ReplayFast.packedGroup 6 0xe4400880430ece00e403e80bb015e064417380450ece006416c404595e62c542208b0480170044022800b127201fc03b838f002e001404c809b005a435416c80c903220b5c1b3883905ce3bac0bb8127024206ec695808b1b31026e0a68a0913ba40c44f24099802201b2022c07f11c2004459088e513322d2c0058b1312722c0c0438b4d14420b5c1b3869b00ea40cc1b28079158e0e3c04d819105ce34ac77580450242366203fc0110016010c05f8397071e24e401c80af013202bc06582d900fe0b5c02e892706ce40cc5068d431e52223444791a5004102fe0218939007202bc04c8043007202bc05f80cb969e2c545829033144502fe16c8019016f0e04016401980fe0d2c16b805d124e0d9c8198465141a3c640c48019036d02be08b899d131a262c819896a814b07dc04f406180c23a6a050c1f7013e0dc42d7409f9d2220d488d8cd71d923c1c1428dce813307440714063962a2c241a58af680c320d488d8cd700c23b2a00dc01b06c60dc4592401b95ce0d9c57a400b8022002c1c7801b0196018c3b3809f066202465a5871d1699018e1c78397068e3c240318005004e19dc38c87150e263bcc74d84e71e620c246f581c116ea1634765406396262bc41b18b2080370e3c021809300361d9c03e401b871e3c243b3803900c60172005c011001601e400d8087019a072c052408796962c841a58b028037010c84c801b00fb01f4071404996262bc459092111605002e0088049001601dc040cb4d16962c4c57880c5144101de00b80ac801700b402480110016024c03b83930a5a01743128f1522363a6c0fb898d00ff074450a4077809200b4005872500ee01740e880a080c33c541428dd280931d9c00dc3850059005e00b8c7d0692312200bc34f069a30c2008c011002e1cc41a082290a49005e040867d00c20b4c00883590d6a1adc0488017045201fa00bc01101220184398834101021aa435b868d0d6a0b4c4f181dd22ba3f540248013002e006c0c182010282052c082913508a2479427485df0a1e1dd203fc64102de0104398834113c601fc01f80ad14023c740588167010e2ac407c82c50c4a446c70b4087837e1c045ba8b9b101a07dc0bd859880ff021c078890f00fe02dc287851f208d021e0438caf01d6035a043c0e7017e333407581c71d362aec0fb8ab68103004403082d313c60d6406d837b06fa0e4c3ca86b90a86151c30b804101c205bc29280af1f5e026411e8fcf00920204043800101be034c0b780f101d609da057c0410d7202bc03c80f1007e03e40df8b6d16ea03dc5b040f994fe297c53880f783ee0b1404440f182de03bc07880f596062bc4589816501e70b1423640f18e4221da077ca210e422892057c16f008202bc075803f058a2202075c0e7017e071c1628ab681cf28545088a0d05c22892070c3590d720b4c487807f0486020206fc6bf0bda16247cb842281bb42745094087810e05040a5848b0209036e008806105a60d6400f40d3834a068c6b58d63043a33da065c2c50592273a058c8ef16d902be06981f104ed024e16282c91311018600886d106b2024c1c88399015e47bc11b840d0cea15e403040af86b21e548a986b8812700441ac806106fa007a03bc09313390186008802f845200b200fc731073500461ac801f06f608ac85885cf0021007e00f80110f6a060426c923b2126138c1be819506b200bc1cc82d31a3215ac289885d21623e6c1c3848907321b0418585810b1217b2017c01f00220d6430f400f8c22003a00fc01106b2007c169832f0082036c01791f10b9e450c249852900ee01843bd8a4c80c3018427781bf16a62d74055c71d205101865278a4500c2290a03bcae1156a2b7c5678ad10daa02ac56b402f86b2004400f82d301b60cbc02081070aaa01dc8f8873509fe450c246849302de03640178161037e02bc0518b8300f60b8a057cb6b16ce3dfc5b440a3869e40247078dfb0d6a084c7154071970a01ec336402fa28600bc5648b1515e62d3c5828b3916822cbc0b2859705c100be83c91430e6a13bc038802f015e05947ed880d102e1d1c0c3807b15d2028c55f40af80762bea051c5c10bb901c60388b3a80ef0d64008801f05a6036c19780410aaa032c8f885cf0e6a13fc8a1848d0926143c0b780d90c7a02cc05880af014601dc54e40a38146295c52c817114b502be53180af0af607dc6fd40db86fe1cb41cd40d9840644cc8aa857d0d42112c36040d781a6336c8aa40d39a52474c730401f80220d642e7824d0e6a13fc287801f01aa072c06981c1144d03560658633096607145658abb01862ada065ca0f142a288c5068a110146289200fc01f008e032a00fc5cf0a52450c00f40d3838202ce51c8a370e3a02ca023c047037e1c344d889a101862692067c71d0065011e4c1898112ea1c74023401f932626144cd899d0c221c7400f40cb92de06fc4cf409381262632044ce991c9901fe10182010b121daa032c0b71056330c032884b011101f60e8809e808f25c4023896c80230d64008837d00fa08ac19e90b101b2162a03ec0cf00fa00441be8195049a0d6406580ad00fe03340698bd5183e3124632922306e207dc0af87c91bfa1eac7f2821f058a189414640d3819a0d3c5d88be7018630a2065c0cf00fa09341ac80cb0159033e008837d032a0d64134807d1442))) (q (q (ReplayFast.packedGroup 6 0xc48aa80488027225438f8ae1162e23a482f82d701ca01040098031040200e404c8e9e800324fc06580010326284c57b88c9118a2c1c06283670d362b8c0b18021006203b44898b03188a13cc0264001927e032c363855b069600543778041094a13ec00e903315a22334018803922aa00046a18397117d0076252855b15c22c5c47582d7006200e48aa80991a2200061c9838f000100565078a25142a0d9c3e882d708ca21bc0c4879920f60c3c0fb8a10801b003c008801d002a038c0f6800d1696021c5898b4d158e1b1c34d810c801b027400640158196022c01e8b03002a2c4a01ec08b038e2aec5659033157100760088525001e002c16980270e561d9c49c8ff5071e446c00e8087006f01e4000401d8ece0e3c395800b05a600dc00e8078806f000400ec0c106960372000c00300023ad410582131cf246e47a8400f80222b4c46888cf16422c8c00582d315f2285c584800f164a1c7c06281c715ce2af41c080ed006200740208463006e3f6a007cb210ece0e14035400b807a002c0078a3f039626da007c00f045200f4007800b008a011c03288d710a640c482f8bd880cb1574029800500ab293438e8a4e80a70d341a48bb2808f003c839800b0c65011601e800b002226e40e58a40807b002c568803d0452003a01ec00b001e00445698adf141e2b3c82f88d6802b40cc5a6400f801e002c00a81cb06a500ce1af80110e62008c01f8bc117620d2403c87c2802b002c0d7400f85b6002e005822900160d7c3988023001e005401f80ad00660054005835f0e62008c008803c8047129427d85470d2a43a425e86910976008a01ec03f00d90056005802d001e004401e805307220b3400a402d8e620d7c36e80410c52129427d85470d2a43a425e869100471bcc35c90b3230201547be85170c32404c0a88022802b005403f86c9008e0b64256816f008a059403a8d05005a0744666819105ce0122023ca2109d6011a029c00b0e620d7c1cd80b700a5011e023896a80bb019c5a6405380160d7c398839b06c200440078015071a413401e805d00ca014c16c406580161cc41af86dd008218a425284fb0a8e1a5487484bd0d221bcc35c90b30b763ebc8c080551efa1b3c0bf8797077e0192029c4ad02de014c27584ef1441017610182010afa004c03781f3011d014e3648045008e074407a40479442285407784811fa101164c6899912d61c84819403d80ba2d32019c34905b100be056834916d9005650b89051641003e005902b005d002e008800f002a0e44166800b0ece00cc02281cb031a2acc5398a8114c21b241a489088017002c00a8399219e01041668391001e1554008803d01060d3427f91f102de036402381cb0b9e143c2aa84ff01b2433c0b791f10aba0d340028041000e0704059905d0322479417380530e3a29d2029c1671c4e37ec7178e1d00a60a2416b8bf6808f157400290cf000e042c023905d23ca0c3438e89828107433c00385cf23e2143c04181c1012241748f281cb152229540678a76812313fc00381cb0165020e4f889d7069e1c743e1403d87221d9a00ac00f0016004439a803d002a00cc02281cb00b306345598a7315021b241a48839121245d4530808d146d011650589e7130240c44ef4033808a27ba00ac4ff0e6a001c83989390d3e009c90e8711065e47c4428816f0eda005405a80330692411201ec00b001e004401e80590122072c1a684ff0e6a001c2aa81c101060234197839b01b201040b781630586383c747816703ee2992041ca2b147228b469082d70fa61ef404188d681230044005800f007a0164363834d031a13fc39a80070aaa02440df80b9011a0cbc1cd852d01b201040b781611bf6028c0fb89d4812325cc4ba89830d3624240868971011a25b202cc059039613fc39a80070aaa299c0e08a2f011a0cbc06c804102de018a02cc4ff0e6a001c2aa897713ae057c0df89a7011a0cbc06c804102de028a01ec00b09fe1cd40078007002241cc49c869f004e4874388832f228647c4428804102de005401e807d069a01648eb9087103e097a03ec15b00c71014051403d807a042c1a68094802b18fc00a80a724ae0bca022c1cb151d00f64d381bf12ed00ce4f781c116f9003e005855500221cd427f800f07220b343b3832f23e20364020816f00662c8c5828a23007a00e40b28dfc8067001c04d80d520ba4794022803900fa00cc57b8063119500ce82f8ae3160e02fc019407d81760242022c07d15cd003e00587350022003c049808d065e0104259809b008a0294045ca25141a284c0458a14815f1c748194045808a285a049c00f001600442aa84ff0e6a0364003832f073601040b780930a59026e4c7809b12d5024e04980af01862c14511803d02ca37da061c07d017602fc0b2834b1c1d02fe38e8b0681771c7451240af9d363c0c0fb806280fb285c59280c31611003e00584ff0e6a004483989390d3e009c388832f228647c4020885100fa12cc40f800f013602960e28ab920be2aea04dc98d20be262a007c96b142228340078a1a81332bd40fb8b1681230344512408b8d360d92040c36d06ce2aea03fc01b06d62b9203eca17131e01160e28abc8073006c572836b162d00665738b0900360292005c01100160e441ca82cd003200e43b3807680731d9c04880808033002c16683950732) (ReplayFast.packedGroup 5 0x31aa009c4ff0e6a001c2aa907307062df406c807c801f13fc39a80070aaa31c45bb8c2f00c6023406c4009950e2a140048a88801b2be450b8b0916322c6c0b2817b004900262f380e8800710143ea400180160b4c008800106be000c004800f0e6200340568033008205bc00a834914e205840df802f00e600645f38329002500563988a8d189e05842488073003203cc5fd400f8006000401f800d86be1cc40114009800600048158009007e230c0018009007e0004423902b00160b4c008800d09220d24058400984460002001c009001600041af82d300062b74589800f158e2884398802d004601cc0b7801901e9003e0088b2116060b5c5a683670d361b240058107031e05f418987c50f961e6441981e503d221bc19591b10e0a188c01687611442016c41b4003801200440018ad315c22b4456787212066283a001c009001600041af82d300062bdc58b872100562854398802d004601cc0b2816f017a2b92001c0010016000c039800304ca00240058001001e00b402e84eb0a56020434d86c90e4243840ba846f08ee012c819909c801f004403540038012002c000835f05a60044001852d003d000e008800b05a60004004801506be005c398802302de0064162800f000500661008cd700de06d402b86b7012d003e16281f71d3637dc007872100bd00565738b25002a07dc39082c50726018200bc01b071a005400b8af515c62adc34d82d702fa1c8482b8312802f0e3400d81f7058a027a00acae7058a0062004c00b00020d7c16980110e4e211c352801515ba2c4c57882c503ee3a3c5898b2116060b5c0044015800240ac87f80010e4e211c352902b00160d7c169801100d600b4011800d19a200ac0b7800f01e6059484e4013858a37da007c1f714260b5c162800981123a3405490a4800300440008043001e00245e08bd717622edc8188a4a8013003c00080090022010c63e8cad189231948188aae80130044000800f002600540218077071e005c00280090e3a319a004c6c7031a002c0c882d3002200740bd8021248641d40768181004e24846258031229a021402080090ede13bc0b08814804f417c818804112ce00c2010cbf9058a028200ec18d14e22ac4484883924122fe200ac0110002010c0078017000a1c7463f40138026010c0278015037e23cc5b6401594e228d48e48ab08027010c248400f801e24fc292400f927200440008043002e002c169800d804e1cac3b38ff5071e446c01b4001801e002c1698011001a24fc000801316961c845a74013927e00040f680e30ab60d2c03c838f03220b9c0098add11ca2c4c5a6905f05ae0d9c0208cdd09f6)) (q (ReplayFast.packedGroup 3 0x118c0b79143045201042ae8003001200340b081bf002a004c00b8c37191a40c46284013837e004a00ac01300d2326a009c161069a0014707871d058a058c038400da28608a439a855d00b20d34002800d00261c7401a8aa680271c7454b400d8e3a2a7a004c009001a004c5978b051682179c1e190e2802713bc009807b07560054825802500a2204a00ac165007645da009cb31161602bc57d400f85a6207c1c1869f1fea06147c9825f04b6142c0639252801b2ce4586905f15f9002650d8a13144628640148a1c800705bc020800d0006002427781bf001e004c00a801780f600941d584cf1f3d00566368c2d0156) (ReplayFast.packedGroup 2 0x160b4c00880010aba001c19780410e6a173c11484ff228647c40b790690736144c246800f000600240068053000a01540b08e0f0cca197c3298e2b1c5a1bdc717400d94822ef45dd8f7f177d00265698a0f159e2b4482f8ade8007001c39a839b23e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28432 : (runProg 6 (evenMask 217) (s28432,get4 s28432 0) p28432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h56 h78 h84 h86 h92 h96 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u96 (R u92 Z1446 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1452 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1458 92) 96) 124)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z983 u84 84) u91 91),Z4889,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1887,Z5553,Z1887,Z1887⟩,⟨(R u113 Z2713 113),Z7211,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z164,(R Z3986 u84 84),Z164,Z164⟩,⟨Z1162,(R (R Z5000 u76 76) u91 91),Z1162,Z1162⟩,⟨(R u56 Z2069 56),Z5789,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2956,Z7483,Z2956,Z2956⟩⟩,⟨⟨Z350,(R Z4258 u84 84),Z350,Z350⟩,⟨Z1326,(R (R Z5121 u78 78) u90 90),Z1326,Z1326⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6742,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3235,Z7658,Z3235,Z3235⟩⟩,⟨⟨(R u107 Z556 107),(R Z4749 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u96 Z1606 96),Z5279,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2508 113),Z6947,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1063 u22 22),(R (R Z4916 u76 76) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1965,Z5580,Z1965,Z1965⟩,⟨(R u56 Z2793 56),Z7244,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4076 u76 76) u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1183,(R Z5036 u76 76),Z1183,Z1183⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5845,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7518,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4452 u90 90),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1487,(R Z5143 u78 78),Z1487,Z1487⟩,⟨(R u109 Z2325 109),Z6812,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u56 Z3272 56),Z7703,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z682 16),Z4770,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5328 u84 84) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2527 49),Z7004,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1130 86),(R (R Z4941 u76 76) u84 84),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1995,(R Z5637 u90 90),Z1995,Z1995⟩,⟨Z2839,Z7286,Z2839,Z2839⟩⟩,⟨⟨(R Z272 u22 22),(R Z4134 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1199,(R Z5065 u78 78),Z1199,Z1199⟩,⟨Z2206,Z6200,Z2206,Z2206⟩,⟨(R u124 Z3099 124),Z7561,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4552,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1515,(R Z5176 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2357 109),Z6860,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,Z7781,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z779 16),(R Z4797 u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1782,(R Z5368 u84 84),Z1782,Z1782⟩,⟨Z2575,Z7083,Z2575,Z2575⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1146 86),(R Z4977 u76 76),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2048,(R Z5696 u91 91),Z2048,Z2048⟩,⟨(R u56 Z2856 56),Z7433,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z322,(R Z4170 u78 78),Z322,Z322⟩,⟨Z1278,(R (R Z5087 u78 78) u84 84),Z1278,Z1278⟩,⟨(R u107 Z2235 107),Z6572,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3173,Z7604,Z3173,Z3173⟩⟩,⟨⟨Z472,Z4702,Z472,Z472⟩,⟨Z1572,Z5230,Z1572,Z1572⟩,⟨Z2456,Z6903,Z2456,Z2456⟩,⟨Z3385,Z7811,Z3385,Z3385⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4837 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,(R Z5513 u90 90),Z1862,Z1862⟩,⟨Z2628,Z7144,Z2628,Z2628⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z988 u91 91),Z4897,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u45 Z1898 45),Z5560,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),Z7218,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4044,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1166,(R Z5005 u76 76),Z1166,Z1166⟩,⟨Z2080,Z5806,Z2080,Z2080⟩,⟨(R Z2970 u60 60),Z7492,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z354,(R Z4308 u84 84),Z354,Z354⟩,⟨Z1371,(R (R Z5127 u78 78) u91 91),Z1371,Z1371⟩,⟨(R u45 Z2311 45),Z6779,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3241,Z7666,Z3241,Z3241⟩⟩,⟨⟨Z618,(R Z4754 u78 78),Z618,Z618⟩,⟨Z1613,Z5290,Z1613,Z1613⟩,⟨(R u113 Z2512 113),Z6958,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1068,(R Z4923 u76 76),Z1068,Z1068⟩,⟨Z1970,(R (R Z5593 u90 90) u91 91),Z1970,Z1970⟩,⟨Z2804,Z7258,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z232 65),(R Z4092 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R Z5042 u76 76),Z1187,Z1187⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5856,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7532,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u16 Z371 16),(R Z4488 u91 91),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1491,(R Z5158 u78 78),Z1491,Z1491⟩,⟨Z2329,Z6828,Z2329,Z2329⟩,⟨(R u124 Z3296 124),Z7711,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z696,Z4776,Z696,Z696⟩,⟨Z1731,(R Z5338 u84 84),Z1731,Z1731⟩,⟨(R u49 Z2531 49),Z7013,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1134 86),(R (R Z4946 u76 76) u84 84),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z2020,(R Z5645 u90 90),Z2020,Z2020⟩,⟨(R u56 Z2844 56),Z7291,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z286,(R (R Z4140 u78 78) u90 90),Z286,Z286⟩,⟨(R u56 Z1220 56),(R Z5071 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u43 Z2216 43),Z6316,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3121 45),Z7570,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z404 u80 80),Z4620,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1525,(R Z5182 u78 78),Z1525,Z1525⟩,⟨(R u109 Z2363 109),Z6870,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,Z7786,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z786 16),Z4815,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u107 Z1815 107),(R Z5392 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2590 49),Z7098,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1150,(R (R Z4982 u76 76) u90 90),Z1150,Z1150⟩,⟨(R u56 Z2052 56),Z5719,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2860 56),Z7443,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z331,(R Z4186 u78 78),Z331,Z331⟩,⟨(R (R Z1302 u90 90) u91 91),(R Z5106 u78 78),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨(R u107 Z2241 107),Z6594,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3182,Z7634,Z3182,Z3182⟩⟩,⟨⟨Z484,Z4732,Z484,Z484⟩,⟨Z1586,(R Z5239 u90 90),Z1586,Z1586⟩,⟨(R Z2485 u80 80),Z6909,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3415,Z7841,Z3415,Z3415⟩⟩,⟨⟨(R Z905 u22 22),(R Z4848 u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1873,(R Z5521 u91 91),Z1873,Z1873⟩,⟨(R u124 Z2662 124),Z7191,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R Z4907 u76 76) u78 78),Z995,Z995⟩,⟨(R u109 Z1931 109),Z5566,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2748 56),Z7230,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4054 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1175,(R Z5011 u76 76),Z1175,Z1175⟩,⟨Z2090,Z5822,Z2090,Z2090⟩,⟨Z2978,Z7504,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z358 16),Z4402,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1382 u28 28),(R (R Z5132 u78 78) u91 91),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2315 109),Z6788,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z7682,Z3258,Z3258⟩⟩,⟨⟨(R u109 Z657 109),(R Z4759 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u96 (R u92 Z1656 92) 96),Z5297,(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨(R u113 Z2516 113),Z6978,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3495⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R u86 Z1122 86),(R Z4929 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1982,(R Z5603 u90 90),Z1982,Z1982⟩,⟨Z2830,Z7263,Z2830,Z2830⟩⟩,⟨⟨Z247,(R Z4102 u76 76),Z247,Z247⟩,⟨Z1191,(R Z5050 u76 76),Z1191,Z1191⟩,⟨Z2176,Z5984,Z2176,Z2176⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7536,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z383,(R Z4496 u91 91),Z383,Z383⟩,⟨Z1498,(R Z5164 u78 78),Z1498,Z1498⟩,⟨(R u45 Z2333 45),Z6849,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u96 Z3303 96) 124),Z7732,(R u124 (R u96 Z3303 96) 124),(R u124 (R u96 Z3303 96) 124)⟩⟩,⟨⟨Z764,Z4783,Z764,Z764⟩,⟨Z1755,(R (R Z5347 u84 84) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z7035,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1138 86),(R (R Z4966 u76 76) u90 90),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2029,(R Z5678 u91 91),Z2029,Z2029⟩,⟨(R u56 Z2848 56),Z7406,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨Z300,(R Z4148 u78 78),Z300,Z300⟩,⟨(R u96 Z1235 96),(R (R (R Z5076 u78 78) u84 84) u91 91),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u43 Z2224 43),Z6368,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3141 109),Z7584,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u65 Z434 65),Z4648,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1540 u22 22) u32 32),(R Z5194 u84 84),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6875,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,Z7790,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z795 16),Z4824,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1833,(R Z5403 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z7114,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,(R (R Z4986 u76 76) u90 90),Z1154,Z1154⟩,⟨(R u56 Z2059 56),Z5730,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2893,Z7456,Z2893,Z2893⟩⟩,⟨⟨Z336,Z4212,Z336,Z336⟩,⟨Z1312,(R Z5110 u78 78),Z1312,Z1312⟩,⟨(R u43 Z2247 43),Z6599,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3206,Z7640,Z3206,Z3206⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4737 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1590,(R Z5246 u90 90),Z1590,Z1590⟩,⟨(R u49 Z2492 49),Z6934,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3433⟩,⟨⟨(R u86 Z928 86),Z4858,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨Z1879,(R Z5526 u91 91),Z1879,Z1879⟩,⟨(R u49 Z2682 49),Z7198,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,(R (R Z4912 u76 76) u78 78),Z1002,Z1002⟩,⟨Z1956,Z5572,Z1956,Z1956⟩,⟨(R u86 Z2780 86),Z7236,(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4068 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1179,(R Z5030 u76 76),Z1179,Z1179⟩,⟨(R Z2099 u120 120),Z5830,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2997 u90 90),Z7510,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z363,(R (R Z4424 u90 90) u91 91),Z363,Z363⟩,⟨Z1467,(R Z5139 u78 78),Z1467,Z1467⟩,⟨(R u109 Z2321 109),Z6800,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z7697,Z3263,Z3263⟩⟩,⟨⟨(R u109 Z664 109),(R Z4763 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u96 (R u92 Z1669 92) 96),Z5305,(R u96 (R u92 Z1669 92) 96),(R u96 (R u92 Z1669 92) 96)⟩,⟨(R u113 Z2521 113),Z6984,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1126 86),(R Z4936 u76 76),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1991,(R Z5624 u90 90),Z1991,Z1991⟩,⟨(R Z2835 u120 120),Z7270,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4122 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1195,(R (R Z5060 u78 78) u90 90),Z1195,Z1195⟩,⟨Z2202,Z6066,Z2202,Z2202⟩,⟨(R u124 Z3095 124),Z7543,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z391,Z4532,Z391,Z391⟩,⟨Z1507,(R Z5170 u78 78),Z1507,Z1507⟩,⟨(R u45 Z2337 45),Z6853,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z7775,Z3319,Z3319⟩⟩,⟨⟨(R Z774 u80 80),(R Z4788 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1778,(R (R Z5362 u84 84) u91 91),Z1778,Z1778⟩,⟨(R u113 Z2555 113),Z7073,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3557⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u86 Z1142 86),(R Z4971 u76 76),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2043,(R Z5685 u91 91),Z2043,Z2043⟩,⟨(R u56 Z2852 56),Z7425,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z315,(R Z4166 u78 78),Z315,Z315⟩,⟨Z1260,(R (R Z5081 u78 78) u84 84),Z1260,Z1260⟩,⟨(R u107 Z2230 107),Z6476,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),Z7600,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z459,Z4674,Z459,Z459⟩,⟨(R u96 (R u86 Z1547 86) 96),(R Z5203 u84 84),(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6890,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3376,Z7795,Z3376,Z3376⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4830 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,(R Z5417 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7137,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3598⟩⟩,⟨⟨⟨Z160,(R Z3976 u76 76),Z160,Z160⟩,⟨Z1158,(R (R Z4993 u76 76) u91 91),Z1158,Z1158⟩,⟨Z2064,Z5741,Z2064,Z2064⟩,⟨(R u113 Z2937 113),Z7460,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z344,Z4236,Z344,Z344⟩,⟨Z1316,(R (R Z5116 u78 78) u90 90),Z1316,Z1316⟩,⟨(R u107 Z2270 107),Z6719,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,Z7654,Z3211,Z3211⟩⟩,⟨⟨(R u43 Z519 43),(R Z4742 u76 76),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1596 u32 32),Z5262,(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u49 Z2499 49),Z6941,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3452⟩,⟨⟨Z957,Z4876,Z957,Z957⟩,⟨Z1883,Z5536,Z1883,Z1883⟩,⟨(R u49 Z2694 49),Z7204,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z984 u84 84) u91 91),Z4892,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1888,Z5557,Z1888,Z1888⟩,⟨(R u113 Z2714 113),Z7212,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z165,(R Z3988 u84 84),Z165,Z165⟩,⟨Z1163,(R (R Z5001 u76 76) u91 91),Z1163,Z1163⟩,⟨Z2076,Z5795,Z2076,Z2076⟩,⟨Z2963,Z7485,Z2963,Z2963⟩⟩,⟨⟨Z351,(R (R Z4264 u84 84) u90 90),Z351,Z351⟩,⟨Z1327,(R (R Z5122 u78 78) u90 90),Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z6755,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3236,Z7659,Z3236,Z3236⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4750 u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u96 Z1607 96),Z5283,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2509 113),Z6950,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1064 u22 22),(R (R Z4919 u76 76) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1966,Z5586,Z1966,Z1966⟩,⟨(R u56 Z2795 56),Z7246,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4078 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1184,(R Z5037 u76 76),Z1184,Z1184⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5846,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3037 107),Z7519,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4468 u90 90),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1488,(R Z5146 u78 78),Z1488,Z1488⟩,⟨(R u109 Z2326 109),Z6820,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u56 Z3278 56),Z7704,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4771 u90 90),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5329 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2528 49),Z7005,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1131 86),(R (R Z4943 u76 76) u84 84),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1996,(R Z5638 u90 90),Z1996,Z1996⟩,⟨(R u56 Z2841 56),Z7287,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4136 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1207,(R Z5066 u78 78),Z1207,Z1207⟩,⟨(R u43 Z2212 43),Z6296,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3105,Z7562,Z3105,Z3105⟩⟩,⟨⟨(R Z401 u80 80),Z4592,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1516,(R Z5177 u78 78),Z1516,Z1516⟩,⟨(R u109 Z2358 109),Z6862,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,Z7782,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z781 16),(R Z4798 u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u43 Z1789 43),(R Z5372 u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z7086,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1147 86),(R Z4978 u76 76),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2049,(R Z5697 u91 91),Z2049,Z2049⟩,⟨(R u56 Z2857 56),Z7435,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z323,(R Z4171 u78 78),Z323,Z323⟩,⟨Z1279,(R (R Z5102 u78 78) u90 90),Z1279,Z1279⟩,⟨(R u107 Z2236 107),Z6574,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3176,Z7607,Z3176,Z3176⟩⟩,⟨⟨Z474,Z4704,Z474,Z474⟩,⟨Z1583,Z5233,Z1583,Z1583⟩,⟨Z2482,Z6905,Z2482,Z2482⟩,⟨Z3386,Z7812,Z3386,Z3386⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4843 u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1863,(R Z5514 u90 90),Z1863,Z1863⟩,⟨(R u56 Z2634 56),Z7149,(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3686,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z990,Z4903,Z990,Z990⟩,⟨(R u45 Z1899 45),Z5561,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2726 113),Z7225,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4048,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1167,(R Z5006 u76 76),Z1167,Z1167⟩,⟨Z2082,Z5809,Z2082,Z2082⟩,⟨Z2971,Z7500,Z2971,Z2971⟩⟩,⟨⟨(R u16 Z355 16),(R Z4376 u91 91),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1374,(R (R Z5129 u78 78) u91 91),Z1374,Z1374⟩,⟨(R u45 Z2312 45),Z6781,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3246,Z7672,Z3246,Z3246⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4755 u78 78) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1614,Z5291,Z1614,Z1614⟩,⟨(R u113 Z2513 113),Z6971,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1070 86),(R (R Z4924 u76 76) u90 90),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1975,(R (R Z5596 u90 90) u91 91),Z1975,Z1975⟩,⟨Z2807,Z7260,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z233 65),(R Z4096 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1188,(R Z5045 u76 76),Z1188,Z1188⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5862,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3083 124),Z7533,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z372,(R Z4490 u91 91),Z372,Z372⟩,⟨Z1492,(R Z5159 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2330 45),Z6831,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u96 Z3297 96) 124),Z7718,(R u124 (R u96 Z3297 96) 124),(R u124 (R u96 Z3297 96) 124)⟩⟩,⟨⟨Z724,Z4778,Z724,Z724⟩,⟨Z1742,(R Z5339 u84 84),Z1742,Z1742⟩,⟨(R u49 Z2532 49),Z7015,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1135 86),(R (R Z4947 u76 76) u84 84),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z2021,(R Z5646 u90 90),Z2021,Z2021⟩,⟨(R u56 Z2845 56),Z7292,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4142 u78 78) u91 91),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R (R Z1222 u22 22) u32 32),(R Z5072 u78 78),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,⟨(R u43 Z2217 43),Z6332,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3134 109),Z7577,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z405 u80 80),Z4626,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1526,(R Z5185 u78 78),Z1526,Z1526⟩,⟨(R Z2381 u78 78),Z6871,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3352,Z7787,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z788 16),Z4818,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u107 Z1818 107),(R Z5395 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2591 49),Z7107,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R (R Z4983 u76 76) u90 90),Z1151,Z1151⟩,⟨Z2054,Z5723,Z2054,Z2054⟩,⟨(R u56 Z2861 56),Z7453,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z333,(R Z4188 u78 78),Z333,Z333⟩,⟨(R (R Z1304 u90 90) u91 91),(R Z5107 u78 78),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u43 Z2243 43),Z6596,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3183,Z7635,Z3183,Z3183⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4733 u76 76) u78 78),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1587,(R Z5240 u90 90),Z1587,Z1587⟩,⟨(R Z2486 u80 80),Z6912,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3417,Z7849,Z3417,Z3417⟩⟩,⟨⟨(R Z906 u22 22),Z4853,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1875,(R Z5523 u91 91),Z1875,Z1875⟩,⟨(R u124 Z2668 124),Z7193,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R (R (R Z4908 u76 76) u78 78) u90 90),Z996,Z996⟩,⟨Z1939,Z5567,Z1939,Z1939⟩,⟨(R Z2759 u22 22),Z7233,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4056 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1176,(R Z5023 u76 76),Z1176,Z1176⟩,⟨Z2093,Z5823,Z2093,Z2093⟩,⟨(R u124 Z2983 124),Z7507,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z359,Z4404,Z359,Z359⟩,⟨(R Z1383 u28 28),(R (R Z5133 u78 78) u91 91),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2316 109),Z6790,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3260,Z7685,Z3260,Z3260⟩⟩,⟨⟨(R u109 Z659 109),(R Z4760 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u96 (R u92 Z1658 92) 96),Z5298,(R u96 (R u92 Z1658 92) 96),(R u96 (R u92 Z1658 92) 96)⟩,⟨(R u113 Z2517 113),Z6979,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1123 86),(R Z4931 u76 76),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1985,(R Z5606 u90 90),Z1985,Z1985⟩,⟨Z2831,Z7264,Z2831,Z2831⟩⟩,⟨⟨Z251,(R Z4104 u76 76),Z251,Z251⟩,⟨Z1192,(R Z5056 u76 76),Z1192,Z1192⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨(R u124 Z3092 124),Z7537,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z385,(R Z4508 u91 91),Z385,Z385⟩,⟨Z1503,(R Z5165 u78 78),Z1503,Z1503⟩,⟨(R u45 Z2334 45),Z6850,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u96 Z3306 96),Z7771,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z767,(R Z4785 u84 84),Z767,Z767⟩,⟨Z1756,(R (R Z5350 u84 84) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z7041,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1139 86),(R (R Z4967 u76 76) u91 91),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2032,(R Z5679 u91 91),Z2032,Z2032⟩,⟨(R u56 Z2849 56),Z7407,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨Z308,(R Z4160 u78 78),Z308,Z308⟩,⟨(R u96 (R u86 Z1241 86) 96),(R (R Z5077 u78 78) u84 84),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨(R u43 Z2225 43),Z6384,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3143 109),Z7597,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R Z5195 u84 84) u90 90),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6884,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3372,Z7791,Z3372,Z3372⟩⟩,⟨⟨(R (R u16 Z798 16) u32 32),Z4825,(R (R u16 Z798 16) u32 32),(R (R u16 Z798 16) u32 32)⟩,⟨Z1837,(R Z5406 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7117,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1155,(R (R Z4989 u76 76) u90 90),Z1155,Z1155⟩,⟨Z2060,Z5732,Z2060,Z2060⟩,⟨(R u49 Z2902 49),Z7457,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z340,Z4220,Z340,Z340⟩,⟨Z1313,(R Z5113 u78 78),Z1313,Z1313⟩,⟨(R u43 Z2249 43),Z6600,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3207,Z7642,Z3207,Z3207⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4738 u76 76) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1591,(R Z5252 u91 91),Z1591,Z1591⟩,⟨(R u49 Z2493 49),Z6935,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3436⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4868,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1880,(R Z5527 u91 91),Z1880,Z1880⟩,⟨(R u49 Z2686 49),Z7200,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,(R (R Z4913 u76 76) u78 78),Z1005,Z1005⟩,⟨Z1959,Z5575,Z1959,Z1959⟩,⟨(R Z2781 u120 120),Z7237,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z4070 u76 76) u90 90),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1180,(R Z5031 u76 76),Z1180,Z1180⟩,⟨(R Z2100 u120 120),Z5837,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3018 43),Z7511,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4428 u90 90),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1468,(R Z5140 u78 78),Z1468,Z1468⟩,⟨(R u109 Z2322 109),Z6801,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3264,Z7700,Z3264,Z3264⟩⟩,⟨⟨(R Z665 u78 78),(R Z4766 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u96 (R Z1675 u80 80) 96),Z5306,(R u96 (R Z1675 u80 80) 96),(R u96 (R Z1675 u80 80) 96)⟩,⟨(R u49 Z2523 49),Z6988,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1127 86),(R (R Z4938 u76 76) u84 84),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1992,(R Z5630 u90 90),Z1992,Z1992⟩,⟨(R Z2836 u120 120),Z7271,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z269,(R Z4124 u78 78),Z269,Z269⟩,⟨Z1196,(R (R Z5061 u78 78) u91 91),Z1196,Z1196⟩,⟨Z2203,Z6134,Z2203,Z2203⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7545,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z392,Z4534,Z392,Z392⟩,⟨Z1509,(R Z5171 u78 78),Z1509,Z1509⟩,⟨(R u45 Z2338 45),Z6854,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3321,Z7776,Z3321,Z3321⟩⟩,⟨⟨(R Z775 u80 80),(R Z4791 u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1779,(R Z5364 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2556 113),Z7074,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1143 86),(R Z4972 u76 76),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2044,(R Z5686 u91 91),Z2044,Z2044⟩,⟨(R u56 Z2853 56),Z7429,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z318,(R Z4167 u78 78),Z318,Z318⟩,⟨Z1267,(R (R Z5082 u78 78) u84 84),Z1267,Z1267⟩,⟨(R u107 Z2232 107),Z6490,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),Z7601,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z463,Z4676,Z463,Z463⟩,⟨(R u96 Z1549 96),(R Z5206 u84 84),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6892,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3378,Z7796,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4832 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1856,(R (R Z5509 u90 90) u91 91),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z7139,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3601⟩⟩,⟨⟨⟨Z161,(R Z3978 u78 78),Z161,Z161⟩,⟨Z1159,(R (R Z4994 u76 76) u91 91),Z1159,Z1159⟩,⟨(R u56 Z2065 56),Z5742,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2942,Z7465,Z2942,Z2942⟩⟩,⟨⟨Z346,Z4246,Z346,Z346⟩,⟨Z1317,(R (R Z5118 u78 78) u90 90),Z1317,Z1317⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6722,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3220,Z7655,Z3220,Z3220⟩⟩,⟨⟨(R u43 Z522 43),(R Z4743 u76 76),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u96 Z1600 96),Z5263,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u49 Z2505 49),Z6942,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3454⟩,⟨⟨Z958,Z4878,Z958,Z958⟩,⟨Z1884,Z5537,Z1884,Z1884⟩,⟨(R u49 Z2700 49),Z7206,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z985 u84 84),Z4893,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1889,Z5558,Z1889,Z1889⟩,⟨(R u113 Z2718 113),Z7213,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z174,Z4020,Z174,Z174⟩,⟨Z1164,(R Z5003 u76 76),Z1164,Z1164⟩,⟨Z2077,Z5801,Z2077,Z2077⟩,⟨Z2965,Z7487,Z2965,Z2965⟩⟩,⟨⟨Z352,(R Z4288 u84 84),Z352,Z352⟩,⟨(R Z1330 u28 28),(R (R Z5125 u78 78) u90 90),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2300 45),Z6756,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3237,Z7663,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z576 16),(R Z4751 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u96 Z1608 96),Z5284,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2510 113),Z6955,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3738,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1065 u22 22),(R (R Z4920 u76 76) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1967,(R (R Z5587 u90 90) u91 91),Z1967,Z1967⟩,⟨(R u56 Z2796 56),Z7247,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4080 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1185,(R Z5040 u76 76),Z1185,Z1185⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5852,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),Z7521,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z369,(R Z4480 u91 91),Z369,Z369⟩,⟨Z1489,(R Z5147 u78 78),Z1489,Z1489⟩,⟨(R u109 Z2327 109),Z6823,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3291 124),Z7706,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4772 u91 91),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5331 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2529 49),Z7008,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1132 86),(R (R Z4944 u76 76) u84 84),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z2017,(R Z5641 u90 90),Z2017,Z2017⟩,⟨(R u56 Z2842 56),Z7288,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4138 u78 78) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u56 Z1208 56),(R Z5067 u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u43 Z2213 43),Z6304,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3108 45),Z7563,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z402,Z4600,Z402,Z402⟩,⟨Z1517,(R Z5178 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2360 109),Z6863,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z7783,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z782 16),(R Z4813 u90 90),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u43 Z1792 43),(R Z5384 u84 84),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),Z7091,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R (R (R Z4979 u76 76) u90 90) u91 91),Z1148,Z1148⟩,⟨Z2050,(R Z5700 u91 91),Z2050,Z2050⟩,⟨(R u56 Z2858 56),Z7436,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z328,(R Z4172 u78 78),Z328,Z328⟩,⟨Z1299,(R (R Z5103 u78 78) u91 91),Z1299,Z1299⟩,⟨(R u107 Z2239 107),Z6576,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3179,Z7608,Z3179,Z3179⟩⟩,⟨⟨Z475,Z4706,Z475,Z475⟩,⟨Z1584,(R Z5236 u90 90),Z1584,Z1584⟩,⟨(R Z2483 u80 80),Z6906,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3388,Z7816,Z3388,Z3388⟩⟩,⟨⟨Z898,(R Z4844 u91 91),Z898,Z898⟩,⟨Z1866,(R Z5515 u90 90),Z1866,Z1866⟩,⟨(R u56 Z2635 56),Z7171,(R u56 Z2635 56),(R u56 Z2635 56)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z992,(R (R Z4904 u76 76) u78 78),Z992,Z992⟩,⟨Z1913,Z5564,Z1913,Z1913⟩,⟨Z2734,Z7227,Z2734,Z2734⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4050 u76 76) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1170,(R Z5007 u76 76),Z1170,Z1170⟩,⟨Z2084,Z5816,Z2084,Z2084⟩,⟨(R u124 Z2973 124),Z7501,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z356,Z4392,Z356,Z356⟩,⟨Z1377,(R (R Z5130 u78 78) u91 91),Z1377,Z1377⟩,⟨(R u109 Z2313 109),Z6784,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3248,Z7673,Z3248,Z3248⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4756 u78 78) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1624 u91 91),Z5292,(R Z1624 u91 91),(R Z1624 u91 91)⟩,⟨(R u113 Z2514 113),Z6973,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1076 86),(R (R Z4925 u76 76) u91 91),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1980,(R Z5599 u90 90),Z1980,Z1980⟩,⟨Z2827,Z7261,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z237 65),(R Z4098 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1189,(R Z5046 u76 76),Z1189,Z1189⟩,⟨Z2155,Z5868,Z2155,Z2155⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7534,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z380,(R Z4492 u91 91),Z380,Z380⟩,⟨Z1493,(R Z5160 u78 78),Z1493,Z1493⟩,⟨(R u45 Z2331 45),Z6833,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u96 Z3300 96),Z7726,(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u16 Z732 16),Z4779,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1743,(R (R (R Z5340 u84 84) u90 90) u91 91),Z1743,Z1743⟩,⟨(R u113 Z2549 113),Z7031,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1136 86),(R (R Z4950 u76 76) u84 84),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z2025,(R Z5652 u90 90),Z2025,Z2025⟩,⟨(R u56 Z2846 56),Z7399,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4144 u78 78) u91 91),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u96 (R u86 Z1229 86) 96),(R (R Z5074 u78 78) u84 84),(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨(R u43 Z2222 43),Z6356,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3137 109),Z7579,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z406,Z4628,Z406,Z406⟩,⟨Z1529,(R Z5186 u78 78),Z1529,Z1529⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6872,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3353,Z7788,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z790 16),Z4820,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u107 Z1827 107),(R Z5396 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z7109,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1152,(R (R Z4984 u76 76) u90 90),Z1152,Z1152⟩,⟨(R u56 Z2055 56),Z5724,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2864 56),Z7454,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z334,Z4198,Z334,Z334⟩,⟨(R Z1305 u90 90),(R Z5108 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2244 43),Z6597,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3201,Z7638,Z3201,Z3201⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4734 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1588,(R Z5242 u90 90),Z1588,Z1588⟩,⟨(R u49 Z2490 49),Z6913,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3418,Z7850,Z3418,Z3418⟩⟩,⟨⟨Z907,Z4854,Z907,Z907⟩,⟨Z1876,(R Z5524 u91 91),Z1876,Z1876⟩,⟨(R (R Z2677 u84 84) u120 120),Z7196,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R (R (R Z4909 u76 76) u78 78) u91 91),Z999,Z999⟩,⟨Z1943,Z5570,Z1943,Z1943⟩,⟨(R u86 Z2769 86),Z7234,(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨Z194,(R (R Z4060 u76 76) u84 84),Z194,Z194⟩,⟨Z1177,(R Z5027 u76 76),Z1177,Z1177⟩,⟨(R Z2096 u120 120),Z5826,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z2984 124),Z7508,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z360,Z4416,Z360,Z360⟩,⟨(R Z1385 u28 28),(R (R Z5136 u78 78) u91 91),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2317 109),Z6794,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3261,Z7686,Z3261,Z3261⟩⟩,⟨⟨(R u109 Z660 109),(R Z4761 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u96 (R u92 Z1662 92) 96),Z5301,(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨(R u113 Z2518 113),Z6981,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1124 86),(R Z4932 u76 76),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1986,(R Z5607 u90 90),Z1986,Z1986⟩,⟨Z2833,Z7268,Z2833,Z2833⟩⟩,⟨⟨Z260,(R Z4116 u76 76),Z260,Z260⟩,⟨Z1193,(R (R Z5057 u78 78) u84 84),Z1193,Z1193⟩,⟨Z2178,Z6008,Z2178,Z2178⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7538,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z386,(R Z4512 u91 91),Z386,Z386⟩,⟨Z1504,(R Z5166 u78 78),Z1504,Z1504⟩,⟨(R u45 Z2335 45),Z6851,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R u96 Z3309 96) 124),Z7772,(R u124 (R u96 Z3309 96) 124),(R u124 (R u96 Z3309 96) 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4786 u84 84) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1768,(R (R Z5352 u84 84) u91 91),Z1768,Z1768⟩,⟨(R u113 Z2553 113),Z7070,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1140 86),(R Z4968 u76 76),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2038,(R Z5681 u91 91),Z2038,Z2038⟩,⟨(R u56 Z2850 56),Z7408,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z309,(R Z4164 u78 78),Z309,Z309⟩,⟨Z1254,(R (R Z5079 u78 78) u84 84),Z1254,Z1254⟩,⟨(R u107 Z2228 107),Z6458,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),Z7598,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u65 Z446 65),Z4656,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1544 u22 22),(R (R Z5196 u84 84) u91 91),(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6886,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3373,Z7793,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4826 u90 90) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R Z5410 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z7119,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3595⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,⟨Z1156,(R (R Z4990 u76 76) u90 90),Z1156,Z1156⟩,⟨(R u56 Z2061 56),Z5737,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2928 113),Z7458,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z341,Z4224,Z341,Z341⟩,⟨Z1314,(R Z5114 u78 78),Z1314,Z1314⟩,⟨(R u43 Z2251 43),Z6697,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3208,Z7652,Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4739 u76 76) u91 91),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1592,(R Z5253 u91 91),Z1592,Z1592⟩,⟨(R u49 Z2495 49),Z6937,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3437⟩,⟨⟨Z936,Z4869,Z936,Z936⟩,⟨Z1881,(R Z5530 u91 91),Z1881,Z1881⟩,⟨(R u49 Z2687 49),Z7201,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,(R (R Z4914 u76 76) u78 78),Z1008,Z1008⟩,⟨Z1962,Z5576,Z1962,Z1962⟩,⟨Z2787,Z7239,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4072 u76 76) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,(R Z5034 u76 76),Z1181,Z1181⟩,⟨(R Z2101 u120 120),Z5841,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7513,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z365,(R Z4444 u90 90),Z365,Z365⟩,⟨Z1471,(R Z5141 u78 78),Z1471,Z1471⟩,⟨(R u109 Z2323 109),Z6803,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u56 Z3266 56),Z7701,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z676,(R Z4767 u78 78),Z676,Z676⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5312,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),Z7002,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1128 86),(R (R (R Z4939 u76 76) u84 84) u90 90),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1993,(R Z5631 u90 90),Z1993,Z1993⟩,⟨(R Z2837 u120 120),Z7277,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4128 u78 78) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1197,(R Z5062 u78 78),Z1197,Z1197⟩,⟨Z2204,Z6174,Z2204,Z2204⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7556,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z395,Z4536,Z395,Z395⟩,⟨Z1513,(R Z5172 u78 78),Z1513,Z1513⟩,⟨(R u45 Z2339 45),Z6855,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3322,Z7778,Z3322,Z3322⟩⟩,⟨⟨Z776,(R Z4793 u84 84),Z776,Z776⟩,⟨Z1780,(R Z5365 u84 84),Z1780,Z1780⟩,⟨(R u113 Z2557 113),Z7077,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1144 86),(R Z4973 u76 76),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2046,(R Z5692 u91 91),Z2046,Z2046⟩,⟨(R u56 Z2854 56),Z7430,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z320,(R Z4168 u78 78),Z320,Z320⟩,⟨Z1275,(R (R Z5083 u78 78) u84 84),Z1275,Z1275⟩,⟨(R u107 Z2233 107),Z6502,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,Z7602,Z3158,Z3158⟩⟩,⟨⟨Z469,Z4688,Z469,Z469⟩,⟨(R u86 Z1554 86),(R Z5207 u84 84),(R u86 Z1554 86),(R u86 Z1554 86)⟩,⟨Z2435,Z6893,Z2435,Z2435⟩,⟨Z3380,Z7800,Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4833 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R Z5510 u90 90),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7140,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3602⟩⟩,⟨⟨⟨Z162,(R Z3980 u78 78),Z162,Z162⟩,⟨Z1160,(R (R Z4996 u76 76) u91 91),Z1160,Z1160⟩,⟨(R u56 Z2066 56),Z5745,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2946,Z7467,Z2946,Z2946⟩⟩,⟨⟨Z347,Z4248,Z347,Z347⟩,⟨Z1324,(R (R Z5119 u78 78) u90 90),Z1324,Z1324⟩,⟨(R u107 Z2273 107),Z6725,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3232,Z7656,Z3232,Z3232⟩⟩,⟨⟨(R u43 Z531 43),(R Z4745 u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u96 Z1601 96),Z5266,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2506 113),Z6944,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3456⟩,⟨⟨Z959,Z4882,Z959,Z959⟩,⟨Z1885,Z5540,Z1885,Z1885⟩,⟨(R u113 Z2708 113),Z7207,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z986 u84 84) u91 91),Z4896,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u45 Z1892 45),Z5559,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z7214,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z180,Z4032,Z180,Z180⟩,⟨Z1165,(R Z5004 u76 76),Z1165,Z1165⟩,⟨Z2079,Z5805,Z2079,Z2079⟩,⟨(R Z2968 u60 60),Z7488,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z353,(R Z4296 u84 84),Z353,Z353⟩,⟨(R Z1333 u28 28),(R (R Z5126 u78 78) u90 90),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2309 45),Z6758,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3239,Z7664,Z3239,Z3239⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4752 u78 78) u84 84),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1612,Z5286,Z1612,Z1612⟩,⟨(R u113 Z2511 113),Z6956,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1067 u22 22),(R (R Z4921 u76 76) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1969,(R (R Z5592 u90 90) u91 91),Z1969,Z1969⟩,⟨(R u56 Z2797 56),Z7257,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4088 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1186,(R Z5041 u76 76),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5855,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3080 124),Z7531,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u16 Z370 16),(R Z4484 u91 91),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1490,(R Z5157 u78 78),Z1490,Z1490⟩,⟨(R u109 Z2328 109),Z6824,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u96 Z3294 96),Z7708,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z688,Z4773,Z688,Z688⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5335 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2530 49),Z7012,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1133 86),(R (R Z4945 u76 76) u84 84),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2018,(R Z5642 u90 90),Z2018,Z2018⟩,⟨(R u56 Z2843 56),Z7289,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4139 u78 78) u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u56 Z1211 56),(R Z5068 u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u43 Z2214 43),Z6314,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3115 45),Z7569,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z403 u80 80),Z4616,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1519,(R Z5181 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2361 109),Z6869,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3339,Z7784,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z784 16),(R Z4814 u91 91),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u43 Z1793 43),(R Z5391 u84 84),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2588 49),Z7094,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,(R (R Z4980 u76 76) u90 90),Z1149,Z1149⟩,⟨Z2051,(R Z5701 u91 91),Z2051,Z2051⟩,⟨(R u56 Z2859 56),Z7442,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z330,(R Z4184 u78 78),Z330,Z330⟩,⟨(R (R Z1301 u90 90) u91 91),(R Z5104 u78 78),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨(R u107 Z2240 107),Z6582,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3181,Z7611,Z3181,Z3181⟩⟩,⟨⟨Z478,Z4708,Z478,Z478⟩,⟨Z1585,(R Z5238 u90 90),Z1585,Z1585⟩,⟨(R Z2484 u80 80),Z6908,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3412,Z7827,Z3412,Z3412⟩⟩,⟨⟨(R Z904 u22 22),(R Z4847 u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1869,(R Z5516 u90 90),Z1869,Z1869⟩,⟨(R u56 Z2647 56),Z7190,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z993,(R (R (R Z4905 u76 76) u78 78) u84 84),Z993,Z993⟩,⟨(R u109 Z1918 109),Z5565,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2736 56),Z7229,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4052 u76 76) u78 78),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1173,(R Z5010 u76 76),Z1173,Z1173⟩,⟨Z2088,Z5818,Z2088,Z2088⟩,⟨(R u124 Z2975 124),Z7503,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z357,Z4400,Z357,Z357⟩,⟨(R Z1381 u28 28),(R (R Z5131 u78 78) u91 91),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2314 109),Z6787,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3252,Z7679,Z3252,Z3252⟩⟩,⟨⟨(R u45 Z634 45),(R Z4757 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u96 (R u92 Z1652 92) 96),Z5296,(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨(R u113 Z2515 113),Z6974,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R Z4926 u76 76),Z1094,Z1094⟩,⟨Z1981,(R Z5600 u90 90),Z1981,Z1981⟩,⟨Z2828,Z7262,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z239 65),(R Z4100 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1190,(R Z5049 u76 76),Z1190,Z1190⟩,⟨Z2175,Z5972,Z2175,Z2175⟩,⟨(R u124 Z3089 124),Z7535,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z382,(R Z4494 u91 91),Z382,Z382⟩,⟨Z1497,(R Z5163 u78 78),Z1497,Z1497⟩,⟨(R u45 Z2332 45),Z6848,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3302 124),Z7727,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z750,Z4782,Z750,Z750⟩,⟨Z1754,(R (R Z5341 u84 84) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z7032,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3845,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1137 86),(R (R Z4951 u76 76) u84 84),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z2028,(R Z5658 u91 91),Z2028,Z2028⟩,⟨(R u56 Z2847 56),Z7402,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4146 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1230 86),(R (R (R Z5075 u78 78) u84 84) u90 90),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u43 Z2223 43),Z6366,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3139 109),Z7580,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u1 Z414 1),Z4644,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1538,(R Z5192 u78 78),Z1538,Z1538⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6873,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,Z7789,Z3357,Z3357⟩⟩,⟨⟨(R u16 Z792 16),Z4821,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u107 Z1828 107),(R Z5401 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z7110,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1153,(R (R Z4985 u76 76) u90 90),Z1153,Z1153⟩,⟨(R u56 Z2057 56),Z5726,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2865 56),Z7455,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z335,(R Z4202 u90 90),Z335,Z335⟩,⟨(R Z1306 u91 91),(R Z5109 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2246 43),Z6598,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3205,Z7639,Z3205,Z3205⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4735 u76 76) u84 84),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1589,(R Z5245 u90 90),Z1589,Z1589⟩,⟨(R u49 Z2491 49),Z6916,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3432⟩,⟨⟨(R Z908 u22 22),Z4857,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1877,(R Z5525 u91 91),Z1877,Z1877⟩,⟨Z2681,Z7197,Z2681,Z2681⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R (R Z4910 u76 76) u78 78),Z1001,Z1001⟩,⟨Z1955,Z5571,Z1955,Z1955⟩,⟨(R u86 Z2778 86),Z7235,(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4066 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1178,(R Z5028 u76 76),Z1178,Z1178⟩,⟨(R Z2098 u120 120),Z5827,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z2986 124),Z7509,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z361 16),Z4420,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1466,(R (R Z5137 u78 78) u91 91),Z1466,Z1466⟩,⟨(R u109 Z2320 109),Z6797,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3262,Z7687,Z3262,Z3262⟩⟩,⟨⟨(R u109 Z663 109),(R Z4762 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u96 (R u92 Z1664 92) 96),Z5302,(R u96 (R u92 Z1664 92) 96),(R u96 (R u92 Z1664 92) 96)⟩,⟨(R u113 Z2520 113),Z6983,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1125 86),(R Z4935 u76 76),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1988,(R Z5623 u90 90),Z1988,Z1988⟩,⟨(R Z2834 u120 120),Z7269,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z262,(R Z4120 u76 76),Z262,Z262⟩,⟨Z1194,(R Z5059 u78 78),Z1194,Z1194⟩,⟨Z2201,Z6012,Z2201,Z2201⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7542,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z389,Z4524,Z389,Z389⟩,⟨Z1506,(R Z5167 u78 78),Z1506,Z1506⟩,⟨(R u45 Z2336 45),Z6852,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z7773,Z3318,Z3318⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4787 u84 84) u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1771,(R (R Z5358 u84 84) u91 91),Z1771,Z1771⟩,⟨(R u113 Z2554 113),Z7071,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1141 86),(R Z4970 u76 76),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2041,(R Z5682 u91 91),Z2041,Z2041⟩,⟨(R u56 Z2851 56),Z7410,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z310,(R Z4165 u78 78),Z310,Z310⟩,⟨Z1255,(R (R Z5080 u78 78) u84 84),Z1255,Z1255⟩,⟨(R u107 Z2229 107),Z6460,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),Z7599,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u65 Z449 65),Z4668,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z5197 u84 84),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6889,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3375,Z7794,Z3375,Z3375⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4827 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,(R Z5411 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7124,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3596⟩⟩,⟨⟨⟨Z159,(R Z3974 u76 76),Z159,Z159⟩,⟨Z1157,(R (R Z4991 u76 76) u91 91),Z1157,Z1157⟩,⟨(R u56 Z2063 56),Z5738,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u113 Z2934 113),Z7459,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z343,Z4232,Z343,Z343⟩,⟨Z1315,(R (R (R Z5115 u78 78) u90 90) u91 91),Z1315,Z1315⟩,⟨(R u107 Z2269 107),Z6714,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3210,Z7653,Z3210,Z3210⟩⟩,⟨⟨Z512,(R Z4740 u76 76),Z512,Z512⟩,⟨(R Z1593 u32 32),Z5260,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2497 49),Z6938,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3439⟩,⟨⟨Z941,Z4870,Z941,Z941⟩,⟨Z1882,(R Z5531 u91 91),Z1882,Z1882⟩,⟨(R u49 Z2688 49),Z7203,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4915 u76 76) u78 78),Z1042,Z1042⟩,⟨Z1964,Z5579,Z1964,Z1964⟩,⟨(R u56 Z2790 56),Z7240,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4074 u76 76) u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1182,(R Z5035 u76 76),Z1182,Z1182⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5842,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7514,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z366,(R Z4450 u90 90),Z366,Z366⟩,⟨Z1477,(R Z5142 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2324 109),Z6809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3267,Z7702,Z3267,Z3267⟩⟩,⟨⟨Z679,(R Z4768 u84 84),Z679,Z679⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5327 u84 84) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2526 49),Z7003,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1129 86),(R (R (R Z4940 u76 76) u84 84) u91 91),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1994,(R Z5636 u90 90),Z1994,Z1994⟩,⟨(R Z2838 u120 120),Z7285,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4133 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1198,(R Z5064 u78 78),Z1198,Z1198⟩,⟨Z2205,Z6198,Z2205,Z2205⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7558,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z398,Z4548,Z398,Z398⟩,⟨Z1514,(R Z5173 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2356 109),Z6857,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3324,Z7779,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z778 16),(R Z4794 u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1781,(R Z5366 u84 84),Z1781,Z1781⟩,⟨(R u113 Z2558 113),Z7080,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1145 86),(R Z4974 u76 76),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2047,(R Z5693 u91 91),Z2047,Z2047⟩,⟨(R u56 Z2855 56),Z7431,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z321,(R Z4169 u78 78),Z321,Z321⟩,⟨Z1276,(R (R Z5086 u78 78) u84 84),Z1276,Z1276⟩,⟨(R u107 Z2234 107),Z6570,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3169,Z7603,Z3169,Z3169⟩⟩,⟨⟨Z471,Z4692,Z471,Z471⟩,⟨(R u96 (R u86 Z1560 86) 96),(R Z5222 u90 90),(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,⟨(R u16 Z2455 16),Z6902,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3382,Z7805,Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4836 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R Z5512 u90 90),Z1859,Z1859⟩,⟨Z2626,Z7142,Z2626,Z2626⟩,Z3606⟩⟩,⟨⟨⟨Z163,Z3984,Z163,Z163⟩,⟨Z1161,(R (R Z4997 u76 76) u91 91),Z1161,Z1161⟩,⟨(R u56 Z2068 56),Z5746,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2952,Z7480,Z2952,Z2952⟩⟩,⟨⟨Z349,Z4252,Z349,Z349⟩,⟨Z1325,(R (R Z5120 u78 78) u90 90),Z1325,Z1325⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6739,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3234,Z7657,Z3234,Z3234⟩⟩,⟨⟨(R u107 Z551 107),(R Z4746 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 Z1602 96),Z5267,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2507 113),Z6945,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3458⟩,⟨⟨Z962,Z4884,Z962,Z962⟩,⟨Z1886,Z5541,Z1886,Z1886⟩,⟨(R u113 Z2712 113),Z7209,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28432 ok28432)
