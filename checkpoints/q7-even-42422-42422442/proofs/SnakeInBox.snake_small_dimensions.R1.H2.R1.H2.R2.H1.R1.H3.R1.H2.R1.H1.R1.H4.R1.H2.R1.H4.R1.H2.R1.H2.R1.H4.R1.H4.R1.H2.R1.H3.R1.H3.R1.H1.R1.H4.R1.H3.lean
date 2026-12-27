import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s36399 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 9445588747533616136242) (lf 57349)) (node (lf 10920940896786378424328) (lf 9371900836136794882072) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595131529) (lf 950352989393338382) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 846753699786588172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13490004101) (lf 3506491) (lf 8560226106682844512324) (lf 13490004101)) (node (lf 31339638579221) (lf 109961766567966) (lf 31339638579221) (lf 31339638579221)) (node (lf 131405666967755) (lf 1062965521945559082) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144045712696983758) (lf 6272631656766815633428) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10403094675) (lf 3309929) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 12080513076) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023623) (lf 1071986467847127148) (lf 2023623) (lf 2023623)) (node (lf 7986896951) (lf 9445498667844487168036) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627467) (lf 12483584058) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 139654620758136) (lf 12819325087) (lf 12819325087)) (node (lf 2089183) (lf 8560136001704948105224) (lf 2089183) (lf 2089183)) (node (lf 139105067180221) (lf 8560136018197622521894) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335443) (lf 3293461) (lf 1062952873400696888) (lf 1335443)) (node (lf 59927477723179) (lf 7516553244) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772262603) (lf 1098994317488193556) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 8560145011103226118156) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3342663) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299797) (lf 98959536521256) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750395977) (lf 1044951123972915250) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 801722101290909716) (lf 1990771) (lf 1990771))) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399648923) (lf 9298059833138968330294) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885013) (lf 7674485120582419595272) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077753) (lf 1062939679261130788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8191210140077751713934) (lf 16644595832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 1144050653250650208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 9445795890026731372552) (lf 1925351) (lf 1925351)) (node (lf 9445872510601273245884) (lf 846770192461004842) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11074084997) (lf 3326245) (lf 1099008059235991608) (lf 11074084997)) (node (lf 1958079) (lf 16643981340) (lf 1958079) (lf 1958079)) (node (lf 100344827939109294114947084) (lf 950367284521107492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722712109) (lf 9445795892225754628108) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 17046683688) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990867) (lf 134154579509304) (lf 1990867) (lf 1990867)) (node (lf 66528305913909) (lf 8707709960891962720276) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10268893331) (lf 3375485) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 113263120072776) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 7231862342004387381256) (lf 2056413) (lf 2056413)) (node (lf 1153058410315284696) (lf 9445588739837034741796) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88253503491431971867082756) (lf 6641539518842936737816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302198343) (lf 950367282642059272) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 6125057699778824273932) (lf 7852630117) (lf 7852630117)) (node (lf 9408965512754617893054) (lf 7674728333653995716650) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3506477) (lf 9445669817824467091516) (lf 13355786375)) (node (lf 100617462112403) (lf 116554675683356) (lf 100617462112403) (lf 100617462112403)) (node (lf 8707854109071898132676) (lf 1004407181648838694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 9002812826777043746830) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 3440987) (lf 13892837519) (lf 13892837519)) (node (lf 135801968418983) (lf 786476) (lf 135801968418983) (lf 135801968418983)) (node (lf 729171) (lf 1153044112770859068) (lf 729171) (lf 729171)) (node (lf 136905641205973) (lf 6936723459416915230756) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 119307280490633) (lf 13087473688) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685099188) (lf 13825343566) (lf 12685099188) (lf 12685099188)) (node (lf 8389402717) (lf 7231889363602151653384) (lf 8389402717) (lf 8389402717)) (node (lf 17114816699) (lf 9003083054849314373668) (lf 17114816699) (lf 17114816699))) (node (node (lf 88859811120682653817520134) (lf 7379535382582227583000) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 950357387305697292) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 8560036924712169029644) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 855781789896474674) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 9445669812326908952626) (lf 155655)) (node (lf 10994736881380184383522) (lf 900806791724777500) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769540) (lf 1062972117136277518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807456308923179341512744) (lf 1062926485121597452) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1138699) (lf 3244349) (lf 8707908145663846449220) (lf 1138699)) (node (lf 64325524299827) (lf 10603986974) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092566125297862) (lf 1098994318964588586) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084202601) (lf 7231862348601457147924) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 98963563479092) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1153055659186454644) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7231925407792333471780) (lf 16712130791) (lf 16712130791))) (node (node (lf 4093878285) (lf 13691805772) (lf 4093878285) (lf 4093878285)) (node (lf 17114325175) (lf 9150503904843137646664) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 7231979435594699227144) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 9445579733737291612198) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 872488965) (lf 3473693) (lf 1044939574134423608) (lf 872488965)) (node (lf 59926403915789) (lf 900819985864507420) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634004080183119200394) (lf 950352990869733412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7181262891) (lf 8560172032700990390284) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957888523) (lf 3457353) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915996995749) (lf 12080021544) (lf 103915996995749) (lf 103915996995749)) (node (lf 12396716465226540220488) (lf 1099000916571226162) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16846332147) (lf 9002812830075578630164) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136283269) (lf 3228021) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276715) (lf 112162668904506) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711884953) (lf 6567707497755597504520) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950812216) (lf 7010609514903689986084) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6509797401) (lf 17047249022) (lf 6509797401) (lf 6509797401)) (node (lf 112713432342661) (lf 950336496316022792) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 639588116658765836) (lf 1990891) (lf 1990891)) (node (lf 115457138711704186634616894) (lf 1098971775351849002) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 8560145037491505184828) (lf 13221601413)) (node (lf 16040419471) (lf 927851479636181020) (lf 16040419471) (lf 16040419471)) (node (lf 130306155323595) (lf 1044957720103157796) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 6272631653468280750094) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1216014782356905990) (lf 3391829) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1499191) (lf 1117004865827602472) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1004407183125233724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434528969722038816768052) (lf 8560172037099036901396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671546515) (lf 3473789) (lf 10671546515) (lf 10671546515)) (node (lf 33539064438813) (lf 136352864600136) (lf 33539064438813) (lf 33539064438813)) (node (lf 2056415) (lf 8781388844198808289288) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 8560226089090658467876) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414894044026257412) (lf 10200875032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893181639) (lf 1004417075240370184) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 6936714439023520940044) (lf 7852564517) (lf 7852564517)) (node (lf 70927023841377) (lf 8707800044979138199594) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3277107) (lf 9445777904215524180028) (lf 13356032135)) (node (lf 102816619585683) (lf 139646433361948) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854107422429315212) (lf 1071972720931880998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584177088541573222) (lf 7231970431693979353102) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1171593) (lf 3408225) (lf 1171593) (lf 1171593)) (node (lf 1107986125593821334) (lf 17046683692) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038938879508502) (lf 1071979319612260414) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664461493) (lf 8707610890496253411364) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972861642219094152) (lf 10940039198) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551150198964) (lf 14227996756) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241820701) (lf 9445498652451324379144) (lf 6241820701) (lf 6241820701)) (node (lf 70926889558077) (lf 6936741474914936373286) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 127005875298439) (lf 116558433779736) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 1004407179904008204) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 7010528436916257636364) (lf 16040927463) (lf 16040927463)) (node (lf 3252619) (lf 1098976173398360114) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 9003074055346641010738) (lf 1204357)) (node (lf 12550758539) (lf 1116979577059786780) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769480) (lf 950352989795991572) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915977) (lf 7010609501709550452748) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5033517067) (lf 3350935) (lf 8707908152260916215888) (lf 5033517067)) (node (lf 33538930286629) (lf 139648580960286) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092016033906830) (lf 97862105366578) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 9002749779680795328532) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 113261912113206) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 630578718380752904) (lf 5973385241) (lf 5973385241)) (node (lf 17114783975) (lf 8781451909986754379812) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563215) (lf 14228676692) (lf 2080563215) (lf 2080563215)) (node (lf 565315) (lf 112157703012428) (lf 565315) (lf 565315)) (node (lf 942183) (lf 8560226073697495678984) (lf 942183) (lf 942183)) (node (lf 139104664527037) (lf 8781695105466144456742) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 1098986069003108408) (lf 1409392645)) (node (lf 1400999) (lf 12482723868) (lf 1400999) (lf 1400999)) (node (lf 44535388872717) (lf 116009483042852) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 8781587004781436207116) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217805837) (lf 3440973) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 1116992771199516712) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 122608297689144) (lf 14027448525) (lf 14027448525)) (node (lf 9224480056519836713138) (lf 936830091722686484) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 3375481) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 102816351084699) (lf 12483166266) (lf 102816351084699) (lf 102816351084699)) (node (lf 680011) (lf 9002677715489687502856) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 8707709969688055742500) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 417827) (lf 810731499300290584) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 1004392885984198664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 6051198665889813790732) (lf 1990819) (lf 1990819)) (node (lf 141304358985975) (lf 7674692304856976687146) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 7231862348606289805445) (lf 3162411) (lf 8560172059089269456956) (lf 7231862348606289805445)) (node (lf 32439284441139) (lf 1117002666804314140) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886871693) (lf 1071979317867429924) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016824868412175078228012) (lf 7674584203072756809742) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10671480967) (lf 3539285) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 837769590141796396) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 1044951124644003900) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905641320661) (lf 9003056024455457079316) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159239) (lf 3383707) (lf 12282159239) (lf 12282159239)) (node (lf 68723570810925) (lf 116561923440716) (lf 68723570810925) (lf 68723570810925)) (node (lf 1728667) (lf 6936723444023752441864) (lf 1728667) (lf 1728667)) (node (lf 8523833403) (lf 9445669804630327558180) (lf 8523833403) (lf 8523833403))) (node (node (lf 125355399856260) (lf 837753097467297816) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893165191) (lf 1071972718918615048) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 8560027917512914272268) (lf 15638241477) (lf 15638241477)) (node (lf 70926889590897) (lf 9003056036550084984874) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 9740061028098481635332) (lf 3408183) (lf 9445804925813288452156) (lf 9740061028098481635332)) (node (lf 6863008549520194945170) (lf 86868935114782) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523139599) (lf 950362886877184042) (lf 44535523139599) (lf 44535523139599)) (node (lf 13503584176538450182222) (lf 9002857862773317533710) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14026907785) (lf 3514795) (lf 14026907785) (lf 14026907785)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023641) (lf 1098994320709419076) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618513076) (lf 765702100364902436) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2080612379) (lf 1335336) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705591) (lf 917600) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 936823494652919816) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658288700) (lf 846767993437749286) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 57727112241189) (lf 138548666662936) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 1062965519932293132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 8781415867995595816972) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 8560136024794692288562) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3391763) (lf 855787287454646328) (lf 1204359)) (node (lf 33538124898341) (lf 112155286634524) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167996939) (lf 950367283447365652) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 8707709956493916209164) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624254603) (lf 3227973) (lf 9445804936808404729936) (lf 13624254603)) (node (lf 64325255864357) (lf 9298077834343338311710) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434573) (lf 950362887414054962) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 765693304271880212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83417800140907063963435012) (lf 3375473) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105016045559979) (lf 136351656640566) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901705) (lf 8559919828922833928200) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 855774093315080228) (lf 2039929) (lf 2039929))) (node (node (lf 999886538786652302) (lf 1597536) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663171) (lf 954876377143345230) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 9445669789237164769288) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131196) (lf 801734195918815274) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 1062977062656868408) (lf 4630683653)) (node (lf 1564839) (lf 13825064988) (lf 1564839) (lf 1564839)) (node (lf 59928551661581) (lf 846766896274964516) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 9003056020057410568204) (lf 16846250155) (lf 16846250155))) (node (node (lf 81000834017453136196747268) (lf 3408207) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702859460757) (lf 786472) (lf 134702859460757) (lf 134702859460757)) (node (lf 696403) (lf 127557509644344) (lf 696403) (lf 696403)) (node (lf 64329148440629) (lf 7010609506107596963860) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3691192343) (lf 3473785) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 9298059835337991585850) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608356753915930) (lf 6567779555349635563528) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641238745) (lf 7674701308757696561188) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1466531) (lf 927825091356753944) (lf 1466531) (lf 1466531)) (node (lf 8412634141899923931268) (lf 116007603994632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 7231790286609372577804) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099734106334) (lf 9002857878166480322602) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764852231) (lf 3309867) (lf 8560226102284798001212) (lf 4764852231)) (node (lf 92484965266054652776169490) (lf 1135019264605519900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 130306960629957) (lf 1153044111160246308) (lf 130306960629957) (lf 130306960629957)) (node (lf 138554371817700) (lf 6936723447322287325198) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892837519) (lf 3473751) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407757334) (lf 13422362668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1098994320172548156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 9445831925420820168724) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3825410069) (lf 3506559) (lf 3825410069) (lf 3825410069)) (node (lf 11658900734477227950124) (lf 138552156323916) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9224371956932425629850) (lf 8781397851398063046664) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599019) (lf 9445777891021384646692) (lf 16980599019) (lf 16980599019))) (node (node (lf 56628540153895) (lf 100065759117336) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259987013) (lf 1004392886252634124) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 9445471633052583362572) (lf 15906676901) (lf 15906676901)) (node (lf 141304359002361) (lf 9445795908718429044778) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10268778631) (lf 3211577) (lf 8707746012778725933118) (lf 10268778631)) (node (lf 8929061901273685835922) (lf 810734800788160542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 100948774286038799349235726) (lf 950367284923760682) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452495) (lf 8707908115977032499214) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 112162266251316) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728663) (lf 1071972723750453328) (lf 1728663) (lf 1728663)) (node (lf 9298276040562678857908) (lf 8560054952304818077732) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671579283) (lf 12080930868) (lf 10671579283) (lf 10671579283)) (node (lf 1432213954964701238) (lf 16643981424) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 778319) (lf 1152996279987929096) (lf 778319) (lf 778319)) (node (lf 141304224768237) (lf 1098969576328593446) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 31338833158153) (lf 918817894384107544) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 1153037512479866892) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 8560090967907697573900) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 9445579740334361378866) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 8560172053591711318066) (lf 155653)) (node (lf 1400875) (lf 1134990677303492632) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 1004396184921784334) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 882782497342423052) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187370117) (lf 3522875) (lf 8707800059272789360708) (lf 110511187370117)) (node (lf 64325255864371) (lf 112160789856286) (lf 64325255864371) (lf 64325255864371)) (node (lf 131405666967695) (lf 1062972119015325738) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 6567779561946705330196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 3342697) (lf 12013707411) (lf 12013707411)) (node (lf 11511025036863824265240) (lf 136351522422836) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1630359) (lf 1099008065611399276) (lf 1630359) (lf 1630359)) (node (lf 8523800631) (lf 801730897383931940) (lf 8523800631) (lf 8523800631))) (node (node (lf 837756402512576650) (lf 13087752250) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325179) (lf 139654889193596) (lf 17114325179) (lf 17114325179)) (node (lf 1826975) (lf 8707709954294892953608) (lf 1826975) (lf 1826975)) (node (lf 141304224719085) (lf 8707709970787567370278) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597587) (lf 3375389) (lf 1071960072789655608) (lf 1597587)) (node (lf 59926403964941) (lf 12080021532) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 1153037513016737812) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 8707718963693170966540) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3375433) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 102258474057768) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843418185) (lf 1062965522482430002) (lf 62127843418185) (lf 62127843418185)) (node (lf 8255348851) (lf 6936777493816350752788) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516071190661) (lf 3506545) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001394393267) (lf 9298077847537477845046) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 8559928836122088685576) (lf 14564368537) (lf 14564368537)) (node (lf 70926621024313) (lf 1071946878650089508) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 2080612377) (lf 16912769148) (lf 2080612377) (lf 2080612377)) (node (lf 97926681115943859833552900) (lf 1135043453861691504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 9445831918823750402056) (lf 1990887) (lf 1990887)) (node (lf 2089087) (lf 882798990016839722) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 1153051255569743928) (lf 13221568645)) (node (lf 1958031) (lf 16912449564) (lf 1958031) (lf 1958031)) (node (lf 100344827939107644646129676) (lf 950373881590972452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722662957) (lf 9445804899425009385484) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1215988393071165446) (lf 3244369) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1098977826827436180) (lf 109957605818408) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728659) (lf 134155384815672) (lf 1728659) (lf 1728659)) (node (lf 68727329169461) (lf 9002857866071852417044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671562903) (lf 3391869) (lf 10671562903) (lf 10671562903)) (node (lf 33539064504365) (lf 116561655005256) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810587) (lf 7674584199774221926408) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 8560172045895129923620) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414894044227608610) (lf 86871619387416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6912811079) (lf 936823494854443016) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 6272631652368769122316) (lf 7315693637) (lf 7315693637)) (node (lf 2105473) (lf 8560172049193664806954) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3162419) (lf 8707908141265799938108) (lf 10134610055)) (node (lf 133602945179827) (lf 1144030862041055260) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117504253868195217548) (lf 950373881725190182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929871) (lf 846754799298215950) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9597722761) (lf 3490139) (lf 9597722761) (lf 9597722761)) (node (lf 855784546461073558) (lf 917548) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 729159) (lf 1044957721847988286) (lf 729159) (lf 729159)) (node (lf 136905641205941) (lf 7010510435711887654948) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84122707067016) (lf 1335324) (lf 84122707067016) (lf 84122707067016)) (node (lf 138551150198964) (lf 136353267253326) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510321693) (lf 7674611221371986198536) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 9445804912619148918820) (lf 16846315707) (lf 16846315707))) (node (node (lf 10847144912192639614982) (lf 109961363914776) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 116007872430092) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449944167) (lf 6567806579146423091212) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 882803388063350834) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 8781695112063214223410) (lf 77978150488493595035746308)) (node (lf 10994736873683535806474) (lf 927828389891653660) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7969930299079227113608) (lf 1071979316391034894) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751456828358694338600) (lf 1071933684510556172) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1006739467) (lf 3277117) (lf 8781695121958818873412) (lf 1006739467)) (node (lf 29140480991253) (lf 10604118046) (lf 29140480991253) (lf 29140480991253)) (node (lf 8191291231262545068174) (lf 1099000916034355242) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 7674584206371291693076) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 34638710399027) (lf 102266795671606) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288981) (lf 1153055659991761012) (lf 6510288981) (lf 6510288981)) (node (lf 16712130743) (lf 7674647265562168016932) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537050976269) (lf 13825761358) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551833759) (lf 927851480844189768) (lf 140200551833759) (lf 140200551833759)) (node (lf 876645) (lf 7674701293364533772296) (lf 876645) (lf 876645)) (node (lf 141304224653501) (lf 8560226090190170095654) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1098982770468175928) (lf 1409359877)) (node (lf 59927477723149) (lf 918834384642424860) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679437) (lf 1004396186398179364) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 9445615748240659480588) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 3244363) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996995733) (lf 927840484519739432) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396716473473078771788) (lf 1153037515030003762) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16443662515) (lf 9445534687845413175316) (lf 16443662515) (lf 16443662515))) (node (node (lf 810731505810817156) (lf 3277173) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276699) (lf 113262180548666) (lf 105015911276699) (lf 105015911276699)) (node (lf 761939) (lf 6936642379230459625480) (lf 761939) (lf 761939)) (node (lf 113643491687329514818043960) (lf 7231970443788607258660) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 303139) (lf 116559172075604) (lf 303139) (lf 303139)) (node (lf 125908377215173) (lf 1004379691844468744) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 6936615359831718608908) (lf 1925315) (lf 1925315)) (node (lf 115457138711704186097745982) (lf 1153014971685601322) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 8707718990081450033212) (lf 11074183301)) (node (lf 16040386703) (lf 954873077803057180) (lf 16040386703) (lf 16040386703)) (node (lf 114912724082829) (lf 1062965521542905892) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 6567779558648170446862) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480971) (lf 3424597) (lf 10671480971) (lf 10671480971)) (node (lf 34638441930803) (lf 1117009263874179112) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 950367286131720252) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676543674628493180980) (lf 9002947938064399990804) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12282159251) (lf 3506557) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 138551887888456) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826971) (lf 9002749773083725561864) (lf 1826971) (lf 1826971)) (node (lf 8523849851) (lf 8707800041680603316260) (lf 8523849851) (lf 8523849851))) (node (node (lf 125906229436549) (lf 900803493189976088) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503794375) (lf 1044957718224109576) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7010501415318493364236) (lf 6778560549) (lf 6778560549)) (node (lf 70927023808625) (lf 9445669807928862441514) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 7305658333200028598407) (lf 3391797) (lf 8781713131959281877052) (lf 7305658333200028598407)) (node (lf 133603213631667) (lf 1135043453861691420) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854109071898083468) (lf 950357389318963242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995278) (lf 7674692289463813898254) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14026924169) (lf 3440993) (lf 14026924169) (lf 14026924169)) (node (lf 1107989974220062870) (lf 112156629106732) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777875) (lf 950373883738456132) (lf 1777875) (lf 1777875)) (node (lf 139104664330421) (lf 9002758795676143108132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118757524684936) (lf 13087522846) (lf 118757524684936) (lf 118757524684936)) (node (lf 16912982196) (lf 136353669906516) (lf 16912982196) (lf 16912982196)) (node (lf 8389369933) (lf 7674647250169005228040) (lf 8389369933) (lf 8389369933)) (node (lf 68727329366077) (lf 801731996895559718) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035927981061849222) (lf 10201333784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135164195684672269221896) (lf 950367282910494732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 7674611223571009454092) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 1153019369732112434) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 9445795913116475555890) (lf 1335429)) (node (lf 15772115115) (lf 100059182333980) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443753096) (lf 950357387842568212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 7231970430594467725324) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9597722763) (lf 3547567) (lf 9003056057440805912656) (lf 9597722763)) (node (lf 33538930286613) (lf 900806794409476126) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712209) (lf 116010422566962) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 9445471637450629873684) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 116560447045686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288969) (lf 6936606350433440595976) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 9002812838871671652388) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228112399) (lf 786467) (lf 4228112399) (lf 4228112399)) (node (lf 614467) (lf 1135019264605683788) (lf 614467) (lf 614467)) (node (lf 942187) (lf 8707800026287440527368) (lf 942187) (lf 942187)) (node (lf 139104664395965) (lf 9003056034351061729318) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 1044949469739221048) (lf 2483134469)) (node (lf 1564843) (lf 1116994970222805020) (lf 1564843) (lf 1564843)) (node (lf 59928820162573) (lf 122606552809508) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 9445669791436188024844) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887652997285959254020) (lf 3457357) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322573461) (lf 12482723880) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448521) (lf 116011630624824) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 1062930883168108564) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 3408249) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001260109995) (lf 136351925076026) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007699) (lf 9445399573259522048008) (lf 1007699) (lf 1007699)) (node (lf 141303956300009) (lf 8781496945983028166692) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1351843) (lf 819738698689249304) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 1004393985495842824) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 6567707499954620760076) (lf 1597603) (lf 1597603)) (node (lf 141304358985919) (lf 8560136020396645777450) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1006706695) (lf 3195179) (lf 8707746011679214305340) (lf 1006706695)) (node (lf 30240126951443) (lf 927853678659469340) (lf 30240126951443) (lf 30240126951443)) (node (lf 130306155323589) (lf 1098994318561935396) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 8560027918612425900046) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171591) (lf 3359063) (lf 1171591) (lf 1171591)) (node (lf 65424767508519) (lf 12214255660) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 1062965523153518652) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320629) (lf 9445777882225291624468) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 68723570810909) (lf 13690994764) (lf 68723570810909) (lf 68723570810909)) (node (lf 2056395) (lf 7674593206973476683784) (lf 2056395) (lf 2056395)) (node (lf 8255266875) (lf 8707908128071660404772) (lf 8255266875) (lf 8255266875))) (node (node (lf 1026919682161262724) (lf 10200907800) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503777927) (lf 1004380791624548364) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 8707601870102859120652) (lf 15638241445) (lf 15638241445)) (node (lf 70926889590881) (lf 9445777894319919530026) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 9740205143286557491204) (lf 3424567) (lf 9445831947411052724284) (lf 9740205143286557491204)) (node (lf 8929061901273753084066) (lf 1116979577059868702) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 61028331806735) (lf 1004406082405629994) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 9445579720543152078862) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1712269) (lf 3162467) (lf 1712269) (lf 1712269)) (node (lf 66524279136309) (lf 7527091336166825705524) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777815) (lf 1044951125986181200) (lf 1777815) (lf 1777815)) (node (lf 9298276040563618382004) (lf 6936741473815424745508) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1946378259) (lf 1597480) (lf 1946378259) (lf 1946378259)) (node (lf 69823216705567) (lf 16643981408) (lf 69823216705567) (lf 69823216705567)) (node (lf 16980353237) (lf 1044909887320424456) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792889672121417788) (lf 936839987327336486) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31338833174537) (lf 139648178307096) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 1062972117002059788) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 9002776796880513089548) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 8707709977384637136946) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 882808885621522488) (lf 1335431)) (node (lf 24741897609229) (lf 7516520476) (lf 24741897609229) (lf 24741897609229)) (node (lf 7181295691) (lf 1044951121959649300) (lf 7181295691) (lf 7181295691)) (node (lf 1117020816129425608) (lf 8781496932788888633356) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403045515) (lf 3260741) (lf 9445831958406169002064) (lf 10403045515)) (node (lf 64325255864341) (lf 1134993975838244894) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412361) (lf 846774592856358962) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577380161132323242064) (lf 6936741465019331723284) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559963) (lf 138550679928886) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973286937) (lf 8707493781512778776584) (lf 5973286937) (lf 5973286937)) (node (lf 70926621139061) (lf 882795691481956388) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 999903581552459926) (lf 1335408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 113257214640206) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8707908112678497615880) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345000124) (lf 8707664936990316838954) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630814725) (lf 3227941) (lf 1099005860212703288) (lf 4630814725)) (node (lf 1368207) (lf 14227767324) (lf 1368207) (lf 1368207)) (node (lf 100344827939109294114947140) (lf 1004406082002976804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 9445777877827245113356) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472331) (lf 3440975) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 917544) (lf 134702322458773) (lf 134702322458773)) (node (lf 679955) (lf 129756532932664) (lf 679955) (lf 679955)) (node (lf 68727597867109) (lf 7231970434992514236436) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691175955) (lf 3506553) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 9298077849736501100602) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827037) (lf 738665109437841416) (lf 1827037) (lf 1827037)) (node (lf 141303956185305) (lf 8560145024297365651492) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1351717) (lf 954846689523630104) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 122604673761288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 8559955859918876213260) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099733975230) (lf 9445579735936314867754) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3326251) (lf 8707800054874742849596) (lf 9597689991)) (node (lf 92487031319406406334308386) (lf 954876376337989660) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121509793800333) (lf 950352991003951142) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307833233612) (lf 765690005736996878) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1695887) (lf 3490135) (lf 1695887) (lf 1695887)) (node (lf 105015642841239) (lf 13690830892) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 1099000917242314812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028069) (lf 6272640672762163413028) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759285257) (lf 10200834072) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900734477227950108) (lf 139651667968076) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1810525) (lf 9445480638052814864392) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 8781713118765142343716) (lf 16980598971) (lf 16980598971))) (node (node (lf 10846928731713944436742) (lf 7379517368183718068248) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 40136939708425) (lf 950350790235832332) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 747674507715854348) (lf 16443547845) (lf 16443547845)) (node (lf 17249059068) (lf 9445804915917683802154) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 13490004103) (lf 3277113) (lf 8560226103384309628990) (lf 13490004103)) (node (lf 1482805) (lf 810734801861902366) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 950373881993625642) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 9003056021156922195982) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422724115) (lf 3342691) (lf 3422724115) (lf 3422724115)) (node (lf 31339638497305) (lf 113261777895476) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827015) (lf 1062977069569114216) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 8707628904894762926116) (lf 2023543) (lf 2023543))) (node (node (lf 10671579275) (lf 13087703092) (lf 10671579275) (lf 10671579275)) (node (lf 12819325111) (lf 16912449648) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 7010609499510527197192) (lf 1040479) (lf 1040479)) (node (lf 141304224768189) (lf 1153012772662345766) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 57728185999397) (lf 9298077831044803428376) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 1153044109549633548) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642343) (lf 8707664920497642422284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 8560145031993947045938) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 9002893911361545863218) (lf 548869)) (node (lf 58827831877675) (lf 819741997224149020) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035209) (lf 1004406080526581774) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500509225) (lf 936825693676175372) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13490135177) (lf 3178813) (lf 8781587035567761784900) (lf 13490135177)) (node (lf 33538661834789) (lf 113260301500446) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 1071972721200316458) (lf 131405532717255) (lf 131405532717255)) (node (lf 70926084202605) (lf 738671706507608084) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12013723795) (lf 3178861) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750364184) (lf 138550545711156) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 2023575) (lf 1099008066416705644) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 6936777502612443775012) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946329101) (lf 13423108168) (lf 1946329101) (lf 1946329101)) (node (lf 140200551866527) (lf 918844281589432392) (lf 140200551866527) (lf 140200551866527)) (node (lf 8657838161) (lf 8781496930589865377800) (lf 8657838161) (lf 8657838161)) (node (lf 141304224719069) (lf 8781496947082539794470) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 1098981670956531768) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 98963563118620) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772278987) (lf 1153044110086504468) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 9445588726642895208460) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3408201) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 360488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62128917192781) (lf 1062972119552196658) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679219) (lf 8560090972305744085012) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235077) (lf 3178869) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399583387) (lf 9298276005921082507318) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 6051198663690790535176) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950943320) (lf 1098968476816965668) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6509813789) (lf 16913031292) (lf 6509813789) (lf 6509813789)) (node (lf 117111747322053) (lf 1144050653250650224) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 6051171644292049518604) (lf 1892547) (lf 1892547)) (node (lf 70927023726655) (lf 1044928579018096682) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 1153055653616320568) (lf 10000375941)) (node (lf 16040419495) (lf 17046683676) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114897932) (lf 1004417077119418404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 9445831921022773657612) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1216014781350232070) (lf 3342673) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 9002857884217955877012) (lf 109958679560232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 140751649374264) (lf 1744981) (lf 1744981)) (node (lf 64328208916533) (lf 9445579723841686962196) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10268893319) (lf 3416479) (lf 10268893319) (lf 10268893319)) (node (lf 33539064504349) (lf 13422559304) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827027) (lf 8560027915313891016712) (lf 1827027) (lf 1827027)) (node (lf 1153058410315186392) (lf 8707745998485074772004) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88255274378863047984037892) (lf 7526983234382605828120) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302181895) (lf 950373879711924232) (lf 5302181895) (lf 5302181895)) (node (lf 7315693605) (lf 6567779557548658819084) (lf 7315693605) (lf 7315693605)) (node (lf 70927023841401) (lf 9445615764733333897258) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 8781695117560772362300) (lf 11208351879)) (node (lf 102816485367955) (lf 7516979228) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707800064226900869260) (lf 1044957720237375526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 1044913185855307790) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1171597) (lf 3318163) (lf 1171597) (lf 1171597)) (node (lf 1107989974220161190) (lf 16643981356) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974937) (lf 1062965523287736382) (lf 974937) (lf 974937)) (node (lf 136905641074869) (lf 7674593222366639472676) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972861642219094152) (lf 1597468) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138551150198964) (lf 139651802185806) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241820749) (lf 8560054936911655288840) (lf 6241820749) (lf 6241820749)) (node (lf 16846250171) (lf 9445831934216913190948) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282290311) (lf 112160387203096) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 950362884863918092) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 765688906225369100) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1044932977064607794) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 9003056040948131495986) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 954849988058529820) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 950349691261059092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487591464) (lf 1098955282677432332) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 2885787659) (lf 3211583) (lf 9445777908613570691140) (lf 2885787659)) (node (lf 64324987412517) (lf 136350046027806) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297806) (lf 1153037514493132842) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084202577) (lf 8560027921910960783380) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 46731190509587) (lf 3162479) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638710399019) (lf 109963377180726) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385289) (lf 6051162634893771505672) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 8560090981101837107236) (lf 17114783987) (lf 17114783987))) (node (node (lf 85837127663780156267462668) (lf 13826023502) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325151) (lf 1144024264971386952) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 8560145008904202862600) (lf 942181) (lf 942181)) (node (lf 141304224522429) (lf 8707800042780114944038) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 1153025966801928248) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 954863182198259740) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551710789) (lf 950357388916310052) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 8560226075896518934540) (lf 16846266603) (lf 16846266603))) (node (node (lf 24740957888517) (lf 3375437) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702859460787) (lf 1144013269854748712) (lf 134702859460787) (lf 134702859460787)) (node (lf 12396716473473078771784) (lf 1153044112099770418) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577880243) (lf 846758097833099284) (lf 16577880243) (lf 16577880243))) (node (node (lf 954846693886673028) (lf 3309941) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 7674512142180183867400) (lf 761931) (lf 761931)) (node (lf 113643749955258445145505848) (lf 7674692301558441803812) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 319523) (lf 10939662432) (lf 319523) (lf 319523)) (node (lf 117111478853765) (lf 950340894362599432) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 8559928838321111941132) (lf 1925283) (lf 1925283)) (node (lf 115457138711701987074490430) (lf 7010609518202224869418) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 9445588753031174275132) (lf 13221666949)) (node (lf 1071961176328683662) (lf 109957605818396) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130305886871749) (lf 1062972118612672548) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630988) (lf 738668407972724750) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171595) (lf 3473749) (lf 1171595) (lf 1171595)) (node (lf 31339772796967) (lf 12080021548) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 950373883201585212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187076642734132) (lf 9445669795834234535956) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671546503) (lf 3539325) (lf 10671546503) (lf 10671546503)) (node (lf 68723570860061) (lf 139651399532616) (lf 68723570860061) (lf 68723570860061)) (node (lf 1728715) (lf 9445471630853560107016) (lf 1728715) (lf 1728715)) (node (lf 8389615675) (lf 8781587017975575740452) (lf 8389615675) (lf 8389615675))) (node (node (lf 98967120789636) (lf 918817891967893528) (lf 98967120789636) (lf 98967120789636)) (node (lf 13490512007) (lf 1062965519663857672) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 7231862344203410636812) (lf 15906709733) (lf 15906709733)) (node (lf 70927023808609) (lf 8707908131370195288106) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1122313) (lf 3522869) (lf 9003074060844199149628) (lf 1122313)) (node (lf 133602945163411) (lf 10603528222) (lf 133602945163411) (lf 133602945163411)) (node (lf 1695823) (lf 116009885696042) (lf 1695823) (lf 1695823)) (node (lf 13503584177088541573198) (lf 8560136005003482988558) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1712271) (lf 3473761) (lf 1712271) (lf 1712271)) (node (lf 9076653868811560468630) (lf 116554675683372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 1044951125180874820) (lf 1827033) (lf 1827033)) (node (lf 134705544077493) (lf 9445480653445977653284) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118757524668552) (lf 900809546275553310) (lf 118757524668552) (lf 118757524668552)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 9002812823478508863496) (lf 6241755165) (lf 6241755165)) (node (lf 114852675792889672658419804) (lf 8560090982201348735014) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31338833174565) (lf 10201464856) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754491495030974873608) (lf 950373879980359692) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257863) (lf 8560054939110678544396) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 7010609522600271380530) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3293455) (lf 9003083062545895768114) (lf 1597573)) (node (lf 15771984011) (lf 327708) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 116008409301012) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 7674692288364302270476) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403029131) (lf 3178821) (lf 9445777915210640457808) (lf 10403029131)) (node (lf 64325524332597) (lf 9150485867354883948574) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535523156041) (lf 122607492333618) (lf 44535523156041) (lf 44535523156041)) (node (lf 70926084153425) (lf 6936723450620822208532) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 46731190509573) (lf 3309935) (lf 46731190509573) (lf 46731190509573)) (node (lf 94905178124558541550600218) (lf 12214599734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120967257) (lf 7231754255613330292744) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 9445534696641506197540) (lf 16577781943) (lf 16577781943))) (node (node (lf 86441664369572064459407374) (lf 1335392) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 1135019264605814860) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 8781587002582412951560) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104127525053) (lf 9445777892120896274470) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1062963868517138488) (lf 4630618117)) (node (lf 1400975) (lf 13422362652) (lf 1400975) (lf 1400975)) (node (lf 59929625468997) (lf 846766895469658148) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 8707908114877520871436) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797112474035109892) (lf 3490125) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103915996881045) (lf 13422362664) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027432137) (lf 116012436029496) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867123) (lf 1098959680723943444) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 954862087250813060) (lf 3424633) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 7010609527555859234970) (lf 138550948364346) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007691) (lf 6125057697579801018376) (lf 1007691) (lf 1007691)) (node (lf 141303956283625) (lf 9002857874867945439268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368227) (lf 10200776728) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 950352988990685192) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 666609714423037964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358887615) (lf 8707709972986590625834) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617319431) (lf 3244331) (lf 8781532987974186729532) (lf 2617319431)) (node (lf 63225878470707) (lf 954875276826345500) (lf 63225878470707) (lf 63225878470707)) (node (lf 114912724033677) (lf 1099000915631702052) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590605) (lf 8707601871202370748430) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892706439) (lf 3408215) (lf 13892706439) (lf 13892706439)) (node (lf 34638307680295) (lf 12482723884) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 1062972120223285308) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 9003074038853966594068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 3441023) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 13691125836) (lf 68723570745373) (lf 68723570745373)) (node (lf 1663131) (lf 8560036922513145774088) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 8781695104366632828964) (lf 17114833147) (lf 17114833147))) (node (node (lf 1026919682161262724) (lf 98966247473176) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486430125394151096454) (lf 950340894631034892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 8781388846397831544844) (lf 16443613413) (lf 16443613413)) (node (lf 70926889525345) (lf 8781713122063677227050) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9740205152082650513412) (lf 3506487) (lf 7674728344649111994430) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 10603560990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556239) (lf 950363986388828202) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718443) (lf 8560172033800502018062) (lf 17114718443) (lf 17114718443))) (node (node (lf 1712265) (lf 3195235) (lf 1712265) (lf 1712265)) (node (lf 31339772715033) (lf 102266661453876) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728711) (lf 1062965524495695952) (lf 1728711) (lf 1728711)) (node (lf 9150688575524852891828) (lf 7010528450110397169700) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3959660571) (lf 1335340) (lf 3959660571) (lf 3959660571)) (node (lf 69823216672799) (lf 16912449632) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353229) (lf 1062924286098341896) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792886373586534460) (lf 1044926379994841126) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57728185999399) (lf 7527172385566955733016) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 1071972719187050508) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 9445498654650347634700) (lf 15503777959) (lf 15503777959)) (node (lf 3449251) (lf 8781496953679609561138) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3227925) (lf 936852081955274808) (lf 1204363)) (node (lf 59926403964965) (lf 360476) (lf 59926403964965) (lf 59926403964965)) (node (lf 99740291179273090748661770) (lf 1062965520469164052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093896) (lf 9002857861673805905932) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11476787339) (lf 3293509) (lf 9445795942803289505896) (lf 11476787339)) (node (lf 33538661720085) (lf 1116979577060458526) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434569) (lf 1004406082942500914) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161132323209296) (lf 8560054943508725055508) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 83418980840616371656237060) (lf 3441009) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138001528627387) (lf 139650191573046) (lf 138001528627387) (lf 138001528627387)) (node (lf 8120901657) (lf 9445363544462503018504) (lf 8120901657) (lf 8120901657)) (node (lf 70926621122665) (lf 936838887815708708) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 999903581552459918) (lf 1597552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 1144030862041153620) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 8781695088973470040072) (lf 1876163) (lf 1876163)) (node (lf 9445872513899808129212) (lf 9002812842170206535722) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9463472261) (lf 3260709) (lf 1153049056546455608) (lf 9463472261)) (node (lf 1958055) (lf 786460) (lf 1958055) (lf 1958055)) (node (lf 100344237589254090412032012) (lf 950363985986175012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 8781713105571002810380) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472325) (lf 3457359) (lf 13758472325) (lf 13758472325)) (node (lf 846776247694688404) (lf 16643981352) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1745107) (lf 129757338239032) (lf 1745107) (lf 1745107)) (node (lf 68727597867093) (lf 7674692292762348781588) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691241495) (lf 3187075) (lf 3691241495) (lf 3691241495)) (node (lf 9224218816401005428890) (lf 9298113878533520130106) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1810643) (lf 6936714436824497684488) (lf 1810643) (lf 1810643)) (node (lf 9445854497302812360920) (lf 8707718976887310499876) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 29140078370853) (lf 83569326391320) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 950362884595482632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9002677717688710758412) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099197104318) (lf 8560145027595900534826) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3391789) (lf 8781587031169715273788) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 113256140750876) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130305886822541) (lf 122606687027238) (lf 130305886822541) (lf 130305886822541)) (node (lf 138554371817676) (lf 6936741461720796839950) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 113810124955787) (lf 3359067) (lf 113810124955787) (lf 113810124955787)) (node (lf 135802505322675) (lf 13825065004) (lf 135802505322675) (lf 135802505322675)) (node (lf 9002984002601856041108) (lf 1153024867290472508) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028053) (lf 6567788577942053109796) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3825410057) (lf 10939990040) (lf 3825410057) (lf 3825410057)) (node (lf 11658900734476825231388) (lf 116562057658446) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 6510321749) (lf 765686707202113544) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 9003074047650059616292) (lf 17114816755) (lf 17114816755))) (node (node (lf 10847144912192706764834) (lf 7527091320773662916632) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729796874309) (lf 950352989259120652) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 6936723446222775697420) (lf 16443547813) (lf 16443547813)) (node (lf 17249059064) (lf 9445831937515448074282) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 110511187370119) (lf 3359035) (lf 9003056047545201262654) (lf 110511187370119)) (node (lf 33538930286643) (lf 100066161770526) (lf 33538930286643) (lf 33538930286643)) (node (lf 100949364644900102929432590) (lf 1004417077522071594) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 9445777878926756741134) (lf 16040911055) (lf 16040911055))) (node (node (lf 82814444134824463330082835) (lf 3178857) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279119913) (lf 116560312827956) (lf 66524279119913) (lf 66524279119913)) (node (lf 2023647) (lf 1062977070374420584) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 8781415881189735350308) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550660251) (lf 12215148598) (lf 12550660251) (lf 12550660251)) (node (lf 105015911309471) (lf 17046683760) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 7231970428395444469768) (lf 778271) (lf 778271)) (node (lf 139105067245805) (lf 7231970444888118886438) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112224777) (lf 7822347312344609701912) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 950349690858405902) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642341) (lf 9002812825677532119052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211529) (lf 8707718984583891894322) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 9002947954557074407474) (lf 90119)) (node (lf 10994520700901422022666) (lf 10603446300) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107668906121) (lf 1062965520066510862) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487820840) (lf 1044912086343680012) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 900803497552822404) (lf 3195197) (lf 9445669822222513602628) (lf 900803497552822404)) (node (lf 33538661834773) (lf 116558836432926) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405532717199) (lf 1071979318270083114) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946257) (lf 6936714443421567451156) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013756563) (lf 3195245) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 139650057355316) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002143725928598) (lf 1153051261945249900) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 7010564478907416199204) (lf 17114800375) (lf 17114800375))) (node (node (lf 4093878293) (lf 13423370312) (lf 4093878293) (lf 4093878293)) (node (lf 12819292319) (lf 918844282663174216) (lf 12819292319) (lf 12819292319)) (node (lf 106390194929471084095537232) (lf 9445579717244617195528) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304224719037) (lf 9002857875967457067046) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1089541) (lf 3440925) (lf 1153024867290284088) (lf 1089541)) (node (lf 59927477723173) (lf 12214255644) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893197963) (lf 1004393987374891044) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 7674728317161321299980) (lf 7449960491) (lf 7449960491))) (node (node (lf 1155085) (lf 3424585) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 112155286667304) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192777) (lf 1098994319501459506) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 8707664924895688933396) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136316053) (lf 3195253) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001394393259) (lf 109963645616186) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 6272559592575707807752) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445950943288) (lf 1153011673150717988) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6509813785) (lf 17046986878) (lf 6509813785) (lf 6509813785)) (node (lf 125907840344261) (lf 9372081032898448162936) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 6272532573176966791180) (lf 1892515) (lf 1892515)) (node (lf 115457138711704186634747998) (lf 1062942977796014122) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 7674701321951836094524) (lf 11074117765)) (node (lf 16040583339) (lf 918844280247222300) (lf 16040583339) (lf 16040583339)) (node (lf 114912724082885) (lf 1044951123033391140) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 6936642382528994508814) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1216014782356905994) (lf 3375445) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 1098981675319459988) (lf 1117002666804314152) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 140752454680632) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389300) (lf 8560145015501272629268) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12282175639) (lf 3441021) (lf 12282175639) (lf 12282175639)) (node (lf 68723570860085) (lf 13422690376) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827019) (lf 8707601867903835865096) (lf 1827019) (lf 1827019)) (node (lf 1153058410180968664) (lf 9445615761434799013924) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 88255274414891845003001860) (lf 810731499300388888) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 936823495659749384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 738667308461096972) (lf 7852564549) (lf 7852564549)) (node (lf 70927023841393) (lf 8560226092389193351210) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11208417415) (lf 3227955) (lf 9003056046445689634876) (lf 11208417415)) (node (lf 133603213615283) (lf 138546787516444) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854109071898132620) (lf 1062965521677123622) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324303) (lf 1062927584633225230) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026924173) (lf 3375457) (lf 14026924173) (lf 14026924173)) (node (lf 1107989974220161174) (lf 16912449580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 974919) (lf 1062972120357503038) (lf 974919) (lf 974919)) (node (lf 139104664461525) (lf 8560036937906308562980) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118757524684948) (lf 109962102112284) (lf 118757524684948) (lf 118757524684948)) (node (lf 16912982202) (lf 14227865684) (lf 16912982202) (lf 16912982202)) (node (lf 8389369941) (lf 8707628889501600137224) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 765703199876530214) (lf 2072701) (lf 2072701))) (node (node (lf 15503646887) (lf 113259898847256) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 1004406080392364044) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 6936741460621285212172) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 1062947375842525234) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 9445777898717966041138) (lf 1138821)) (node (lf 10994736881380117200906) (lf 86868935032860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262138234951729288) (lf 950350790772703252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205353373736) (lf 1152998479011184652) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2885804043) (lf 3244351) (lf 9445831951809099235396) (lf 2885804043)) (node (lf 64324987412501) (lf 138549069316126) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125265038) (lf 1153044111562899498) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084186217) (lf 8707601874500905631764) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 112162400469046) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 6272523563778688778248) (lf 8120901717) (lf 8120901717)) (node (lf 16577880247) (lf 8707664933691781955620) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 14228414548) (lf 1302559) (lf 1302559)) (node (lf 1144019321196298398) (lf 927853679867445324) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 876647) (lf 7674728314962298044424) (lf 876647) (lf 876647)) (node (lf 139104664527069) (lf 8707908129171172032550) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 1062957271447273528) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 100062001020956) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162629) (lf 1004400584444756004) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 8707800028486463782924) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143932933) (lf 3391821) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517816152213) (lf 12214255656) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 116011093688376) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846315699) (lf 882786895388934164) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813074) (lf 3252619) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 138001528610987) (lf 12483035194) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 8707529810309797806088) (lf 1007709) (lf 1007709)) (node (lf 113643749955257345633878072) (lf 8560136017098110894116) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 352291) (lf 83565836730392) (lf 352291) (lf 352291)) (node (lf 125908377247941) (lf 950349690455752712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 8707502790911056789516) (lf 1990851) (lf 1990851)) (node (lf 115457101795695841518534718) (lf 7231970447087142141994) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 7674728343549600366652) (lf 13221798021)) (node (lf 1466419) (lf 109958679560220) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 1071972720797663268) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 6936714440123032567822) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892706443) (lf 3490133) (lf 13892706443) (lf 13892706443)) (node (lf 34638441930791) (lf 918833285130780716) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726246480931749908) (lf 1004417078730031164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028083) (lf 8781695095570539806740) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282224791) (lf 3359103) (lf 12282224791) (lf 12282224791)) (node (lf 33538661785629) (lf 113263388508236) (lf 33538661785629) (lf 33538661785629)) (node (lf 2056403) (lf 747672308692598792) (lf 2056403) (lf 2056403)) (node (lf 8523833451) (lf 9002947946860493013028) (lf 8523833451) (lf 8523833451))) (node (node (lf 125356406513826) (lf 954846689523728408) (lf 125356406513826) (lf 125356406513826)) (node (lf 15503843527) (lf 1062972116733624328) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 7674584201973245181964) (lf 16443580645) (lf 16443580645)) (node (lf 70927023743073) (lf 8781695107665167712298) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 9445795918614033694780) (lf 40134926082057)) (node (lf 133603213598867) (lf 900806791724859422) (lf 133603213598867) (lf 133603213598867)) (node (lf 44535523139655) (lf 122606955462698) (lf 44535523139655) (lf 44535523139655)) (node (lf 13503584177088541540430) (lf 8707709957593427836942) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1155209) (lf 3490145) (lf 1155209) (lf 1155209)) (node (lf 31339772813353) (lf 7516979244) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777863) (lf 1062965523690389572) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513108) (lf 6567806592340562624548) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269787) (lf 98960543219752) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 139652204838996) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369885) (lf 846751500763332616) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419772) (lf 9002812839971183280166) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 22542605918217) (lf 136349643374616) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527523827993837576) (lf 1044951121422778380) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 8707628891700623392780) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 7674692309255023198258) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3326223) (lf 9445831941913494585394) (lf 1138823)) (node (lf 1053944578863022218) (lf 109955994943516) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 950362885400789012) (lf 5302231115) (lf 5302231115)) (node (lf 136355080093924) (lf 8560136003903971360780) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11476770955) (lf 3195205) (lf 9445795929609149972560) (lf 11476770955)) (node (lf 31339638464533) (lf 918821192918990878) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 846774592051052594) (lf 53331750412365) (lf 53331750412365)) (node (lf 111225898279995991999184976) (lf 8560036929110215540756) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (node (lf 105016045559987) (lf 12214730806) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288921) (lf 7674476113383164837896) (lf 6510288921) (lf 6510288921)) (node (lf 9372063017957968363702) (lf 846766893926121508) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 105014032031895) (lf 786499) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630403) (lf 1144026463994773580) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 9002947931467330224136) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 9445795906519405789222) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 1098992666072973368) (lf 2483200005)) (node (lf 1958059) (lf 13690830876) (lf 1958059) (lf 1958059)) (node (lf 51132458639373) (lf 950362886474530852) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 8781695091172493295628) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270128132100) (lf 3359055) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859460773) (lf 13825065000) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912791199944) (lf 127550328823864) (lf 114912791199944) (lf 114912791199944)) (node (lf 66528306159669) (lf 1153002877057695764) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 139650460008506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 614427) (lf 6272631650169745866760) (lf 614427) (lf 614427)) (node (lf 141303956283609) (lf 9445579732637779984420) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1400995) (lf 918817891967795224) (lf 1400995) (lf 1400995)) (node (lf 7822338331541218279556) (lf 950357387037261832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 6936642381429482881036) (lf 1876069) (lf 1876069)) (node (lf 140204578824383) (lf 8781496949281563050026) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2617368583) (lf 3260715) (lf 9445615774628938547260) (lf 2617368583)) (node (lf 63225610002451) (lf 112157702848540) (lf 63225610002451) (lf 63225610002451)) (node (lf 130306155323533) (lf 1153037514090479652) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930598604) (lf 9445471634152094990350) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1302671) (lf 3424599) (lf 1302671) (lf 1302671)) (node (lf 93696104730989123407855638) (lf 1116994970222805036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1071979319478042684) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 9445795896623801139220) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1677893641) (lf 3473791) (lf 1677893641) (lf 1677893641)) (node (lf 11658617006051033448476) (lf 136353133035596) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 2056347) (lf 8707610875103090622472) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 9003056033251550101540) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368103) (lf 810731502253277208) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 950349690724188172) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 9002749775282748817420) (lf 15906676933) (lf 15906676933)) (node (lf 70926621089889) (lf 9003074050948594499626) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 79791760605869319544422404) (lf 3178809) (lf 8560172060188781084734) (lf 79791760605869319544422404)) (node (lf 8929061900174174208146) (lf 98966650126366) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644900102929465414) (lf 1004407181917274154) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 8560226076996030562318) (lf 16040943823) (lf 16040943823))) (node (node (lf 114358739894408) (lf 3228003) (lf 114358739894408) (lf 114358739894408)) (node (lf 66524279136297) (lf 109963242962996) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023635) (lf 1062972121565462608) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 7674611236765148987428) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3959676955) (lf 1597484) (lf 3959676955) (lf 3959676955)) (node (lf 1432179320012849182) (lf 17046683744) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 794719) (lf 1098953083654176776) (lf 794719) (lf 794719)) (node (lf 141304224768245) (lf 1062940778772758566) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 57727112241161) (lf 918817893310365720) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035271) (lf 1098994316951322636) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 801717703244398604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3514795) (lf 9002857882564526833714) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3277077) (lf 1044938474622779448) (lf 1597579)) (node (lf 33538124898317) (lf 112155286667292) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893214411) (lf 1071972719723921428) (lf 13893214411) (lf 13893214411)) (node (lf 136355080077512) (lf 9445579719443640451084) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13624270987) (lf 3342661) (lf 9445831973799331790956) (lf 13624270987)) (node (lf 64325524299813) (lf 1134993975838375966) (lf 64325524299813) (lf 64325524299813)) (node (lf 62128917192783) (lf 950367285460631602) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132188991568) (lf 9445498659048394145812) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 99516071190675) (lf 3457393) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399648939) (lf 7527172402059630149686) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368585) (lf 6936615357632695353352) (lf 14564368585) (lf 14564368585)) (node (lf 70926621122617) (lf 1044925280483213348) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 999903581552427150) (lf 16644333688) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681079912863791333380) (lf 138546787516512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 9445777875628221857800) (lf 1876131) (lf 1876131)) (node (lf 9335178535360133824700) (lf 9445534699940041080874) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000343173) (lf 3309861) (lf 1071986461069115448) (lf 10000343173)) (node (lf 1564815) (lf 917532) (lf 1564815) (lf 1564815)) (node (lf 100344827885064449117683724) (lf 1004407181514620964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 9003074034455920082956) (lf 1941613) (lf 1941613))) (node (node (lf 112159649513604) (lf 3490127) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098981675319574692) (lf 16912449576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728707) (lf 130856849883192) (lf 1728707) (lf 1728707)) (node (lf 68727597867061) (lf 8560136008302017871892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3691175943) (lf 3219847) (lf 3691175943) (lf 3691175943)) (node (lf 9224227823600260169882) (lf 112163608428616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 7010501413119470108680) (lf 1810635) (lf 1810635)) (node (lf 1153058410315284712) (lf 9002866882067200196644) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 55528894308389) (lf 83570400133144) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1004407179635572744) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 9445399575458545303564) (lf 7047258149) (lf 7047258149)) (node (lf 9445881518900173848766) (lf 8707718980185845383210) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3457325) (lf 9002947960054632546364) (lf 11208302727)) (node (lf 102816619602099) (lf 113257214492700) (lf 102816619602099) (lf 102816619602099)) (node (lf 130306960629901) (lf 950362886608748582) (lf 130306960629901) (lf 130306960629901)) (node (lf 138554371768524) (lf 8707628892800135020558) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 113810124955783) (lf 3391835) (lf 113810124955783) (lf 113810124955783)) (node (lf 100617327796375) (lf 14227767340) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 1153037515701092412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028021) (lf 747687701855387684) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84122774184073) (lf 10201096216) (lf 84122774184073) (lf 84122774184073)) (node (lf 139100906021045) (lf 13825212494) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321741) (lf 6936741458422261956616) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 9445795905419894161444) (lf 17114816747) (lf 17114816747))) (node (node (lf 10847144904496058220550) (lf 102264782405656) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 1004396184787566604) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 7674593209172499939340) (lf 15369543845) (lf 15369543845)) (node (lf 17249042680) (lf 846774590507515954) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 10268778629) (lf 3391803) (lf 9445795919713545322558) (lf 10268778629)) (node (lf 31339638579237) (lf 102265185058846) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858300615) (lf 1044951123436044330) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718415) (lf 6125057704176870785044) (lf 17114718415) (lf 17114718415))) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 12080382004) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826967) (lf 1099005866588143720) (lf 1826967) (lf 1826967)) (node (lf 8121147447) (lf 9002776810074652622884) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627475) (lf 13087719478) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 138555109113976) (lf 140200551866551) (lf 140200551866551)) (node (lf 1827023) (lf 7674692286165279014920) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 7674692302657953431590) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999369) (lf 954846691403137048) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906181) (lf 1004392886386851854) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 9445534683447366664204) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227913) (lf 9002866889763781591090) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p36399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c6bf82b70d471e441b542d385a2365c2ee81b305a608cc6b1821f0ce3345c21ac04703a10f6611f8d2085a744041688d971aa635c456682b11ad60b341878ad306f62b52168cd53035a17046968d71036643d46b58a2d05920b3c6c582d31afe0b446c885d303a2009c0238d17031608cc1208d631b2a189c10f808d0166082c1aed0fd10090b4687a8d6b059235c41678d8b05a635fc0d685e503ea0b443b3876b1b26176432c86210c62358c11f8d21011e34c442287e510a6083c1a5820a85a335c40fa85e50e4216ec87a8d6b05920b3c6c582d30b8234b41ae860b07ae221c36689250fc2210c16842d383660aa486842d19ae21c842dd85c11a5a07d42f2835d0c160f5c44386cd125a1fbc410892b0fd6226c30382d305a20b3c3598d7f220a0f841ec8d8e87c30e5402785df07710f662e08d2d07ae221c6b881f50e4216ec3598bc717862f141c8839b00720f841ec83a309d2234c46b87f90fea239c45d895514d619c46c984350c921a3c2c38aec8ce3243447985e50b7606b45e385d90cb6188431586310b2a36546b186a30d1234c43d48671082e11e2535c4df09ba15cc290818714d544162e08d2d085644146c7839100720e8a882cd7f1ae20b3c6c585c11a5a2f141ca804f0bbe0eec2b884db0a4244146c9845d1a2e00c40c590a50239441634786831b323654881c7b50fb9221e26284c71b1e1b1e1ca804f0bbe0eea1aecd710e4216ec1678d8b21ea35ac2e08d2d036623fc3f28887120e249c36686c7098a131c2c986a11b1e0e5402785df077a075421582a91afe0d746c98651044244061198d6286bb35fc164845d1a2e062c1ad835d0612087c13c8d63003a43ee3188216945b354c2e08d2d1ae243846c783910b8e00e426390fb1b221c842f281f5145a1b343b3910110861f8444a88fd0746181c21586450cba364a880cd7103ea179487fc1ad03b9046e852811a945b07d42f281ad124a1f8442181dc8cbf17046968d17031617646c784c70b8e1acc0d98bc50ece1da46cc8a2d0cbe358c215808d043e439287dc5c11a5a43846c784c70072171c87a8d6b0d6606cc5e285d303a2073c00780470552345c6bf818b21f643dc51690ff1ac61d9c046821f0cbe10ac87250f79a2e34b40c590f71b1d43fe8708d8f0b8234b401c84c70ba643d46b581b3039e0aa40e880471a2e35fc0c590fb001e171c35981ad178a28b46b1808d043e4394215865b0b42188430b87190d9a082c49290fd927a2142516c6310cb2085c3c4825f09be28b287dcd7f0b8e0e446b88d990ed21c7c366892912561fa43f5888911360d741d1822b043e10ac6c98d6321f318c432d50f79b26119421c822b143d43d60d685c11a5a35c407d86a5059a097443187e1112a24948708d8f0722171c01c84c70d920e8438c872107ae18746c845c18366012c2e08d930bb20742878c845154f24fc43245c1809635c40d98aa71a2e43b413d82b5055e0aec6bf8d6b1b2e1dac0d886a50b8207442cc85d31b221c8436389250fc2210c43190f11aa643d412d8309061e358c04b8216a1eb0b2c879c2391b1543c60d881f5059a43c2875c52302d52a9e02581b3039a43ac6b1804b056a35fc11590e1154d43c6209800904b92a9e053863f0366363c232843903a235c42e98d91154e07d4877c2311aa543ae046822321da43ac15a8d7ea1db012c235c1b303991196235853f08c9202e472880aa1d709ec31281af055e0aec6b58d97061e1dac10690e990a2439e3f0888506b1439601a8391055e0ac46968d970316131c05c83a321c7202444cc92f1131242635582768397012c69680471a2e009c00883910366166c2db85d30bb217740e58d911b26365c21c84c70746225444c87e10fd2210c42888f3101224248718d63035e18940468223041a02e4328830903161d9c1b48d7ea1c708dc11a82311b2a34846a986230bc6015c0d6859503c61a9416482751ad543860d9804f0bbe074286fc08f1a4202340728d16a1bb24bc41d50db8b8a00dc0e450d98c76028c10b50d7863e35fa86ac5dd21a71aac13b801103a923de3f488f70b29434618b827104e600442cd81d48cbb19742cc865ea17b1e0432c4d31835e015c0ef482f92a220ba54ec5d10c292a562eb879695270bdc18089d894e701542f281de94df027c2ac461f8c3e29bc54a8601152529c649c88a9924222a230fc61f14e617fc538461f8c06181454e461d8c3e165c30e4d259a4a34c41458d4a9a4b0a3c1468d2487ff15fc85e43f587fe0fd428350cf8c661a02866c7650ec616d2865d0b3034243260bd8024882717940f0440d882613bc2064635872a13542ed83bc8c6718d43198558a18f149c0b550c591d2183e4a288c88c1b183c2c4860ca187232c49b8826a183251447448bf884e12423d8c5810a0e1ec42ac47f78fee22fa85fc57f0792107c257848aa17b0f2424750bb8ec21ef285cc75b0f3d42de294816a918305d41a2831282db18ec2ac416382da13cc0b14337912e24fc4604335866e155c19a50b58bc6189c33550b3829205e40d050b18ca619542da50af82fa066a856c25105ad42ae28e82f90e5142a6345868720c5429e4f78b1905e22c0a852cd2d02b235c204ac09501321562851c1af061a0822850c10304e935060d581c49a2b3504019802d1a2935066e680291a81) (ReplayFast.packedGroup 6 0x362c6b880891a860b4c6c991431aa645040fd8d910b9a17bc30c81b902c6431c08182ab028e09c28a0d1431aa6452c6cc8155227e453443d8913107a452c89f91410a522aa415682ab0e82454e2828168a28344fc0448d430356453c6c885bf2282071c5819151806e0aac696514f8b9a206a8a6cd71060e1c64391871f1b22365c2e682ad0d561e44378514b8f160d8c1558162a29314a48a3c7070e85450e0aa913f1ae202246a181ed059e0c0c43bc1ab10ee21ec49e8913108620f40ee81db0b1200040e342d3a27e362c6b880891a8606ac2e290db228621dc43d893d1226210c41e81c3038e0b4c0008d53059e076a86dc0891a8644fc6b881ab03da354c11d8d2105a608c46b18625011e082c42a892f1076436c69682ab06c10b4e0448d43043a0b4a8a1cd8b02aa450c0448d430b8a055489f8d8b1ae206ac0e18837127a210c42891451ac6189418182cf1aa608ec89b8d20a28b09246b851438112350c89f8d71043a358c1188d53059e0c0a8a0cd710e461c846cc8d97055a1e1c1b1513f9ae202246a18297053234b46cb9139837244e289ec5db0de10f662c583d8a277189c89b51098112350c0d591088b17015c0d5858b03be16242c781c3225a44da2c5c1ab1086211449e893f106e214c0e1858b226d44260e19109038217146cb83bd1b25222e489888aa273040c1598908a26f023c1055135835607b40ee42498112350c11882331aa6362c0f68248a14702246a182190356428c1038d95011e090c69051338b1e078a1d1c39108720e8a898c0e51a420dde0c98376945b011405f8a2d06d544be2ac8095089e02fa896d0fd106d2276472889c86b702246a1821b044a0d6a895c7eb106d44a60448d43035609045e38208a24f02fc892c45108be1562891c3cb082144860f88d52a23f040c88ec0450255446e2278558a22f02246a18225044e445c68b5119844a08641138d171ac6445e6c990fb812e43ea88ac05703c519463128650a22717ac2da5111879a0092887c08d01710e861c884c7074144362698132a217006413c50a38c4e428a1dec5d50112350c013803b006e00cc6c78d2d1a2e0e5426a83bca21306ac2e4829f0385441e0f68d70a20b147c28351018b9e186287bc04d09aa04ca87ac25b21e70b2c6b850e584fe35c286fc1fb1ae11d1e03481ea8e7f1cfc2788746a1af18ac32c50d5830205fc0124807927e201a869c5750f35434642a87e11a612f1e3138d94978742941814aed82fe0ce2567c1ad059a096a3f1c7e3001529ae2ec8658849306b416781dd03b6179c02b8d9504923482516c7950f020252496c395077b11741de492b8722171c26383a283ab06cc02582b503a924a628f84da90c7116422685588f4324f443147998f3215043d0435783120d5a493c3950779242e034850691f717a430c48898bd2185a442c89b122624aa0e6c1b3008e073242dc851127a22523f9c1b321a91fbe3f9890a8fd724f442147e98366013c2ef81d28fcb17a439a86168fc31fa4423465f90b617062ca87f311f50d6e86b8d6286b3189410443058c5a18bc2ac41e98b6a00940f485b5004a1c540a882ea85a306cc2ee86ab03aa004413a411b8f0e1cd43784089811209ec08d42a9908a072e49f885281130b4487982d10552046c0e58088855306bc16941cb82360b4c18683110551046e8708d8f0366073c0e581cc8113170469682d121c2363c4428d97098e171c6b881b30236003c04481d10ba617641ac8d911b2608c43908d630c4a083c42888550fc21fa449288670d9a221c3b582a99ad60aa46bf411b8b8234b48708d8f110a365c26385c71ae206cc08d804703a2174c2ec8d911b261c841ac83051afe0aa46b586a5110e1b24431893d12490c1669684c70b8e35c43b586cd124e1f9443c90a506090d662ec8d930b2e22146cb82d11ae206cc16482cb03d635ac0328231055234846b18d7f011e08843b587eb06b1046e2e08d2d05a235c468b811b059635ac1548d7f04621fbc6b1411b9a2e170469682d121c2363c4428d97098e171c6b8811b055235fc87b818b0bb2197c1ad88890fd224a436687190e42364440dc5ef0c2d046e6968d97098e00e46b580fb110e218c3f0881b0235221616885c11a5a35c40d985dd03a2073c02382b1056e345c6b58d7f031603ec18582cb04b2218c3f0888506ae087c169c2311ac50b460d982d11b2e17741698d7f056e073a443c0fb04b11fe6046820f0c4218946c986718f221962169c2d31b160b446cb85dd036619c4184830b1ad60ac486946719aa60b4c6c586711ac635c416782d11b2e17740d685c11a5a1fe468b818b046e08d46ca8d210bce015c0f188430fc222141ab835b04561d9c6c988218c6219623fcc2d11b2e1fd62ee8435836610d2338c2d31b16354c1688d970bba06b42e08d2d03660c3433887ef8316023410f83570fd7081c87e888485a70b446cb8d53035a17046968d7105a6364c3f58d7f0466358c11087ef004e011c0278d171b1e11940c5808d0b8610e456790e5017235ac40280fb059a0c3c3f0886304b11fbe1688d9705a61fac6bf8d930466358c11086250bba354c0d685c11a5a35c40d981d5056235ac07d82cd061e096443387e910aa437c10647eb9b2617740d982b703aa011c0278d171b1e119421c8acf04464402169c2d11b2e)) (q (ReplayFast.packedGroup 6 0x146c582071ad602246a181ab0c42163c0e48d5305aa0d8c6ca823704860d646b18d211b260c4402b85d503c6211449f885321460da21b1c2071ad600146c586210c46364c2ea836306160da63388d7e86c702246a181ab0392354c2c782071ad600146c582d50c4e358c11a8d2100ae078c422893f10ca188c6c9859304b609ec14286a31afd0726118823d178e358a0e1c0051b16081c6b581c321e600146c582071ad602246a181ab0392365411b823d0486358c6a98d210622015c047820f10aa24bc423910703b507262c880051b16081c6b580891a8606ac2f38d53046208ec6b18d210622023c1078855125e219c872825a838707246c98359038636521acc0051b16081c6b580891a8606ac11b823d0486358c6a98d2106b20b5402b88550fc2078a0e1c1c91b2600146c582071ad602246a181ab038624fc41c885310ca0d646b18235046234846a9805705aa078c423892f12220d8c6cc836906120c2c6bf878706cd0da61038d6b000a362c1188d5305aa02246a181ab06d2089c6bf878707b2221c69682b906d50da61188d531ae2081c6b580891a8609fc0f6837686b306ac188821d06b109260028d8b040e35ac16582491ac60c441bc41c38392364c0028d8b121e070c6cc83638f4a1a1433441c3908a00146c580891a86070c6c885cf0e6a35c41ad881b1aa5070e42281c91b2635c40028d8b040e35ac0448d43035609fc12481fb1ac60c4410e8359225a070a0e4c0051b16081c6b580891a8606ac1de85d506c636440e48d7f0f2220846b1831106d2354c11d8d21011e083c42a892f1076437c209458b8f4a1a2433444138112350c0d581c707b309ec1b54369800a362c1038d6b0baa0d8c6c883bd039235fc3c888211ac60c440448d4303560b540f881dd108a24fc42987f9041e345c04780e51a4107260028d8b040e35ac0448d4303560a140e482191ac608d41188d211aa6015c16a81f1082644ac0e34363877a00146c582071ad602246a181ab06c635fc18581c9043208946b18d17046a08c46908d5300ae0b540f18847125e223c89841c9840e35ac0448d43050a00146c5830b0356072441b893d1086214410483691ac6354c11a82d5222a34821b1c5d5077a00146c582071ad602246a181ab0f2219643188d63062201a468b821b0ff22154497883b21ca0722034c5d50f22196431586310b5a168432e8005040e11741b18d53229e1cc439c86190816140c03482e703d50d8e00281d70647039412642d383c6001c107400586460b4c1038d6b0112350c1198d63000a364c10e83d8800b0d8c6bf82331ac602246a181ab000a0c2411f82411a42365404786270bce434410743638466358c1038d6b0112350c142821906c50f6687283638466358c04483d91a8500161198d63040e35ac0448d43035608fc1208d211b2a189c2f38d311086211449e893f106e23d41b1858b1b2e172435281c7000a16522c5c79106cd0d8e1038d6b0112350c13d828d06c61e446cb43778112350c0d581c10386009c01d8037006617142e48d8f1a5a345c6c98d9708ba18d21adc2cf0bce44d2183c0a10ab1081e1ad82071ae206e40448d4306ee44fc1198d630b16446410e8d7f1b260d841568ad10556365c41c893f10f225bc6cc871f1ae24294183458b840e0ddc1198d63227e0d6c0448d43047208fc6a9858b1a410dde1ad82071ae202246a1830906520c5c6b18d7f052208648848837127a2144894435b840e0c8e6b880891a8607b4169c2391aa5081e10382d306b6345c6c580891a862f145e483771afe0c7c19183211ac608746c9912501ca067469081930cba29b41af81bd14ed0dde10382d306b6345c6c58d710112350c5e28bc90522089c10c8d931ac60cc41998097224a08c405f8d53008a07b4167887717850da611890a31ac50b4e6c58d71037202246a18bc517920b4c5698aa505ea0b3c17b81fb13a6354c5728d910a5217bc0f5823d00d2019c6ca85070e661c1c6cc87a515d10b86294816885a7081c12f8acd040e362c6b880891a862f2414c82911b2e35fc1918aa503da07ec17e8d531b222b9417087350f76366457487a5047a3652103c2d31b1635c40dc80891a8606ac33381ed15ae354c6b1823b1a42023c1b48d7f22320c344e8820705ea214c49f888d06ed0da66b880891a8607b46a981fb1b2217bc35690db1b26453c2e686190a4a0da4156874112df1e2c1b346ad83721ab4170910b03d50da60dc896f06d21e443a086ad05c209ca4b7c78b06c5199e169913f1b1606e43338d6312de35fc55482ab214a27224b7d119061a2a8a333cd71049206e455091171afe4364169913f0112350c4218845127a24fc41b88f515a2271c8528103227209dc6cb86a10d5e1ab42e4896f0112350c0d58bc9046208d411b8d531b2a12342f38aab0f8216543338aac95a302246a181ab055a0aac6cb8d2d0b9200dc0e34aa1a27e35c40448d4303562a841248843127a20dc88481c122a235fa169d13f1b1606e41698d7f22322b446b1914115af35c40448d4303da43ba568c1b9223235c40448d4303562f145e4830d154607b40fd8d531b2217bc11d8d21011e081c429893f111a2b44164837695a32a8c0dc8ad103d60bdc00c806900ce2b5c13c85290d5a141a8a0d109106e24f44219144a233022488c8d4285a7) (q (ReplayFast.packedGroup 6 0x442425388ef11e224ec49191d115a60e2c389896f0f81474617b91cf8dfe1cb28e2c5832389473657285150ac615dc8df8ae90eaa2a941038ad305ee1bfc57187d70c021cb449a893711d6161c56d849f2397036456e51c9810a05aa8e3d15702d5445e2919116840f160c1c58206a38b0e340cd51c3817a00928e0c4b9099546fe57286fd23062b5457085630f9a2b8c3a8857b028646ec3d4894f12a2239c884915d15b146f63a8857b126225444a787a92377050c2c1836d01ae067a26bc4d7178e0eac32d51b987820fc28dbc9371239436e29090daa36b06cc15f51b38e8a17b428351b18fb246be383874095b71294253849f15b62b6485f8adca34f0afc8d382c08fdb002c47287eca3270dfc8c951178dd6445a26dc4bd0ae6136a8d6c181084615628d5c581041146a60ff8d4ca3072b840d29182a34f012c0e851a58816468e2818164a3431cb43329199a33224e26acc8f1119d35266ce8d4903e2356245bc951116d467e3ad835f0dbe1e6a8cec69d10a6246286dc4bd21b5466e25c850f022e1b042b484cc978f12f45e34363897a0d8a8ccc69d123f248448f519789e614143a051958aea1e5a8c9c25f07b146461d584d6a31f16043ec87070f7524a625e85730dd624a28c6c3850b020de286dc6dd21b5462e2c18378a15f160c85751899f0610cc6ee5117897a15cc88b51858286160c0cc816b02ce032c8c251878aea1e728c2c11f22ad460e5708a7522fe46060d489d2a2ff050c8bec583070242ba8bdc4bd222d45e639482e585ca250a8bbd1590e5145a60939168a2eb160c0a7817d034145ce281850105cd45c62b9879ea2df107c2ac516d824200928b5c63f0f3d45a625e8523058e438426e515b8ace456a172c94512650b8e171850505c9456e3a586fd0972143c35e915aa2cf1d3435f9165868e1dc2873d0e70e49458e0a391618a46059a8afc4b90d7a133239cc5830e7108261bf820890ef150c29d8876a2bb0214863515b899a2324467894511e224cc4a9894b0e4a1e9c341876ca2b3183c499515780fe01e401251558a4e059a8a8c2d710e30c4c438914d928a21fa8a5c4b9073a13228a2c74b108d21be4a8886ea28719d489a514190a624c289fc3c111a7254446984e8a26b1c3438885b489b7148c26d513392ae22f649088bca2631bac2b9879aa15b1bfc17990aca25b143c894c56f09721af43b881870999230612888c0a233160c1c290aea22f049c26d51158a32442e2ff872c9087433442151098a26129c2c3510781b242fa87ac4c10ab1210e1bd8339067609ac42150f38bde1862878c095004942963d4849b214943be3ab879aa1cf139c1f850e58e161d0286fc5d3039d436e2b984daa183036c85f50a590ae161a851c5570f3521ce49b88729b2f1c2438285b49b2b25144a187729b1f1d7c3ae85b49ae30114095801d017d35ae260875d0d61354e2c08761070a1f02696c0d90915348625e857109b52f2625e84da978f0e9426b4bc38962107c2314ad78b9a1962568c41508d12ab625e84d6955723c44774aa38c560012550c10304e127462f489c78b9a18624b7c6610d39229611e82ea911f19d433d85b4911b1b4c37185b4910f097c19a48798a52059a43bc14f033521a6294862090cf05ec065819890cb19c4464485791ce214e4a8894e90a3097c17348478af61c0c1ba87a89087084c2da483b928a250a41ac9470e8e1332412c3f3103723243fcc94511491d1e49b88ca8e730df40a790ae8e63250c338c94512a519a60a181668ccf17a43dc4635a182250a310c14702cd17d636786db0b69164e47888348b1b2514412441391de23c449d43d9828e1c4c17343bd8e961dc21bcc143215d0dde290874086d305ec0cd41c5807607121b1c571074a13621acc07505a7210c49e87fa849317d42f9850684131d84103c7130f7507760da85f50e8d07262d485ad020e09da0e1c045017d06fe2e6861680d3173c30b40058b9a196a001c0051b16081c6b580891a8606ac0348d97051a172435281bf0622358c11a8231046e34846a98d9500ae0b542f381e31086211449e893f106e219412e8003220e071a0dfc2071ad601a46cb86a50112350c14680051b1606ac0df8d630386354c11d81c91a42023c1078855125e219c87a41c3837e358c1038d6b00d2365c35280891a860a340028d8b03560b5412d88691226212442b81c31a42090c6ca86270bce0b4a0e1c08f00ae44cc10741bf840e35ac0348d970d4a02246a1828d000a362c0d58235046208dc6908d531b2a0b5402b85e704b643c40f14069800a362c1038d6b0112350c0d58359038616dc2c485cb0b8a363c6c98069046a08c43188d211aa6196c32c82d500ae11743b3879103c6345c6bf8843044a0c2c14290e680d30d640e180051b16081c6b580891a86358c18882491a4208ec6a9806905aa215449781be80d300146c582071ad60c440448d4306b2070c2df8d910b8a364c0d582092146086c6bf80691a2d06fe2c685890356211c43381dd037e096a124c0051b16081c6b58d6306220d8c6ca80891a860d640e185bf1b2217146c981ab0182023c126820f229e21544298735125e24fc6b88d99108e22343d2824886c70d640e18589000a362c1038d6b0112350c0d58237047a090c6b18d531a420c4416a8057011e078c154820e86b3) (ReplayFast.packedGroup 6 0x44da1d1c5c30745239631690bc912707dc53941db835a076a12ec1b104b9096e0d8825a84b306c412c41df835a077a0f1c1ad03c5082e0d7820a841b06bc106420f835e083a1cfc391073d11e62bc8478899b12e426644c989721322267c4b9099d161e2bb85868f5315ec3d441958afa06523d5c57b0f551e9e2bd87a68f5f15ec3d7447d8af211f223bc57908ed11ee2bc847a838f06ac0e341c183560702441c893110521b6449886c91af23c446b481991e22062415c8f110551f9e49787e6903b24bc40e47ff925e1ffa46cc93f11b11f8e49f87e2912f24fc44b4839927e20e2471c93f120d22ce49088b290bf248442f48a1926e2282427c937109d235649b89349157251445540fd928a03f2457c945115d21ae4a2886a90bb251442e489192a2235243ec95110f90f1e44883c691c3224448b48df9122240a462c8911189227e448889e902b239440a480191ca200243dc91310f5207e489881e8b2b24f42ca48dd927a2432407c93d101d1656479859491b723e42ca48d991ea165229cc8e10a71235e471853891ab237429c48ab91be14e2274c8d909d1228646b84e89033236c27447f191aa13a220ec8ab08390f1e45083c681fb206407e400b8fe2002a3f3c7e70015463e2f281e1835a0782884c5772211046e2e7811a978f147c2b88bc6a2eb050c0cd47ad8af61eb2855c6ff215529d62b98a748ccf160433351698a524752550c527238d0da62c183688d5b06e455045f38be61ab2495c039125544ee0d7913a921306e448447f385621fca168c2b105a142ee2c090ba917f15fc45f41d38366074a1dac39507690eee1ca83ba8d6313043584109898604220e7c1b3039d07460d981d083d706d40f544df897a137a26cc4bd09b1137625e84dc88530e6421443b7872a0eda1dcc3950771122e2bf848a87ab0e5c1ea4217836e085a246c57f091912262bf8488891f15fc24744918afe12423e0c5810f811ee62c087b88f7b16043de4d438112350a13bc1b904ed09e60dc827884eb06e413a4271837209c2139c1b904e542860dc90a0a1f7051c85b419f8b06067a0ccc5830331066e2c1819a8f7716043dd47bf8b021efa86cc37d22e942ce3aa918e9ad71c346b550a5836e43ea574c1b721b12b9e2c190b295cb05040b241a18b0606821f5c39d07d52b8e2528645212d2b8620b843a95bf219c0124add81ae2b6e0be8381033b160c0ce4ad98f06119256ac4b508152b4e2d1861694eb12f437391908ccf1c4433349d38a0a059a4bbc57f0792141a4bacd131bba07dc70b437985360a8c78b420995c208241bc852112ea25dc0d481a513a629d40a18867159b059c0b5812122ad219e2c1886692870e6c205481b8d86206a1bcc37915c206a40d289d314ea233e0428143218d0de610483790a5247121bcc37915bd232e34e88a7a36e229a265c50d097215bc322839d1286132c46788cb11e224dc4a588b10ee6062422249438ade061c0c28773088a252c45ac8f11169206e25c856f06a6206a43fcd5912951fe63fc88ae86f32b840d48ae115b2143443f8ae70ade274c57187d515b623a44a2894306f123be2e9861886f314342b7897512ee069453a814306f22b541a6874d0ee21b0c56691bf230920d60a3816890371dc408b883486f3050c2c18577231a0de40be873915d20db40cc8ad30e96036438190a515b9142640d83e8841308248e240cb819603440124209a37a1604572887f15ce15bc55291690a12149c5708ad90fa618143ef8ae30c3a2b6c47788f112764744569820906ce2b541a69068a397103420585cf0bda185a8b4d16915c12b6e2bb8587034a2b6c24f91cb14e945a6552887f15ce2b948de91df15be15bc0d28a75028644641b38ad5069a45a48f182fd02ce049c56651e38fa615dc28a814322322b543a68771128625144748587092624cc2c0897512ee478c37f8ad307161cbc0cd819f06d217e4302817901a22b648ab8025238e013420651698d661afc8b48acca3c714543e991e2a3bf1af425c85150fa615bc0d28a750286446456a834d0e9a1dc44a588f123bd46f68e291bd15c1477e46791df0999479e2aa863ca3cb1bf43e2874b0ade0d4c35f91e3a2f21dc2894c9330e49232637e87c50e96143c35e8729126625144648943225146f65728ae90dfa21fc57387c5154a1454571860123ca0d9c56a81a514ea46f4396872505fa1acc35e91e3159947960d2917f14e9478e8b48adea2c7049c8b151e18e7a1e5c2fc863f0d31437e0d990dea3bf042c0b351dd8eb21d5c2da51db896211828ecc5430aae1e7a8ebc937114d20b6449882ca38f050c0428164a37f05e40bd91c6929f25442bd894f0f514606209872c90ff2b8443f9180a3071c2c4b7c6df0e8121fe570887f0eaa25bc8c7838d237d21fe5748ae123062b54571896f10fe2a928e4c7510af60dc438187a890ff069453a81430ac61d4429491bb23ae472456c46718ce221fa8ebc7cf0af6144c25386032212239c4758951126e253c45387a909ce0fc403690b6a3ab1c2c3a251d38ea20dc446051cd8dbe1cfa4b7c96f238b46045704ad18d2e11dc31f8ad092df25bc57091bf834a29d24b7cae1237e2ba43aa8ae50ac647345528ae30f86050c4ba8977238a05e40bd915712de431c56c4d2d8b060f242598d2c92df180428a85770b06)))) (q (q (ReplayFast.packedGroup 6 0x378a1b4c36900494d1e00e8132a68b4d149a38f1305363a0a9a3c299052e3aa29a2cfe91d420a8c7815343a6863fac80b8721201d4d0e9a1900d0e3e3f929a1c7230e3a3fa29a0c5d9039d4cfe0228132a67b004c00a9134a67715b4058818ca67308d40ce5337809a00923dec7bd0f7e1c446c751bd8dfa46f299ac55f0b0d4cce2af84a50b0d037e2af84a10b0d037606f80dd00494cc6025804f09b14cbe2988476a65b19fc85d532b8a6a11da994c5d50de14c96556932517914c9e5e48aad02064c96026812aa64715042a1833aa6432b9c99081a111ea15541e8848aa643140c0a6848b084e009298fc48f091a140c2aa81a086c7147c1b1531d8c5e10a298dc51f08214c662d08614a62f011402484d8a62b4aac989c0cb21934aac0cf819d029a4322988d1350f7d4c3e066930d81a60092985c047259d4c263a68770a60f363c8a1c7bb22861ef2982c55308c14c0e0be819ca60313cc281840ea5ff12d420652fd87a2035424552ab82f205240cd50ada5560e7a438c177068e1d34438487586de04f4856817710ea164c0ca52fb9002240297cd1d30ce2472297bc7d320e54bd624b841708f54bce3ad8338a3df05348f744cb8946132a438c25106de21c485652efa5de3b4a949d2930e594bc633087b8a27f15e489f44e98af20f0427452ef830e41a2976c74d0c8a1dca856c13d21594bae2d4865a9fdb09441b783471fd94a7e2b2839d253d42b61b790aca5831f4c2b092c0a5d3235c4a552e7a1ba2022972c64b0ee54b0635f92c0a5c703fc0a952e180964b7e2ee81d2a5bb013449351e9878247a296dc7ad10af215c2c352d988060fdc28352d78bda17ac28352d589462092969d15909994aee2e792baa5a31c0c09ac1350b0d4b3e2ec81d2a59b03640cc52cb8d8215948bb52c9873a4702963c87f07794b1655585868e531ca466dc4130b0d32769628cdb18760a3464e52c5a58a32a414f8c2ea58b0a241428c54a58742ac8a0d14123914b068bc9166929f051c8634135929e239a097c135002204ba95fc6bd0e5147ee28691faa57b23dc20e52bb8b9a1e6295cc74b10354ade3188a6aa56b010c49343c7808e074a005c3c700154ace31585b4a2cb1d348b252b18e961bf43b687250d061e9a29bc53708814abe109833aa55b22641cf52ab913e2102954c6790ce616d2953cbc9155a1e5c09292a58bae0ee2951c1170a110f561ea8506a54325043b6529f899247e42224907920e110294ec4c92537456439252998e9a224294bd1d711420fc409b9288a52b1c94949c81912754a4638188a112a925361cd846891070c4c441894c8d531aa4378528f85e61ca2946c7610f814a2e2808410a51301b40b5528789664a161e48488a507051c0b5528190ce23e293fd0b123ba1e5a93ec5711a421364359839b15a149ee29a8440a4f302140b15277882e224293ac7050d61454e2789152a4e701241db52718aaa119a937c04924db176c1dd526b878228728f9c55d0a1612841ce91f2a4d3035401252678776175c23352658c0a4742931c6670c3149863ec875524bf1c1c3dc525da1ce496e085925980da058a92bc26b0d61468e27791a2a4ab1c0c8f550e7a3ae235487352538bbe249a928c50502d5493e45e88eca49b050c0b5524b892e2872924c70504e5491e205839b2381491633d86750be9490e315865aa4830e6c3598aaca47f0e2c0cd523d917a255c3d64825873a159441291c0a2ef45dc266523b8cc21e9a91cc049077148de43f876ca46b15ec09c8703103225643d3513388ee44cc3d352338a0a066a918c55308d148be389838b0f8148b622088b3105148ae3e8874b24431bf49105229870a489e3b087baa44b1d2c3d352238e8617e41f852218cca1e9a90fc043007a119290ec4210b69098e38782630d61486e29a87a6a433084419d44e989d222a41f8521792a620ec8ad51e58a3a0bfc8f252158e961bf43d3433386661562909c4b9082210341df839b0fe2183c264521182fa0682907c01d0255483633f848ca3bf052c8ef520b8ea21bf43e687a8890f18cc2438428a39f0be48e752098792122a903c42308c548161e08478a407010c1db50e78d7a17fc8735201871a06828ffc5d50cb147f62108558921b05444864ad9978e0e9456c50c5a18a13228fdc39d238210ec8fcc8b3119947de0ab8d74a38f157436091c6a3eb0e3485951f3a382183c47485868a1315941ce850923811fde23b86970fee248a3fcc3e90ff210ea8f8c101033147be0a48024a3db1bf48f5c74b0f5125164a2840ea3d322844aa87aea3c717e43a151df84c2042237cc41f09111bce37c859b0de547562ae87d30d7a471e2c391c5a18a13328dfc0c108f1442e3aa87bc91b71f5c88547ed8fda236a8dec7510f5146de38987baa32317441dc515b8ade1d341a6877095a32b4439251378c8a1a5a865c5ff07e542f63aa87ba95a3139c1f44acd8bfe1f5c3974a738eaa1ee250ec41708ed254612f82e2928b14043a1493f8bf20fa249ec04d077124de20f848a926b1c2c3a1420984122872497c03f00861362030c0610a0d24860678024922f0ebc55649138baa175c39e8501081124360a58024920f22dc45649038af22b4247cc5231599135e25e84d691eb160c86548f38f96456a2c5c5e30b150de61508378838b172c0e248f1835a) (ReplayFast.packedGroup 6 0x32fe4cc85b499631b7c29491b0990f1f5c4cc4c83812e085a453c49d2372229c34f4c7d819e109c2454c77a70e195c31687b898bb142c2c34c2b8ace48dc26644d589aa0eea3bac383244d1dbe3b7852f0ee9302e323869a97b314548ea4bd38a3a45048e74bbf958229b41ba8aae925b01242eb892c97772eec5df82330a96152427f84ed27d6059c157833d27752eee5df8241047e08cc11c93f109fe13b41048c0b17b22f4c65f8c5d19062eec60180f518ed2eee2c087dd0afe124c2398b5f156e2d8425384a516822d3c2a384fd0a7613b45dd874301ee10042314c0398fa08646674bd397a6300a5eccc3b04122efc1198c2b043e2f6411f8bff0482302c11c857f01e631142398bbb156d31de0b593ea9817335c643821918a12efe6058bbf196131865458be9834a28fa5dfc20927e2302c63b8ce918c219941048c0b0afe2fa45df8ab698c3302c1048be915762efe1188bbf18c132fe2bf85490a761f0c9d7879b0dbe32fc3e687cb16e132fe5bc866516c531de11b8be99992152c2a48c770676504410f8be8977f07d40f681f319c630fca058bbe9817160460593ee98cb4e9c5484c0ba7960db42a58549181608f411d82310676300c64393b518c9302e1b6857f0a9615242c18c0b150a4f549f28a7d06720cec1328237046a0844a0a89c314da2a2c17a8665197d50562c1896b12d213ec27f93ff024600948ab806aa7ab0db49ea4c0b86da13f427f82eb06ea0db42a5854927ca0cec11b8235162e0dd42bf8b110cca064c60553cb8a9615241b68203067613f427f93e505d608242a5854906da080c19d823d04762f4c632830d19ae16042c193b503262a429dac57f0b060dcc5428cd58cca2a2a632c583032629fa5e9cc050432088410f8bff1812504c5e94bf399aa2f9c5ec822717e52e963e48ba4984f18f42da4893835a224a5e5c33904660cf25d9cbb3184e31240fb8bb0976731945d981f1179531960f781fd18c9320e9e593b498bb3384647821918b12eee64180ef18ba30cc0f78bbaa823504467390a518ee086461f9413808e4d4aa08c221044e31dc61f940f812e085c023859903a14f5e2e98434990703bc9eb81f903da2eca5efcc8317be08745f94c83843608a4641540d97b230ac1118c4c97f7323c10d8bfaa817174ca00c04103a13356a008229044a33529ddc4fd0b0213fc2c193baa81320fc4008070a80f01d4400883ea80b1864a01c5a10cb5500661d822b18994ffe27f84ed02cd4ff64b593fb834a25929fcca3d14821f3452253eba7d64fde9fa8a3d034e26d29fac1a3034a27aa9f9c5ef03d54fc62c093ef8b064ea29f6c1a516ed4fae2c193e99512281c0d489c2a7cf2a1c1ce8a80a7cb16042c193e5278e4ef69de8a90a7cb16042c18a7d163a4f861b98b0aa75f4ebc9f053e38bde017c0f553e18b064f7e5ba93dd951e4f6e0d28a42a7b306a44f853d7976207cc61353d589fa13fc17553af8ece4f5c9d7858127a94f5e3b387c7275d193e311864ea16b11cc85a53d58faa2dda9e9c05300e14f461eb84b6a25744ac9d853cf8a262d0a9e6d2e701654f2e2c087830fb54f260d28a6ca78f0dd41b88a7ea78b2a349e1c1a516e54f060c980c2a77f01549d553bd86de2cda9ddc38f277308e417453b780aa07829dac5490b0214ec3ed87dd0dbe1e7a9d9c5e30c114ec602b93aaa75f16045be8b7b0f922dc29d6c15d00e14eae2f381dea7532a445bb93a7834a29129d2ca6d034a2ae29d1c0570bca077a9b8c6e526e14e86304939f91be21329cec1a51429070601981c0a73714a43a2539985260a5c79a539782be4b8a9cac035073e438c05a5393805a35029c8c0331a814e3e03a889f10053a869c78ea1053a3c0a9c7c287050a3a129c6c3c1093611e29c5c6fd0f961e9a9c4c6ab04e92e1624c849d17094e1e3158656a70b1224075849095c71f54571536380ba057c9b153838a4215cc36e8aaca3db1f148f653818802174402183baa6e314a40938d2126e213724a2c52512894a7e286929ea6ff144c24d8586a6fb144c9bdc5610b0d4de64f18bc713c94dde24f866526ee1e9c27284e70b0e493c23b537792ae256445e8aab08ee138c2c353758a4601fc0928164a6e7144c2538134959f1a9456753718e16051c9b7c74302d20ee602185d108020ee29b6c6310bb2196a561c6010bfe2b0a7bac047017d35ce6aa8f1f1dce07cc6a24d559ae607b40fc8d549ae735cc0f78f74a6d7247c4764f079e0e064c72553698bae176c3cc5367949e180450b4a1b943617fc50b53658aea19543ce5363807e021a9b0d3611e5a086c70a5361843e08646e7535f9f6237ac1128ef6a6bb0b1c9a4c10304f1379e9ae93491bce08746e4534984464d229aece191e62086c7da4def9bde087c1128efa9bdf37bc10c8dd2a6b7088c82d535981ca03cc245534f8a2a12949a753579fa608647ac5355a6aa4d5c7df821f1c454d5e110822b1bd14d568258fad0446384299ec5d9267a07429a9c5d903a14d4601b803b006636e29a7c7d70e513ef67de831106163eca7ded049061e3ef29a6c5dd039d21b6360886ca6974aec30b534984523bca54ac5730dce2a54556486da336045c468886d054d40b61468ed89bf740b413f8f4099b7336c3964de39bc64d2410e821b1bf54d2678782231b89378e7cd8eef0452)) (q (ReplayFast.packedGroup 6 0xd2c3b9544f896a0e9423145098946142202dc05b00494afe29384b50821499628792be967b14649324b3b805a071a59ccb39167a2cea0bfc17f289d499e9338462a9731c4c1c494b8875f1bb41d784dea9df107c2588466925f10e44db48bd873a22f49354051875a24bc98b933100a149ae24a926aa9db223ca62548f8ace523aa75c6050e4d4bfe1d2808525fd472e5e383a5010a12d48e546a98aa615045e383a50d52175423054e98ac21ca628a8728a9271c4ca49513d89b244f45e4472f8bfe146446a872f09ce4452568c4a315a1539e081833ea99f0bf4a6753e186ea4f82a72cb0105fa2aeaa6fc6010bfe2ad245ec8bd29bd538e58682f71569538658b82f715752b462b2839d0bfe2b42a6fc50f0aca1322882c145220953762498942a9b71c4c1bf928ca9b3175c1da4ad18a322b42a6bc3c9096650faa6ac1471629534e37486d70b6918563338614a53b143c94e54d18fc22022568c4c9119a183c454893315a1533e3008726a99b18ec21454cba3ae0fa2a64d04f0872385225dc5ff097544461cb9110a5930bfc17c8af08a1315942ff92c90a12183c27389332229531e2eb85cd0811490640387fc8e5f23548eb872f24820fa259ec39d1679531638983890f81530e3248440a9831c4c3dc443b873610eaa5fc89300aa0d62a0ec2c70baa5072a5ec6bd0ee152ee37486d7111d52e63ef87baa96f12cc1ff48bd917a2332a5acb2f06e62dda378c5b10de152ce02392dea963409414e8f249d433a8478b8fdf05163ab2441c88322c952be9808164a95b09240f554aba5ae1852a54c59f0b4e185aa53c50f22ed52961b691bca947051c175442d8afa05dc3a6842ca4a7013c9294539914214e2a50d36907694d2e333934aa93f199c30b549d8b32168430b549b8baa43e2a4cc6490d3d525e202861ca92b012c967535da6ba0afa975c10304ed47de2cf85ad0cb544161e69104a0fb166c9754e7ba0fa064c73d44458c62085a0f4c1b904d207a221fc43f0a5a1112697cd2f23ed46461fd9190a9270794176549182060ce2a47c50f22bd195e2eb862f0cad523627884f305cd1bbe2cc85a90ddd522e81c8f2103fa35d2697c15902ba34baa44c1e505d5521e2ed8049124d0b7616e82db0a0d521638987bea5431d3494c92a0a90713b42ac54818baa175c26f547f8b3616a432b51f7a3ee3aca94cc57d253151f6a229156a8f7125c99a54798c1e457a934c0cf24d151de3aa879ca8eb036c24654738a2a157c36090c4a8e31af4862546f86964b92a36d0611f96088484b546b892e2d82a34c74b02694b762eb92dca8730f2463e528f8dfe4a3a216c83b0c1e15ac28786bd099210b4a1c50c589420e748628586885b10b43b6546783660af226bc51f09ad51962ee879ea8c724bc0b252f18df64bc2a30c9191236214c45787a924f714bc93d545f8d7e19143b7495186f62542a2ec8b51245516e39282e50ed93ff637f86fd16393e6e7cd86bf0d7a2bf27cdcb050d822db272fce6f1caa086472f430d861a3efc7fe830f20950c361868fb506163e6a186c311061a3fcaa2cc397097e141a9b3c6490d35286e9b386051435515e2c084bd0ae61d5404a4ae58a4604845725455837e1734a014ffb847a08e43e04ec79ff63b1c147907ca8a7034c0f29440a8a308cc11882eaa89f0994084544d89d613e40b2410982820422a25c4eb09f2059a4e9c4f113a551260a2806aa88f4d040e785dd0f2d51160dc81b505d1510e27b84c104ee0ba2a20c3cd00d550fe208840b0ba2249aa1ec7df0ee940267e59009061e4182a1dc953229a0c4aa1cc4b90aca22aa8d0c6fd23411c9e39384e50e5d4a660bb9298a86f0b1c15e86ab04f150d60a2807d02c950ce3aa838d0f75482606d88a38966482223cc57d082e0f041f488a3116e234c0c884788e1b1c4c3868274a863053c1c3819ea85f036c33f848ea85b199424c869aa857159496453778f9e4dda976c56b25d94b5628692d491b7144c46d51c78a2a471a412c50d104914262868508922717344894acd8a262b325c2c49f17091f962e787e4959f0a0c5675399829206628e7c29b273112ee28e91ce81fb12ec07e441d87261072a0ac581282931762ae8c5c89ab176c26a54298bd206fa9cbc05d272d3dd604b8f74a47f010423541c5829e48fa0d5c1ab03890e8e01a83a2a5c30aec9704a758a3e29d2a13c2671ad54cae332932b0f55509637e87a8a847442425388ed2843247c34f5105897a4412a0fc49b078211da243c559013e121a8bcc6fd22f20ef2a0ec2c7057a1aac377541b82fa160c3ad85750ab150660be8198a82f050c0b5886722ad505625f83970a5250463838506a7e31d449bb53efa042380421c901aa7d71b7c3cc53e5a7ca4fac14a829f1e414fae810906d05323cc29f2d0411eba0a448364ca5994a31341468d04a58b4b144a54f9192a620ec1de4d499a923e440ff81fd1e454f5625a8ce2a797057c28353bba68a3ad413f8e90a76b155c3ce4f919b3a3e440f78f54a69f157c9a753af9aaa3c7a9b0d301218d4d7e9b0935ea70f06ec6f382271bdd48de1968558a3ab20b40c64ce3872a0e5c0428527081532fe65f87cf0b6a321c67151418a421362674c529097e0e5c38581470a0d338e4d089a91992160425f8707072e14a4283814327f933264b081a912c9) (q (ReplayFast.packedGroup 6 0x10669fb800b1272106451e8b53222e2d9c1ce83d70e3214240b18ab900da01fc30283b716e2187425192d5210206140788e288a132d4c88b8b67073a14641eb87190216048c1db8b710bfe128c96a8509157218740fc90811e860ad40799051031238a249cc1a508324fdc49c800aa5ff2cf450a4939a22e24e40b1806d0a320f5c51f92130bfe28dc99a88eb23ae0fcc1ce8a3a9273042c51b91f3147510669fb800b222e4bfc0b889390832021429392831ffa516c5b38b77162a143c1ba813d16e2517c4989471a89e2ae2a2fc82f10a606543d680c10cc21994a5b8b5ea8b7069497f4939a5fe24e420c5219a1aa48640124939834a24e45b8545386920822a27c60123a124e69fb80850a4e4a0c58a800b222e2d9c2878b53157218048e886f19272247c378943da9320822a17c141023e0592378c49309321bc45af441988324bfa9a7c66514714bfe51f800b27ee4a742878a35146e28f4252933511d6235402c93f7010a149c9418a270a1e474450a52a18d664d3a94ed11714754a6608884cca52b004c010812aa4fb4c9c6b5525d812a02fa92dc0b1161d494620f92fca427129c2528b3ea327126c5b049278bae249a8b8d4c50cc219fca86515f896a2d1288dd11b13920bf44ea511b85fe0c0455450e7809604ca26ac04d09a928ae1ce8a2aa17f13c4928502991c221326acc389205130ae13190b10f3d2f6601290d5012a156404f80f6819f535c06790be9587149c0928050929f15cc25e875b0f0e0c8488d8aac92874dac34e48f38c021a72378c3c9285d1aa603d815128a513260dc81b706690af6375917084c308fc3e0411594e24452005c00b27b62dd2005c57d0016045425c86bd0a1e4fdc4a182bd16e2098458a813d0dfe132425884b516be2d141e085ff2529132628786bd0ace13245a285ff0d51132628786bd0ace0214293894e84c34fdc15e8b710e321f7c4a181150d7a159c2be9181168a132457f826109261bc48ad8b2f23262ddc479818707791bc628785671296251c6ac90e724b6457a264c50f022e206c479874d16ee46ac597426180164fdc15e8b71022a1af44a19181168a17fc4cc87190fbe143c2b384b90de224cc39286fd16ee464c597915b1282252c94c8d59082a457c264810b0736098430e81851c750af60d2894284c3058c03f80bb06ce51f48ef82610a860b0415e84610baa0742378c6bd0c1e20ec3788b2f23262ddc3a5912c929f484c2fc872502c624cc08594789287002c9fb81150a1e159c51e8a3f128628d4253910917b2497447549438a1e1af42b3857d096a0214293894f144e04f437f92130bf2457494e850312851bc63a6856710761dc41a582088d531c94499860f107654248af81870edd04569fb81150cbf2d9c216c1a5147504560058719022a10b432f87190fbe18740d2951116e22b0c81e465f885a15bc38c800b022a1f7c8b1861d083214640d28aff16e22b0c55c86bf06a641a417e917906ca46ac5bb442d8e32002c08a8523147a28fc28a8561085a23ac46a91d70cbe289c37f8a350bfe129c46d927d05e6049c5114115896a045232fd1631446285435f94ce885b161c8848493146a04561b18125024e2f1c97f81150b9e1bc220cc1a5168905fe97e90d4822b148c2b884bd06c60e9404286a90242102c27d9111012a108ca274059947e180450a400baa061c642be817f0cbe27ac4c98997147a2d4c5b386bd16e22b445a2808528be2c540058b2f22ba058c282810b11e650f45bb400b8dfe04f435e8ad10c8a143c25c856f02e215f43a6842d06de4a84615945b10621fc40ca8419082e043408a85fb00b2002aa2fc6bd16e22b44958cb452303051c8ae4c7d814e063232fd09d2a0605fc32f81a5147631f451f8085094a2f648b2c10b02c542760d28a3698fb158428a8a3b28e228d232fd3f5136905fe0bf865f147a2d4c57f83530d7e2dc4a2f894711aa533c55c406580ca07aa32fc17f0e3214540d28561146e288c35f87df147e12942c388e711d223ac429883b11aa4594958928f146229148d58a2682ff1c643ef918127ea06948b18b5316e2544455c8b150c8a180432f8b2f02fe24c449c8853123e45145bb83832176198433f869718ef12645af417fa3024fd409381a516a62dc48b1951115722c5432f8b2f02fe180432289951332148c2b781710e321f7c2be8b3d23a21c9c5a284e10d660214a1a8bc909ba454c8d1854107560eb40128c7716ee1d2c8a289531156105c5af84b318f931de63b949f2139197e09e8601132e264c2b781710afa0d343a6836f0cbe4bb459e91d11282252c5a284e1105e235c0ca8415082e0304a37c8a316bd4606a818a3d136a28dc51f85150ac2458c35dc4a5142a289c2c386010dfe0bdc8c0465f8e9a04f41a681710dfe0dbc8a882550ade24c4499882f10de21f441d819505b20c548ad946f0ee60764312808f04161aec32f4af795ee2aa459e8af0aa270bdc5605511962a0bdc55c550f85ee2acaa86d24b1471542e022812caa13191c1045507845208746f955058bae1962a81c1a7034628f228ec51d05f21bfc9494937896224daa80c1a5144553fe2ff8605157553f651881a913bd53ee302939ca9f3069451a54f78b421962a7ac13d032953ae17e94eaa8fb051c0b189d328f921968f68865291d53ce2d68658a9e3) (ReplayFast.packedGroup 6 0x113e5b3837f8d82466c8ac872681e32ae4302899513320f5c2ba87190a46348426c86b30daa1b9c1cd837f077e0f045af84b10df24aa43ee861d0a11038e55c82fd0c0a26544cc806d017603c40718a3d0412455c1a781bd10da2d9c29181211a421364359839b089e0dfc1df83c112710fbe0c88059083215f41f781a5144e04f440c43ef832254040d28059019e53fc1eb87190c3a285451f82fd094e40f481987dd01d639940c98d5886ff14643938a7107dd033e0c880cf15fe0dfc5b386c116e22ae449d94ce86ff01640678b710bfe064457f83d70e32187455c82fd06fe2c5465b8ad086ff4fdc38c85230322058c09280cf08322ae402c83d70c3a26544cc8a3d15ca2dc42ff8aff0016051c1bf86f116be12c420f80f725fa2482378c00b27ee06440678aff16e201642ff8ab9028e0bf428c83c1093a1bc448e91a10d3a2ddc330916a86ff02ec104846b004a0d3c0de8c491e5e3d641b087dd06fe253ca49493b9266183c8cd8a3c819f064402c841927ee15f456681630216069449d80ce9aab129c8c9493b8a4605ac09b88198e3253fc1eb861d0a32289c6aa8a3f14461bfc179893b094e40cc65b881909620f0451c4acda7ee01640c881a5142a051c8758a3f144628ec25382fd0d8231742098acc8e5f36447a481ef1f1506460c8800b27ee445c3978b1516ce12e45b88ad1157139f61a48b2e95a301642ff86ff027a146420c857d05ee4a4c1df83c112072d7c258841f0df2090c245472f834a064400593f7222e016451d8a3f0aba442447588d51aa9064600593f70832445c02c83d70aea0644397899501de03d4481493989162d7a397c1a50e5d240e03f9267073215542118ad122ae05848ef472fa7ee064403f806d0016106488b80590a320f5c2ba8a3b142a15743028a3f094e442447591d723720fc451c83bf096245da0c8d3f7028e002c88b805908324a0c85f816309de511408f81230e5e2d9c25c890309622d7c878805907824fdc20c8b710bfe26640a390bf288a14641eb87190afa187498794512102009421180a50aae06048b287dd16ee24e473e86fd12aa0644450516587123fec17550f1933243c2481c99902c6048c08f8147217e511488b83d70aea240c07b926708464c32481c99902c6048c08f8147217e511494184ef12051cbe0d2872e920702ec01280d321011cbe9fb81630246047c0858147217e511494184ef0016106488b80590a3215d438c8a3d1476157451f85ff094e442447388e911da22dc307891f238213341cd86b30e5e12c451c83c122ca240c3308665148a45ae3aa94c4a2cb2594878c0bb01ce0094840c1e528911cbe51e8a3f094e0f5c30e8a15212a40cc6c887dd03f21d547a49423056a45aa216d29b099901669fb872f085a021402c90f121022bfc58a8b670d82143c94789330c1e466c8b25081a1e2016421693f7010a1cbc0d29164819f288c51f8a3b2102285202cc419085a12d49fb8527010a1cbc2be928300b2033c58a8b7116ce04f42b491bd02162ae428784b90dfe18048c051bda4f24fda067c1a500b34fdc21680850a4e4a0c0058419096a1cbc2be929d147e289c51e855d027a033c08586ff0a1e12e451f8a1500b2460617b944f252624cc1df860f248d033e2878963147a02142939283144e50bc25a93d5286a468c50a840b289e0ea449d80251556033c62e849f14712d0624f8b40a2ef107c93380e3091545965118a27147628f436082f30dfe143c2ae916522ed43c69fb814722ba10b2568d2830c4201fc03c811f004a108c05d92668e5f4fdc29184190e32472c21646bb834a258a216d4f9168910662168b530d761cbc216841915fe2dc45b386c115a12fa627c814521e11cbe216872f16a5236e1a7933a8e5f002c2b993f70d7610b446d94ff16e2128c55c82fd0a461cbc48e943c91b7445c57f442da13a460446d86bb28e610b2396c60505fa1cb246dd09d0a2a157c35d84a10b0e46045f488eb034a235451386ff05e6236c51f5181883254026aad2ff144d2fa684e855f27ee1aec20c8be92a024e9c37e84a11aaa0bf49ce4d558a2a161c47588d529f61cb25f4c523028e12f42c087130a0e0efca7f909d0a2a12842af858711d61bc68eb852325120fc235dc41927ee1bc435d8b53168a2ddc57f8a3d010a149c37e8be916ce143c08b92cb05e653540b54be98d761bc49fb8b4508322bfc00587190ae629d45618be9162a0bcc3ee8d549fcb199491e8a1c9aab2bfc55c81d31e4e06f41044be9a7ee1aec9584bd9a5ae185a35dc6bb29f121d6026840a8d7742748c086ba8de310645f48b53168a2bfc51e9181162a1bfc17986f116ce143c08b92ca8de34fdc0058573158629d40428ae5097a10645a9918116e22bfc58a82f30a4e26544cc87550b022ae40e98601217e05ac0a2802528ae1bc4a6786b3155a21d45ec91911e3e3fec6aa487595fe2c541798b2f04e2094443a8fe501820fec07b5181a3024fda5f4d3f717d20214a7c4be997d24272840c5150aba1b0496994ce97d32fa435dc1a50abe145435d8a3e97d3420420c8be9034a12949fb8163021628ec8e38a22a1034fdc0a385230b021c4c25e8507077e002c3aa81a5210145c6252946aa103157c28a8a3f094a161c47388b722e13b4e0d28a2692732ddca5a91bd165d142671d81851da5))))) (q (q (q (ReplayFast.packedGroup 6 0x16440f048f18fd643f4698858f11e1555e9cf8ee503ee1cba9cfc1bb03fa1cba7e0c1df273e181a6b1cfc107ca358a68ac02f1a2955561c290b2aaa715c41d28460aaa30e3407087c10aa6155c24885030341529e36094a6aa9f42ac85086af0ab155360a0811f10f135666ac87d30fae2deaa0ad415135120964e990bf021601b4412430795d218c41838216aa97094417882731fbd552613f901086bb189404680b906ba082aaa3c4c104ed55160a18198aa87227c4018072a1c7438c05c554187ca4e52a7bc4392729523e2cb94f68ddf1bbc8ff4f9b9f362dfc5b586c316052cee2e48b3a97d305045f443bb8bd64b5c1fa83bb0a421872854d48f21524164341905aa91f4174832869120d5456e072819890ff1af48ad887f291d54fe8138f3703da3e228f8c14302d6505c07491f0aa7b050413c553b82f60662a9cc01104f1419ea9c87230e3e419aa9cd0730e4241a2a9bc1f903e63b82a58c5e90c5632fa9a5cf7f03da3cb275ac75526950de675a8379296154d614f8f0285130a247f45533aa660a0c14c8f04aa673c5c1468fdeaa6316d430b90cd0da6099c93a552f863e09da9c8c5c504524e42a96c143283154ae45b8853143a139c3d344138f9e1bf420955298e160b9aa93c14705cd34862b783551a41549643490fb007e04caa91c73125d9548631a9334a8770944a1d91c8aa3f1d341a68175062547f68fe85b4890f121c3e048518e162142960c6ff2581220e3a68251068e220aa8ec14500fa431aa8dd06f1e6e08747dd5519a26a29caa8bc5cd0e7d54560a7819aaa23125c99a937311cd434686888f0aa1b1c1c3df5481a902137c5e4845d0a3e48e2613c4bf098215342a78c268d9b171c3665479974e2dc45bb87c716e944ae2e883ba910b10bc1ef839e8d9b131c1d088850d991b2626383a1110a1b227fbc4730d1a2d82754c68708e612a26f7c5a10c3135566aa94790fae1f2c5bb4de78c4a083214ec5ef00cf07740f580670a0d0a1e89581c6850b0a1c14e8de7053e0a1475442879bde0a1c79a828f1e090a1e14382a11e2537be7418e8705123a426f3c29d1d460a34761429d85460a741458ff69b87379c6f7822b0442370aa84c6a504b954162e482a3006e071aa81c0c5102a2162a80c5bf038d1c961668724a9f707b40e354f18a4e4444012807d08153e2e3e492d088f7214c45b866508f6064c7c554e981c250c2a6ac14501a20662561c0850a4e15c41d28363096a2b0c2058121222202ec90354b58466378aa57d4af052e0a2c7f554af9d6e09fc755411981f60462a4fcd8707ca415aa49c3cb081d0ace15990a0a8fb1094248547996fa1f345b84d559aaa2dca7f2c4991fc947568ea88d0a8d704040c14a558aba157c2b18a54a8cf1e0c358546383ba07ac2f7840ea8bf1f4ca2f4cdb8a2a336aa2fc6bf29d11c963f587a1276e164412e44138a2a17fc88484130e49516e02094578ba6074aa22c4c3097a04caa1cc523024a518aa1ac6ab04e550be0bb813d06de0652a15c05327e300a403a53a78b7217941f386910c114e762de889322f70e7c44b8844a04b148c8bd40518a3e014231cc639042d3fa68128f131fee0a447f45025a73a3cd413f9024a73b09f41428f2488f722dc429847aa73318c4316833aa6a314a43a04e8980be021a6e6d3511d1236c401c8dcc9d1300c401a8e889d0b3a141478f24849309241ea42d98e060b629b9c5790abe49da76cced9208a0a5c7b2532b820204aa37bc4bd09821bda23ec7130f8111ee23e847b09ce486a986c143033d4bfe5118aff034a29da97ac011001a09d42d181eaa5ab0f941cf4eb59d5a3ad414f8e84a5a7045c1a78db6a30b46140bc9416a583145496052cb96de1f3c5b452c9962e1f5458d52b192fa4a9e0a3870b28894a8e30986111b1d4a76595837316c94a6e59b866516614a5e2b087d50831245e3708521122d244e2928912a4af1c3c92b4657889a195a949c50d28554a260bc9398a48f146494b523d8ae64a9a91dc7cf26e5477e28692a2a3971f3c9f851bdaa0a118a31ec4210c79468636e8bc6a3270efc273923b0921460630883cb081119f633e8490a2ef0bc458d516f87064a328b3c603284545663088744a1eb4b84a4a879ea1e30c5c17550eb8baa1bda135c399072a11a20f4c26b03d1432e3a58772a157130c2608274a10313d424550338cfe1b9a7c5c7ad09ce4caa732c211014936464f887d513d935665bf87d516f135565c087cf16f12e9e5d38b830faa2df25d3c7cf0f922dea5d2c3cf09152e8e5d187d517492e8e5d187cf174d2d065a08d55168d2d062538b409a43191c3b94ccd8a42348265bc6130e8530ae96489d505e62762572c4b328712b461ce90ca959b149ca574a7181824bd24a7c56122cd24ee32584409273108c052492198561b5c2da86e91855226e666821918f520667808f5f04463762393c4c10de91bc60dc94668dcf036c302c4b10a13107c24644afa1564a3c4ea444f903e226a20cc74d0c8e53c21f7c57f22dd06461d884d882bf44943cf40f1912e23fa071c41f095e4a12067c383228501662da90cd21e9002e38c800b27ee10642ba805907ae0644067806d07de26644ca8aff1572181417e80e301e2057c51e844f0aea23e4211861d207a381c0c4901f0f1603d423340f195720bf43028a3d01e2) (ReplayFast.packedGroup 6 0x2b42856c03b21594f4e01493d299c71f2c671467186e219c2abec5112af922162e18884929f1f4c4a752c185e64b02437c55f10dd510e2619442967707e459d55838c562b5a68ac06d1a294a662889298a42b1f1490a4e8980823a22a66c0a32999245e2b88916924315d44904479892a11e2568c50f15a110b6287842ca47b148c91e493b8ad624ea396c5190e59510e27c9442a3f715948fd539b8e1217bc9cd555183ce0baa92bc76324ad42b62e590ad03554c6e024892d08ba4c6c9524909855a0c84083890883930724319471d9e4e3c7c38e8f24aa6b06f469d8dbd9e3e07dc76f46c985160a3c7b241918ae206420cdc5c70d9102762c1855909f2066a00fc1b7001e007c04e90c89b6736d46de82831b6551662e293928107149c0418164a82b030c9fdc80f10094fde0ac8302a7d32a3c9eaca870d7a2a329ddd3f727d14e1e2cd8ad2a6ef19fcaa853458a16206a978c133004a051447c4137826e4fec4cc4137826e2662896c5352259136655682bb09b125ae15782b109bd04de4b58137130625940d4917f12c14ba6279917ca437486c6a95221a452486e2829118a397239c62e51b9810a103a8a0c55f082e1d2c9bb50c58e064312894c6650e061e9a862c66524353e2e30191b89d0b15c48a04dc38e0e1dd2671c751244133260a79583197f562c125819e8ee31af43b84c8788d203cc230451d827214724d0c74d0af2105c974498d9ebe390410d8fd8931308746474137933204dc4d0851512e626344ce8c87093e32fc4c4858711d62354a278cc8997f26844ce8c87197d3326ac4897e997f002c4b547718ee220ec89449898ac62592437c50b218916ce9dd934505060a347424137826e33244cc45aba70e370a24dcfe905ae54d4a9942d79fd20a54a994137931a0e542d585af0b6616942ce89991f1626949c189910972142c2ae849b130e338c9ea84931312267420b8cbf12e6472c62e94151352239c4758137028e42cc3aa8cb10fb221bc45b92f112fe0db44bd84e705ad126e4cc83951f1626949c185ab0b5e16cc2d2859d12ca126c42993732bb214a4a2c814312fe4724a0a449b9332126c4c885ab0b5e16cc2d2859d11ce31749b9ccbf13393e2e4cc937313124f544c3851309363e2c4b255d9834a25aa9b9c99912ca05d41a695d90e9a26642d585af0b6616942ce84e126e625044ce8cbf25d9576624b8f8b8ac21d3429481a512d651640a1897f282a0dc47c5529182724a448e455298dca54a2aebc52309b154a62919528a7774d149dd828105163c92a2cc70b0b06053ca2c55d18a9e152428353b59b8e379410e8e088cdf150c9da466d834a2a422c7c66d0b1e19ba9f6d3ed15212e86ae88ba3174157562b98aacaba700440c155d197061f4c5bb55cf8e161c4c3ee559b8c46566a95ec04b056a11aa59dc29916750e862dd83e50741485e02581d085af094417782d687870f041e192bca36b1f148f686bd242d45860939160a34f46d48d345c1835a179c2e055cdab9a3ab40ae8d2aab9b05640ab8d6e9f2b403c81e82cd1f29572e0c481871b7557262ba83eeaa571994a95516d8a46219c0be816729aa45b2abfc1990aaa34b236bc6d72afd571e2aa8460aa53049c26e4269aa4a09a4a9451658e264592ae2c38d261b035c98655c3824e55caae0c5d10e7d4ba697492ecab7f050cadec0d7033156ae0708adaa66356ac901816292174cc496f424992160922338c7030ea2474c33887aeab7705b419f4f6b9ef23b7c1468f6a85671aac15955b9856e4d3297dc213067d4a562b984bd27061b7486d873f06ee0e542e8804d252a13f43848705265616d48ee92faab6f4d2413c82c700220742869c75721a641f2adac5a30e2a09dc1735337810a4574a8e816302824cdaa65c8bb0e3a532a96ac02f25a956ce383852525461d12ad8c50d099956bea9b8d50ab5b12d423355ab809a0eda30dc5a30c3556a69a0934d0f314bee18287968c1b014c1f2807525f61832a84c2832a11569e02b8d310186205442555a58c5647faad1c455232144be024912eab43174491c559f8d221c841f381ff0c19540e04784732a06083aacec15b005601daacdc6870bce11cc062866b11c2205aaa1c053005e170c1ef9543110956662918aaca74307dc2f283e5005e170c9ce88930c924e821d0c03907411c9607d8724ab2f01542f281f703c1113e4958039098e113aacac24114e53f062f28fc0924b010c95241c986420722227c44f0239081649282050b29564e15b92deab231acc993558fa1c21372ac6c23b05d5562e0e28557245d562606b9430ab0f47bc28355858e1614a48b491010e81560e38982eaa5a31d44968558186de2cc2abfc75704c54b962b7835525c9486e90d941eaafb04448e0557b8ae612f486d86dd27061e5c026886325494bc62bb924b25e22282abcc707244d121e88c83850ec21414243819caaef05f42ac433386620cca94cc569253155d6383922880a304a402855738dca3332ab8c5730ab155be2949184904b1cfc9a885f9104955b63729024aad701040b15569828647c40b35567a5ae1862922d24524c1559636886e1111d25de2928976aac7050443c55618a02102aaafc5550a8612d41d480bd08c52f662e98bd887f3141c1fc816aaabb06e40da82e2a5ab16f496a555b82fa1d841c2833aaab3)) (q (ReplayFast.packedGroup 6 0x2cd43ae8557038a09cc58d91770c0d2e8e3aa89f0974306945ba4acbaaa647fc5e34ac78eaa2c12509c55713fd28063d9907293ff0e348ba46f78dee3e024fed15702c9273e291913c91173ef47f8487b8aae45d2424c04b28ad20f63b0875d0a52051c1ec92eb02cd207e8de865c8f43153c2c081470a5245a4ad992d72b091bde0fe8ee08ddf130caa3460986f62142303c2511fbd0d6e1ad914b19e91726a0e8783058d16262c48cfa8b23307468184c719dd16266818721197512fe3b58cfe87fb512c7444031806600c460643b7897a13d4275892729b2010c208435b88623b0a12ec42b125505a60b58356826313e4275816a80b705ac098400184ba2ed40008c2909f213ac02d92e1182256e43fa8c7117ba062c636816902b626d202dc25d19120d6c0008c29009632245da84f509ee13ac87081d118f231b42e98c7f0e86103c39081ff00b50d6e636825d182213e4275816904ba2ed40ad80011852153c2a684bd09ea13dc8708c79098e273c0f98c5b047608f47fd8c85092228044ff866513f9097663680011852153c27b853d09d609749708c892802502c95e85d918fe1d0c638879f19021c843b58b7e84bb304463680011852010425e84f709d65004a0590e10bba31fc63c8c890e86131c3908acb03ea097462d4357897a130c09643038b7e07c42f28608850f0a8c14341198bd20462000c00118d9097625f84c3036a017c01285510a9a03bc07480a484b32e845d18b7283c3161455c41d787ca576208cc4c1097e173495940018002316c11c8c750aa2153c27c823b0342300427a854d047a124464284f71ff6064c5428cd51521024e8ad93ba80ef1c8455e405b87ca2b1a01bc045288900263c88fe88003075c000800904f60a4413f8259288631c418b8c6a801307b425e8037107e200400485cb0b8a17242df8c791902322463f892d27022f745da803300aa01d403883d702b613546084009806e20fc400807718f200ec0048bdd02320b3463581b903c2016c04941e183da00dc03b8c79007630041438c850482000208cc037106e1fac00081ed048243fc2f38c84801300dc03b8c79007620f443d881f106e1e843f5800103da0784004811918d6097416484bd27ee0c0c6088155007e485212ec1ed000200dc41b87eb0f4201dc63c803b03c220f440f8009044a0464635888b0982130c13c830906ad04660c482cd03ae13dc27c824f05d2284a004cc710012322412e8c6b06b630440ac818502310d6e01f82b928890026638835b18220edc63582cd001254221dbc4c109860c5c155827686b705640c284c70239097626084c3062e0ab413b41e1806e01dc63c803b107e2004049c1ed04b62ed203bc07717ba024c6388225041107062a684bd0a7a0782049c83f100201dc5ee81c11082237c00081ed097a024c12e8bb527020ff49018c7f24da114c2f28c8919021c8430386830482321212ec03303da096e02a93ac812701dc5ee803303da024c0e0c043009a2ed460880550951024e63d884111be20fc400854d097a14f40498c7f0bca07041eb81e1a4ce0eda0e0c6090c161a54348868b0e4232346408c8519121e1cad24093897a4e048958bb507ae015403a40779082237c41f880103da12f402481c118f6024c63f938122562ed41eb802d00aa057403b41c1809212f4ad1845518fe521c1db85e519120f5c390860a812712f44968c810092179434886090c0e0f5c390926d191100de01b94fb005a00cc5da80ef17b900de0f681d7097a13dc27c85b70b9617142e485bf18f232046448c7f125a2f740e0822518e21e4432e86f72b061bbc22982ad190a1cd463d82e918d63234166868d162d00060f681d7097a13dc27c82eb18ea0b3c12c8001108a20e401b85cb0b8a17242df8c791902322463f892d17ba07041128c710f222c5c32e95830dde114c642873518f61a3464640378002212443d8845107213dc27c81d705d6096463a82cf03da12f426194fb004e00dc608830302aa04b2000c4f709f2075c175825918ea0b3c0f684bd01261e8441b8001231e078463f858929f600ec0168c7927022ed2000c1ed097a000402a94fb2a022ed42e58c7f270231e212cc27b04fe42ac635409398ea0b3c0f690ff012631c463a82cf03da164412c8c6b04ba002600481da84b3179463f8c7506b6321416784f709f2075c17581ed0982130c0dc827904ea0aac156835f18223224ac19505190220fc44e81db097a015c02a8c01176a4e0402d8c7917ba10e4495409398ea0b3c27b84f903ae0bac0f685510a9e1304261834105220cec13c8c6b0616096412d80092ab1016e01e84bf0986024c02d5483982e056c5de540989d6520a254c1ef005a0a5c0ad940929f50cde1cf8337095140a621795dc8cd7179c9d890290cd5552623993b11096205406251cf853255228a5c43919d53fa62ea86f69d8710cc6774ba18e322e843e687c516e93a461bc83170b65126e286914a86f30de474891cf1d0e0a647614289851254cc7f442898512126a91bc5cf0de93a461bc91cf05220a5474842a98c4e4efc154820a865f0cbc91b559b80ae566aaeec88507be22644618ea8ab37022cacd55db8fba1f6c39a879ea2271c3c8895215820604b242bc5610a2a215c90a4d9387ca364a366c0390d99033e3b080ceabb300bc9ce4ad18946) (q (ReplayFast.packedGroup 6 0xc40b490e117ad05a60b482ad01ca03a45d480ed002601345ea815706ae0b4c5f885c504762f6c02a84a917c50b4e16983b686af03940748ba9009a2f540ab853d002603b45f6854d08ce0ea41698bef07ce07f44e542d3805a08ec08c8bdb17ea01540f7807105a64efa156c0e501d22ea401680ed0a9a14f40e08adf07ae119c11d823517b6000402a81ef00ea1fec3fe883906ae2f540ab950517ee0ab45f28187043226ba156c00917c609ec156872517c105a6074816a8063098428380e9171600c40268168806303a48708165047600c205bc5bf03fa3502018c031046a0004046842b01d21be45d7821b016e201487e8ac704862f4237cc0ed046a000407482430062023421586f9142626e405b8b8d100a31a487e8ac69373086c59f8c0d02ae26f44df849f13712e3602a8031011a02dc40488050ffe43f45638c4f183e07bc0ab8070967f2cfc0c28bad183e10dc6074b8b8a0e039413080ed01d22b7c0268165170b035c9dd4b3f830a303256fc4bd287e0702565c05503de01d2563c6270415284e5e28c4319f210dc63149ff8436087c61b49cd8b0a2e424d6c597280526ae0fb88c084c3141c4d6826101d203b411d8c6301ca153429e8463178a05ac65a815d03e6273221bc08d03de086c154426181d203b428389ad178a33ac509840b097a57441ad89ff086e26ac121854d091233e45c5866504c22e324d5c54d097a0f941ce8cf3135604642448cf9173219941308b9c886f10dc21c80e901da2f1426084bd158e0f941ce942319e61f0c96585cd131e52c43dc4ac781ae29e6a7c8a8093ff2da41ce8b46935b141c50980e501da153429e846301d2102c4ff8ac717820f9c6768a7906b6128424a84a3173626b408c848894f30394076854d0a7a118c53c8b54958f03b4072854d0a7a118c2188b5501ca03b42a6853d08c629e62538b8501b62e3a509c0e501da153429e846301d2102c5f68ba917d60f7c4ffcb3f168a12945a349cf8d9e1ac24e0c57508cd230601494be90f7148428346178ba6185a438c57508c520f6292840a8f6f3f24717821b1e951ece09b93070d0107562ec81d48c0f1f54303475fa64a04ba3aec75d0ebe223c98847a186f24bac1444311a09a0c447fc46f38de6068c0d289d686230c447dd46f3938206a453c46e19e4e0a0478a4607894a548497643d98c3a41a20e2c3d910f621c43ae87550ec2155c1b281c50c0e1b843d986f3059209cc7f687a122ea2a223d0c7b3069a09447f68c970f8605d42b7875f0eaa155c2a98749268a45d45458a870f423fbc3db8a81221223a441d929704111ede4b48ac309662a0c4d08a848f432a2c24984a7094a2a045658a828de71bcc37087b3038a0f6441e8557162a06948ba8a7c8dc3181c37981c507b221ec37092b10f422c543db8881834a29f23dbd2b10f4225fc29487070eba1d7c3aa87490a9e15042c0814325924d145898ac7236616d2370c1c514260f6443d8871069a1d843ae82c904e61d541b2860704a2326c7fc8c970de605d42b785530e92273c0d2836f1fda26644ca88c10f6e220443e8ff50b26235c4a0942f018211d45af88a30dce12342488b71168a2d4c24983bf079e1a248ef86e11b1d273e3b0875d04e63fe454487d515151e862c08ce90f411bde37b8d508c0f07142ab89ff25fd07163038557038a2e8c4ec41c58c0e0f642ab81c48dc31c1c3a4854116ce148437089170f862d4c3b9864516e107169dd81a9038a2c52303c871139e1d843ae82c904e61d541b283d910f60d343038251069a06a47ef82ef1391181e30389ea939f2b7c1ec46f387b21bcc4e78adf93aa06a457f49cf95be1bcc1ec875d0ec2155c13982c9139d2b7e37987550ec20d941ec887b10e20d342ab89cf04a2181c7ef82f313dd280608b810f13d1273e9dd81c513b206a458a494f801e483a4a3c21b04111bce37983d910f621c450993c5128e273c54449478d7e06943e9894f128e235453694cf1515273e00587d116e125ee0d28a8c8de71d54581897b1f361bcc3aa876106ca0f6443d8871069a155c97f8aff22ea1f4c500497b92f225ec3ae87550aae15044e78121024a4bfc0a194d515bd21c61ec8761165e06a40d28870958f1484370cac70dc21cf2438c7610aae29fc4ff89de87b32f7443d87610aae28c451189b51822290462d87b307b2289c4388c0087b3316c63687b317ba0f644da4c6d98b61f0c6088a410ec21d742ab8273038a31ae0058a0698b7288c43d8c1114821afc3b08a31068e2f744da875506ca1d742a08c5b25d6273c51e86f325ed316e5ee89b514461d84518875510f6304462d8251144e0e241ec4c5b94462904518834706ca3fe43e98a3c98232f744da896512c630446358c5b147d31ae3ae87610f4209ca62dcc1117ba26d4511887b0ec228c41a3896512c61d541b287a1144e09447fc8c298faa28f2608cbdd136a288c43d876114621d541b285570f6630443b0875d107a09ca608c3d9144e3fb4600d175140d2f76511887b0ec228c41a3875506ca05543ae855727760714aa58a268c0f0bc43034bb5822628ea5d1c1c527752a6e31a876c90f71d545218ba3071a2e8c43d8a9a97471d545ba8755163706945474ac78ba2173c5564a9b974606a45638ba30eaa068c54d4ac797462b1c3aa876106ca2cd41a287550ec2) (ReplayFast.packedGroup 6 0x50c940502b872e0e64428475d8eba450a7f8c1c522c907961bd955d03c93f8686695bb0b69079692b837b12a207940f390d51fe13c668158f19051a3f82a28d269296d507618b86ac9fe3097c4a8837b036a3fc26cac5290dca049cae1952902c6274ca0147f78dca50720c8c12503211a5e34b87f7123614d46ca544b87125314aae888ea83b465ca0e5443a84e50fe447916ea84b0f2441e504587020384822848aa83b1b9409395292b860b841dc873ea82f35ac447536f8a421b94093936f2a51500e1dc8742a6df570c9b751fda19a47f29a3c0d7296d135e36e8573097a160c0be875b268e1e5c18284d68b5b050c433858302fa1d6c97594d50ab216b421453f7a54e33a447c53cb809e10329e2c5ab04114ed6245813696df19145b753478b0605f43ad957aa68b148436e91b0a30312d48c0532f978e186298bc3050cb147ae42991eaa62703d4941530f826e4c3a93bc57924ed4bde0a3870b25ed4c4618c831f05cd4b3682c8f2d03e23dfa124c1430b0614a4a0b824902f24b32983c70b2a4d49fe2ba927ea5f7051403c816a84cf1d6c3828267139d2f0e2ba8bc2a43b119423383a7243918260a38608a3c7478c34f52f786f60b9a975c0e12a5909260a185290e161d4c4349525119e130c0818248a5bf153493352cb8ba21862964c3872a2944063a091010e894b1e39c93baa5674b1c26644618b9a43ca1d9c57521620ecc230526d8eaa45960a39164a46b1ba432a9194a45315d43aa93650f3a1e6c32994bb2a3116562ca87faa41f175c206520381d24c0a8ffcae704e9477e1c691db255604dc98951db871a4ddc0708505033d470e8e18d52931f1efc4c787c0a3ab48a48e1c3850a0a48428dec38502fa0cfa1eac01902820f52161c12d0585223e33f8137111d46e66c7925ea0333f7c7b882d52031463e3598bd0a22b03d4232460581b218127facadd277524de06c89369f1712747c54b6f894a1a6a5b5c67f22dd1f2e5b487cb16d50346068806a931f1d543ef47cb96ce263c8c78b6f0f96145499988e710a63fd488a917f261a529459651ab870a4c0a8c7cff52b8a44568a58b668d53053ca8a80d70d52557c47a451d8af21bfc17c85ff093a44541e089310a3a22dc9974ff59fea2d9a8bac527010a535a87fc64904113fc686692fb0b692e2e5c589529fdf18046794b5d8aa6155419c4b138a7e154c3cd4afd8162530a4c7ca3b078b452cac483c48ea7160c9538ce92add14ce95580cb033d0f168a58ff521fe2d445898b691fde2d74ae28991131e158c8ba8b6f0ea24be4381813515fa1454ab78b6a827f14cc3a987ed027e0f144694b5d894e127c5a1910716b93fbe9658ff123ea3fba8bbc5410aa6118a8bac37116dd452e0d28a868b5b16b4012513d810a186287fca3b21fe2cb2732c0bb084606040668e64a1ff43fc0d2917f150d44de1bd8268a267174c2ee874290a3124409b4269828e2144134512b8f8646ac6aa50ffa1fe27a2893c7070f8143fe0d48a3aa1cb02ec8e150458a0648427fac1a913d13fc65b687d516d13fbe5b487d716d50c060a39450822b127418081151f153fb67f68fef1e5e08ac6e84fef844e08a470b4fed9c6a3d4c11290629a9f07c46a74531a26614c491a4f8b8a3601bc7c54bb59302268c1a689628d5f160c13a827121561abcabb4a0194022ed44da4feb95ea2c141a68a229fd336dc76082231d353ef66c38f3703fa41a27cdce1f20de088c7dd4f91808a00fc07b4f79844635d26bbcd7703ee3de276ccaaf05e22722761d2fd083e32d2327c64f1f4e4ed410d8f209a4f446c5814cff966e2cbc3e68b3299f3283499f4cf38dfe336a676c4bd262e497238bc6a70e2d33ae04b81c2985b32d49f949cb93963fac78a8299202d30366068c2d051e314a30dc59b0c35272e4e58f27051a411266ad2cf25be1e6265ac00d002e02fa64dc4ef09e217da576c75b06791836017860c89130e5c1cc8489026d09961328aec937718e43ce4565812e26ea24dc56509351b562b987570daa1e6a64bc6272a05283600e8011017d26ee01e80be8e1f12f4ab8426d8b621c3c13680248d6326ec50681a714c109b613686b0991b0584a2293ca9913045c2b491d52335321602280470b6532062918c7098ff128c1ce843e98f71f3c9994c7998f2055c0ac8d5c98f3349c0ae8e9898eb14542c34c718ae61fa448595d498db15cc26f4c6992162ab2631c1070305316e0088107224d1b86a5786e11d2530de38582ea983f003c9a34c11850630b2600c03f02552fd676c8bdd97ba0a6414d8e9297bb3adc1518f2697a314a487247118cf61c448b74bc58f8e2e3a5e0c74b1f2250925d1c04b25d6166c0e94b9d8e0e07143dd41e584be07941714b9b8eb60d7c90c4b998ae214845564b8fa3920d34a914b8d86da220a5c5d14d2a3d2cfe2aa8543017a12c406c8463008603da56fc41f23b52b1e252913694271d8419f424984920ba24e5c27f05063d924dfd3bb0a0213c48dc49b9825e485415f49af820251ac1af813292df1414278872581ea05aa37cc6f90e4a3bd41118dca8e4b08a410e8de88df3388c79e821b1f7d193e9da822304523bc22e2c095038512a6294896e876f0ac496f43578d06193a169c5c3006a0e7a156c9c9155e0be455e4261808607020b4c7a5163900c628380e504c2)))) (q (q (ReplayFast.packedGroup 6 0x42060458d8700a600a405a8805101e031275fc5d724713a561f383df20d2568482b4925886610c4837892520ad28269b485cd141134860fd9026993b39cc11d8f8898fb361c79b8fbd03de17348798f8898e3022c0594b9f83f2409a5c9c2351ce52e2e5a98b67073a2d12577cb7706ea2c52575d34f1489283e5188a4506e2289a501c5430a820e345014a09a93e41a2501d2330f7527ee5078a110bfe28224a6c21b1c3d252611e8f8886e728c41b98a449217498412090b2920715ac865487395061914547486b847a54fa272c4e5173e43fc5c944e589ca2bbc3228aea90bf166c2d486588ee31bf43a58770803f007c22248279666002c53f47ed893a48123a7c1110ad2163463e894c8d8b4f9c54145ad94da0bdc53e45aba3920dc45c540ad965a2ccc35e8b3481532bfc12980ad0b5a02a216cd06f0f3208a4a7d40ad95fe1a5c12980a904120b6405642ff82564caca4842d982aa04bc2b984bd129e1f749c186dd0a421fa40269325264e4cac07f8c9d01260b643bc85d70d890b6685c879f0c7216aa056c2090152094c34b810f05fe2d9c056878326820de2056c10f05b202b217fd0db05fe2dca16cc0ef2b9902b696982d91fd202b405887e921be48fc1188ebb1d7e34ac74a83e527391c567008f1704363e82362c8632a051ae67008f170452408234bcaff041202a40aa82530fb6043c762812f19be33845ba8b770ade47943a58b7316e2191c690906f1296525432e882b1e6e15c448b8659262e18c40b78fbb043606322d6cab905f6409a2c9c3c10d2d1396323864b17210bfe17f8eac883702c470c42d99d0e3b041148db6854f1b9c54142a581622d4a129c0a903462a2456e8360845f042c99d41d98a461fa44859598832b1c54aa840e38c024672054cb77041227ac57f80a916a608bc544817100162dcc0718b67022e4cec4118827105e214c3a39293168a021487d8b15027a0dd438181950f5a030433094b71405038e5a9800b16e614a40b881d916ea4e0c86d86dd02164cec411882910a622cc0718b1521f61c2ca0140e3a7060e6c058856d108e14d40718442845f2bfc5a981d916ea02c44cc8995045e2ae40de92b30a52050c43384bd26ea31c486d8573017e04846e485ad06c108be0a18aff16e645b45b3937509c90766058874b0c964b944a4885f157205960de822e81c719245b840a995fe27ac5bb820901c627ec544817100162dcc89e80a9165e0d84a1d8b1521f621a4a928ab9010a48fc0818b71037a2d14a9995011e6d02a61048b7713d6038c4fd8a89227a2d9c0058b730aea2bfc3ad9137162a2dc40ec80a90a06240c4c9899704a502a603f80bd00162dcc2948993132e059455c804d01524a020eccb6715fe26644c98995132e07645af825381522ae20ecc4b1083e036c840817e81530bbc0de870306ea04f408b8569097205c42bd86650f5a254c4aa89590b1a21ac4398593031a0a9c15282d9032a02b405486b90d8a094c0ec80570fda1d3c20d88aaa5032f0c5af513d80162dcc294817115fe12f463886dd122e4a04597836128762c540a390fb0e162ae43a181bd227a30ec96b528180162dcc86d8121132a06444cc8e6525e105fe258841f02fe0fba4fdcaff133226544f58b7713f62d9c9408b732567092458a92f922fe2cba940c6fd29aa53e28b6c1170ad21bf48cd94d511a22c544168739031a05d459749fb93d62ddc0c884e595fe26644ca84e5165e05d4a1d8533162913960a1916c81c72bfc4f58b7716ea15bc0718a8909ca2d9c08b92b929ae4acc286894116e62d144298085228a43ec58a44e581c62a24104836b15fe27ac0c8800b16e6245c0e987db1e6e06f455c40e396ee2dd43a58aff13f62d9c95c94d709ca14344a08b4510a61e9c33080e314072d7c3328b7093f727ac0a18999132a4a024fcc9fb1406192c4fc49fb8c8e19244fd551982064cfaa8ad5150c8e19245ac551596f6192c5aa55099e66386c10d8fb6aa070c1432d5501837a180c79a87351e5d53ee9708f3688cf119c07b842322ad4cde99b840a929b15a425c860f115652bc20a894ca5374a6c59554f9ab122c52298c49d0a361c0c29854d981c24c0a298c665078214c2242c4850a0d21de3a6881a8a670e1c0a18877287214caa6bc6c30ade0ef28f5c4e523d625025e0c56f1781535617994a6a04b1acc35e90250f9552e60e294b882d72fa40b554cf8216468aa65c8d51679530e0918082917b22f4a65926aa97f1d2c69049db8fbe48849dd424b84960baa426c9db073a27722e0c5c110994ace28786bd256552ee1b6918aa963108c93354a78ad2045ca53419b883e411201cc039033550ee3a8943a86031c2c18043578b720d5a664c38b199140a6017902890af1f4c42b50b58d1642d29d3c1f7274d5076155941ca37b1d848de4ba3855e2e8a05bc02d016d0b4e21c82d2939f1c144e754af8ad255f2442c02f110906462918190878756dc139439387260f0a1fcc52707f10eee2cb83baa433132490c50c58f9e431299bc395266d2fa627f8be8a94b1734a58543b86e250ea516c0371459521e04795a6a1a7434c3cc539f80da4e7aa35c06d2aad515e75f81851c2d0d8e1b182b9178d19ae239866aa2c3050c8b05165871a1d72243c17d090d450e92b943e8a67051c1c3853293fb050c43389fca19b) (q (ReplayFast.packedGroup 6 0xf7448083028cd73cdc19790690bb63e240f880b320e2020c21593b1108a201c44b803b1c3e2e4c01980b4807716fc215845708ba418482b803b2409176e838832f20d23cdc2df83570166020c21582311f76086c70f845708ba418482b803b07ba0e7c44a88dd216a48ca197c3571e6e02cc83880830856176c7c4832f1f76086c70f845708ba418482b85b90c9b172c01d81ef00aa0f7c8bd93aa865f020c0598f3706ae176c7c49071085618c411a8ad71ce60cbc70f8b93006602d440487e12a7e4ec2197c0830aea02cc11a8e7320e2337c670845708a24294830850928360cbc239904d0326282a2edc5cd20e210ac11d90f31ce60f5c1188fbb0436023c70f845708ba418482b84730076172c1cf8895101e0d742dcc0ef1b0d0d7602980c486af3cdc1ab90691a422a921abcf3706ae3eec552953f016617348388083085608ec8798e7307ae44ec42a88591132202c4928e1f08ba415c01d85cb073d0d5e118953f154902ce838808320de0d5c059835d1f76088c2ed440594123e221aed06f08560d74a0594010462438483485b70bba3e2482b823520e60e447398057141206b434185e30c464eac7e0884511c6236435a864c86bb41bc79b82290bb502ce1ab907120de020c2158d8706ba10147dd82231c3e4f5c83485b921c24e5405944059b0e41bc3118083085608c47c4890520d216e434181f7016619ac70f8029046a39cc0458404920b08c47c4808308564f5c70f8029046a39cc04580b510121f8487f93b086bb361c79b835d120a3e22335c45501ca41843358e72920b41c40f7906f06ae08747dd82291c3e188c04182351ce6241482b845520c21a1c3354905a0de08a470f902901e641821aed06f06ae0d7479b40b39b0e02cc82b435d843a08c47dd4357a0e241bc041842b06ba41a41ab890521fa24a47c48aa5141307d4813492984623eec89d9232924b00cc88745db81de387a1aed06f0bb6174c1ae94011b0d0d769eb8e1f010610ac014835d04623e2487f8aa48bb741bc041842b1e6e176c6c380ef1c3e00cc492835d86ba3eea492cf37010641bc2ed8d8701de387c019842b046208d4739808b0172202486e953f2721176e79b8b9f154910169d894d101690b6620291e481e300a4045942b248202d2059d49f25aa03c464e408385b2020c96982d9010603bc70f8b931e6e02cc83085db20d2249410d8fbb233a415c2eb90f8924b02cc8308a3d143e129451045db816641842ed83d71e6e0b6404180ef1c3e2e4c2e683b921f2415c7dd821b0b9610c487145db810603bc70f8a3d124a24a2059c0f501070b646c380b32826387c04190610bb64ae452b408385b202cca098e1f0bb2361c32e89ad0cb618b405b906914120f5c50b930113563e240e8800d0096020c0f58a1bab124eea50bd25322621fa2504c0b305b2176432e89ad016e41a432d862f2826387c9218d8719be33841f084b7293e03b44d584911f1213bc28080672682286c8c18a50816f1d9c47790df0c2e074487083d704f61c6436f804b20ae41cc3668ec48167361c16c8f37016641845048e1f172602dc8348a1707ae2b2c82b85cb250102de6c380b320c2282470f82d917263cdc8ce80b720ae175c9724a178b9a43cc87c8f891f7610dc5519070941302cc8308d871e6e00b416c80e51ce6014c50483d7142e41a47de840d00ea01242eb87fb017e490c46e809720e242d47dd4a179ce6418416c8a3d154641c41ff847314a6129452f4a09816641846c38a3d1d2a291c2528a4e8167361c79b802d05b203cc70f80b307ae2b2c82b85cb2566086c9728fbb0baa173411a90731f7a39cca1587fd10722cec81340b385b203cc70f8b931b0e3cdc0168c7d01da39cc02980b320d202dc10d865d1f7643e45048a16816f00b405b40b385b203b473984b708da03cc70f8b930b9a43e47dd821b018a4fec05945db87c2415c21883df148d0b6683785db1c3e0b648308433146d295e87090569253291c2538a5685b303d46c382d912524e5483449298bb6387c0768e73011641bc49483d707f6415c638c5c329ed24a60768e7326ea176c70f906f07c212dc82b846d0872420216cc5db1c3e03b4739808b26ea361c014906f273a41a489e905707c2177c929804f07ae50ac3fe880718e202d4325864903a6299c16c8928a73b176c70f906f143210e482b83fb07c14e560ff9026a6eb176c70f8d87005241bc79b822901da39cc638880921ba2e7c9c845dba0de03cc07280ef20c239cc6c385db27ae41a41f390e120ae10342178a468bb7361c79b85db043a3eec04b8237017e41c4024902920ad4d3e3ff8072a4734dac99950ad8d22418264ec6832765176e79b8d87215a415c5cf8d87005a516441f88411002237c64e85d10bb641a4839959f204d32766c3923907ae01d40298055193942b679b8d8707be10bc5cf90ac9597387c6c385d707ae2b2c972cf37043643e47dd4acb9c3e2e4c79b8029016620243ff92e51ce608ec5658f88a5cb3cdc70f8b9f28554b4e2ec9400a1c700d4871839ea5732e4c1cd83d720c2103494090df0b8e1974a2a86df20e502de9e680b6a5672e4c059880921ba2e7c9c9528188624e52919c23b1ce548161ee839ea3cb17a4477519d87ba10c48b6c5bd272944f62dc84392a8143fe0f99026972702340458b931f75) (ReplayFast.packedGroup 6 0x17d43338c29034a06a40768a6d2a8a2722435c86b0aea1e742a989c1139b03d4690486b9a4221ac07a8ebb16a916e60eb8d551f7a1d543ce85730aea41cc37b80f50b7230a44e692cca1bb150c93845b991b216e49b492b4993b03d437b45b9973e46242dc81ef1e6210cc6e445b99b0610cc689425b8f321b7cad441d783ae096c837823720e2039407982331ce64184826819308e61a1c545931f16c1096e0eb823701e603bc1199081125632743fa879928f2543412d41d78b723eec83790d11e6e1fd40eb82090f325452868c21d0411327664e80b3173d16e607780f3041242042dc93d70fea30a43cc873f04b516e664e80b3148d075e2158f8927ae4384834905703ae16e2670d50d19c2096a840cfc11d2a242c839cabb15721f5c55e4e959d2a2aea7e0cabb15721f3c5604fbd9aaa3ad43e8c7d104b53c167bf901d03ea416274acab90faa2afa670cce10d1d2e5e11e82392a192e562f7861693f3056c4fc4b91972e2e443e48b9491bb357c6c182231a2521ae46e8d2101ea0ee44358e948d1f1a3c7824f17a90632ba782d0630d0a4192670c92b292e3382041c5af0732223c041468f8d121a3c8354ebb9d2a1a4c7988f831d4707b48104e95a696407264ecb9f0d2632726accfa12042087478b4b9f973e35fa3e8cd590fa22dca6a0c29920bd348669095af1ee1348669081ef2a6e3c5a690cd3d03da35ba670cc7d0d0a32767988f8303de360a63ecf851e6607bc6c24c299852416c347905898531a4c34a9062925724ac82e868520b524ae346869320d5237646e892b203e07b47974c179e2e07bc7b84b9f9e5a07bc7bf4acb9e6608747db4a69a0c63ecc1118e169253299c82883e71af921ae435905310d624a2533c3dd07be3602532cdc903e2385a47fc8ff20c5297e82c8f2d03fa35fa529cd3d1b0608746af4a51949e3c141408e86949f09fc14b8ea2925724ac46e4a4790b2416a50fca1f1e5e34f40ff8f16943f287c0fc81fb1b01288688d82fb13dd287e80f81fd1add285ea9b8d3c94173eb4794821d209524ae0fa81f11e2d2366435905b11b23862494c4311c3124968298e1304463eba478c4f12ac11bde47886f6920b39bc6d582291c9d24061148e1091ff3cbc10e8fb291e323c40f881f71a7923f6727821d1cb923c67978d8103de3e0243dc4bd10f5238e8288d7d03ee3df246ecf811dc207ec7b848d98862414a44ed05b1e5a08a470a486ba99210cc2178e1290b33ec410e8f2c90a32d643ea8b52907f022c89e4837947e28f4405c7cf14891d166148a42810f005c00780868be317a42f887448fa31f445ba430386064fba404d29d15091f8e2c19586834347bc0d046b588722792335c7e90aea1e643ce94b32461176e27b854f0f71172e1c49484860711540ad830288ab3b046db84391d7510165208a3d0fa6290a1cfca6914ca1f24533432f9d6a3552181cd131b0610e46be42d98bea365c3a284ef0bed096e6ac8b70835713bc39e40f199b2332c2638c16816f1e945be40b38b0a2dc2041c39710a100eead09052806700ec078862b00664b4c2ec8d870cb202cc834808303ee2522041c03b01e200cc2ec862b0cb202cc83492d31b0e020c21594131c3e2e4c014823d1f12015405b845320c20f9c05a924100e902de041842b007603c401992d30bb218ac32c80b320d2504c18140b38bd202da019c03b10d63cdc078803b010610ac0598d8705b23eec0778e1f0066086c492880921ba35040d585bf20ae41a420089d081673cdc0788083085600b40598f89065e418416c8fbb073e387c10d892510121ffc12d9026873f0154016842b08ba415c2e583df271e0e7a197cf3701e2020c215845308ae415c70f85cb05b23eec10d892525ce4e4a16cc237007503c601d80f120d20cbc041803b20de03c483482d91c3e08f47c485e5047a3e241218e73046e3eec312822321a10b6616c832f847a101216cc5b905b23cdc215823d1f121154830832f204d1156215845506af075c82b432f80aa17949d383e711fa23fc48087eb112e20049db92d52b3a0b3482b8ec51ff20abc3f442d9847a3e240f8823d1f12179411b8fbb043a189486882431ce503c601d80830bd202cc7c480f1065e0d5c47790ff05b10d5e197886b00750cbe041803b01663e240788e1f0bd241bc1978f3711de08dc7dd835705b3361c16c840108c90d5e041842b00aa00a41ab88090173023411180b886af0f5c3ff93f0865f020c01d80b31f1203c470f906f085608a49c8883f1016249411b8fba81e341bc9eb886b27ae3cdc11b8fbb043a17a41218e7311e220dca2c81ab1b0e415c20092ca816708f401dc0f120d202cc01d92d3010610aca0990e10607387c82b949f172645b2078c0b300764b4c6c385d920e2020c21593d71c3e07448708b930052012c82b8ec501e23eec31383031f120154197884521fe4efa197c1af0722072c44b87e3041e24ac07d830920e61fcc7fc4303807602cc2ec81d100963b149698d8727ae387c0148b93010610ac11d90f31ce60f5c0299027016a056c9a7880881e300ec05985d903a2003c9eb8e1f21be4b4c6c38083085608d411892b7088a39cc7c48575233e18741eb902703e603c201dc0b320e2020c79b8357065e41a42ed8f890cd639cc11a8fbb0436387c22b845d0076418482b889d0d16))) (q (ReplayFast.packedGroup 6 0x1a2405b41cb841208c411c84ad0bde186429281cb0e2a54240eb87a516fa1a349af80f5065e460c87d8b0705f627ca197cb1d27e60bd4a8e89f28397149496995a903a243848c181ca862308f400a42d99cba086c72740b385b2344a00ac3111d2a00ec1978015282616e200ac32f06223a543e880b3002a00ec315867f0cf621ac12085410aa60eec64e881e865f0c4401d958300290c4601d831128261ef419790730b7303bc37b43118076005405987550f7e1ef419790730b721bdc07a83108f7f18ac99e88508f7b242c05947458e8a28fa378c97b14811a3e4f781a9148117ce4f582f91629176e378888c8b4b3ebc74d84c71f710eee31581b30bb21eca1cfc10504e10e665778a88872f41646bf83e5209d0b666af821b1a7902ce16c8d55002a00eca3c80b31f821bdc07780f50b720c469668585041208dc5b886951f66086c79742d98076005431585cd0bd2274434090c124850a963e489a283574a249dd4087872e0e649da4015802a021c1198666810f51e400a803b046a40ac0438631036e06ac6aa41c18be62dc20d5c4ad05b21cfa043c0150076021c2e68631000a437c95b81d10aea003c222919f1aa9010e20080430c3207049b183ba810f355401d80150b9a0a942f687090c2251e4318865b0aea06ac0db823501ea14240778233010e01fc254839f191a0c4486d92de873f335c6678ff718090c46294807f0bda1c2430885a50aea323496b90db028252c48ab40878076021c222920327750a96a3c8631036e196c2c59373216106ae6908fc0816747349a040158d1e02cc01d85db28f200ec059868f073e1ef42ed858b04124b4c2ec81b303a24d047e080150dbe25d40d582a506211ef68e6930a873f00ec059868f0b164b4c2ec90df03a21b7c02587bc854b08241cf88370f9e0a923ded1a7232e0b849dd80d7049a0e041c383c28bb717642c085db24c2497c2a08557262d1a4e6db8e13098e3872347c68f01da122401d80b30bb206cc6aa823f0f791a3e059803b25a635543e88a7309e2140499e941321c24204255865328fa103c47184b711b22e44782868d14ce10c45c34667aa1a1a4a2f9c6950d1a41920d5c6530caa42c46cb81ab0bed163e00089ff17c9162e36790d2895b1754a8b430d9e5e385c10d8fb283af3ca47d6821b1c2102ce0eb80e501da0824a8480b326bd075e84081d71cb2393c0f68e6283af0c3437b81d701ea4b34059c68d01650c361868c7d1e663edc07789471c350c3601d825d04123fdc4e6830c8957242c75a439f84122d6c058883686232d540588a3e861b2e7c077935e84bb173437394b72809075e7c2906503e23cca01dc03b0462075a12dc2291c3d082e0d180c28077096c12e803b1f7641bc0eb830d0c4a1a0c343906920c217bc11d93d711de39cc70f83d707f6023c11190570416216c169430d847a41c212ec03b03ae08e412d8fbb20de409c12e830d1c3e088c104430da7ae1fd439f425d972a2de4a7094e520ce221c15883111661096e01d8fbb1e6e00ec868906e83970034a314061ab12018201dc1d7046200ea030d0fb277500ee0eb823d00c23ed4835862704b61a3c104803b03ae4f14870892520c63864046823926aa162c488890f1132072c1078309061a17cc3f98ba30f7e1e648368fe904ba0e7a12dc03b278a075c11e825a83c307fc810406183ae08f401d81d7278a096c1048a6903c20184840425b836a17bc11d85d30c2e40ac8dc825b28f1078601d81e1278a0824870889701ea119433341e180764f142e99401112e0822030c1ff00c100ee0f08fb501de03940798d831cde416c2c2858f00a6023c82d906b125611cc0628817118a238425684ab216a0f5c1ef842b0076418a0f0c1d7047a0782349d10b0fa107860f080ef0d1e075c072902b0d2521662c28a5e8d2703cc0728b71036a08e4840858514be39ac82380470326432454541e183c208222c7c23d03ad07869eb81d701e6216411e80ef14a607849eb81d7047623f407988590d262b2c2398abf1de6023c1ae881711c2163c3d2823914152afe9eb81f91ab12a960d489ec94af06940d48a8b2a8a27b2504cfb126b63852030c0611c01225e68982231abd01861118fa080bb017403043d9ab36398a181c5432b8d075e0eb83031c3e28241ec906f154a3cdc55d820904b6191c55f43d994120c0c0eb8e1f1f1241bc6708abb07b2361ca0580f5215a41a21eccabd07b23aec3fe889705a6295a75dc05527e10f661eb94ff07b133861818a0903ae387c8378f37154b08a45524a0986063e2487f8d8719c2502c5044ce1860654fa504ca0920d130a60c28ec497233e1481181f31b0929960f99020873f0e7c0588b9091b3377470081f31a2516e65328ddc860716e4870830288370694545430388360c0c3e8947903ae19ac435c70724be214612087ba8cd71504918441b8606075c335874508362142335c30303ae2d5451f841b8412545420d43038b72075c3cc85dd25c221ac36f86dd0cd61fa40e98041060511560cc93ba8607058c46c8455060628044ea48d9ab9a2792435c7990b72075c6aa8fbd0eaa1e742b9857524a6199c07a92e1140619be0b193ba8ccf30a446c8b548b7316e4a3c8e9503ae4f14119823719c116e60eb93c5036e1e6433785b910d63f043aa92610c6e285455c89731576) (q (ReplayFast.packedGroup 6 0x2d24a71916103950aa6202834113de1ef415442e586822e045228ac113e61bfc17b82e5159745843e540618ae201823a2c40504b2164c3a2875d835228fa3a2c1a9148a290433aca150c022f4a2c9c1a9144d10163a28b75147a15bc1b384050e8a2dcc33a89950eba164c3e18dc28ebb1c1c29487430dc62c1a2c9c74516e22dd42028b730bf208243238707132a0d048b78b070cc219fc3098b5f0b262d123a2c75d27ba19d456583671b2a1d7410485290e8a1aec383916f160e198433f86e30e86184c5a08b91034a28fc5b28a3a97232a2c5b28a868d771aec4b447458e8a1f5420d42b78a164f3a15ac529056a0adc0b14b078e0e50fc369944295d728c40d28a7e95971d7420286f094d306e40db91bd1301229eab788cf0b3e169c30c475dab8a19d2347c525126a098e1c4955d0c264a8c131944a8ceb4eec3ae89eb133226545ba868f0e0e2afc597957504122dc43e18647114e2d1429287071aa61c4433a888d196e510a453cab90a3601bc30188a726ee2d7a3b7c9f10ac227b46c886470c0e1dbc8b38b0713c91d763ae8d9114d21d769dd868f0e0e2b2c55f875d13be27c46a9820913da198457589e916ca2e1e2528b43968627925b2cc5d26d6302a5a1c4a7093e2c1e5a189e295d71c1c575475d8eba158428b8abf0d1e1c1c54b83851aa6082433081a9147e2c1c2c3849f2606036451c4b0791da247c60584a7094a127c51a8b07146d2d862c3849f1687441c4f34b11893e2c1e8838a3895d71b94290874295971a3c38385f9157e2bac4ef89f112ba55d46a98561041227b439a8647284e508c56589e295d71d7455f85f90d1e1c1c2b081a912c628fc51895751aa6082439a8647284e508c51a8acb8c26223a55fc30906cd24960378a348d1f10143478b728b9724942e5813684c71b4c1314a97835228c2534c1a90e89164e24e8592880b1c64202475d8352290a202c209080a2dd41b38a430eba46349ec475da7be1016202875d1481276e25c8567115510164ed8a69080a1d746354a69a31a0d9a3b7c561252e127c9624405880a1d761b389db0eba1dbc8c68a8c8edf4f0c3aec36713b6463453485150fbe1f444ed83670ade0d044ba8383026e2a5c5458969150a191c3ae849f0b0e23a4457883b12761dbc54183af27d12a5e3e8800a94d31f4453343af824e0eba533c00b1511276e4ed8366934315ac4d04a5f81b224dc281819e927702c424c841712750ebe2b883ae94271bfca6a49ff962e2c342ff8b18939b105c4a4498b9182193a2e5c67f0b9522f61ce850d078222f24bac383265925262b680b12676192491649478e9a05d4448492ba1b247fa2dcc7c70b7124a61ce8111295e430c99d492587121d72172c6bd0ace499417293088f8b1f145e0491195d628fa487cb5b23922c3a481c603114d192e323864b152d238e3a88314856f0adca0587428cf71c2c31081470cf523862bd92909197155419f48c5a1ca1192460cc2b214d225e0aa8a9305ea2c62435cabd10b7002c536485993be47244ec48518c06232c7c540618e32409201dc03b00c120de2cc9318902f192454147f393be0dc44ec47bf8e624ef458e4731a7c21cc23dec9e506c6278a3d2c645146d1cc69e38a7c888714d493d94dd08851a2687d8a268cf70aac17345b98c8a240a255c9531076240a21bc38314250cbe54982ac855327cc4f889e90e9647b439882a8862334447bc8d5c8553159ca5e425d9a1a346c10e8d0e841708a470241cb96862d345a48b4b0ace1af428791788383394c6d682291cf100ee01d821d043638f2030cfd51be208a477e403b9eb6088c6ea4033802a361c03082351f7600cc83481cb20e208ec0728f890382387a019c0150076018411a8fbb1b0e00cc11d85cd1f12072c10590708397090c030c0151b0e39cc0309061039641a41f3825d20e211cc345832e84bb005411e82371f123eec0fb83108397005403090611ce6072c83884730076021c6c38053006609745b0898b16be12945a08b4f05523e24118914f04722e5c7dd904d16ca325c0d28371150a1aa458842a9802a2adc87f8d86839700ec2f489d10c56560c55190c109561a02030c0151b0e39cc0e59069055241c40308f8904623eec00a803b006603cc70f81851d8a082410d8f370777176490b42a9802a072c83482a91291072e00a8d871ce60eec838803b0b9a00cc0798e1f041202c412e81cb1f1243cc8a78b97096a2d6c5aa8665169d0eee01d839793a218ac1abc4b500090cbe5a383ff16c10c461f385e500a6005401d8d311182212c70f941310023cdc0168074855300541888e72838307dc00a8033172610dc1548f37016243841ab406183ee015400a93b10382212c830880107ce0182188c0f31c3e2e4c00a8d8703ee015401d88931182212c1eb949f102a114c062846d096d082e0728e1f086e3cdc0e8804b1851072e00a90ff0383005401980f31c3e00a45c98055277e212c4008815041601c2030c01500764fc403a8e1f005a504c79b4015802a08ec03040b792520e5a030c0b701e603bc01d9413002a08f4840806114be21640e04061807602dc00a823d0472199ca3c8d550b1603cc04380ef036a17bc8588061185902de1888015016e08e433340b78622005401d8d5528f23f042568239046208240e5873f0dbe073ca84830d03ae) (ReplayFast.packedGroup 6 0x28ec5228a0f27f228d42ae870302690ade0cd816f2b12289c06b835f1462258c10489b50a2e0adc52087d70dfe0be422d8a3508ea29148ef91db071a020451c819f033a127c2a1955f00a228dc52a86492666105c66d88e90bf222bc21d930088eb1f5c33a89b488b70be437f87d70272145c25d85ff094e24c45e98cdb148a14ac8ed913f14710ade4da85172b12289c51891f5148a283c3e787510e061ea44ac8aab266628dc15b8a3523421d1215bc7510f9e145c2989109147214ac49b83bf11c105be2b381430336445c2b1835f2b8a233c06b930d2b1256fc43382b706da15540bc816f1aaa18243e58ffd08b611d409a8b31161617fc253950f19b511d6ac495c51ffa2df458e85ff094e544c66d41358336445c46782b70ea204d491d84751681116e5a38b4d130e26145938751026a455c2498b412426116c07b460996662de45c08b491632129c968416f8ace56fc2aa816f0a86050cac488cf2b8a066c88b820906be0d04294859310f2493408581230c121bec3ae87c30f9e47344d488a68ebb158c88488e711d2214c2c6933b031a243c05380f524cd1bee4ce899b2add19b62539109247623ac37d84e723ae488a304c987130a55ba2b3c1a90ac6066cac489d90ace27cc8ed91f513ce27bc4f685150fae127c2c388eb11aa513c4e445678352066cac489d906be277c3f987510e06159c4f785150f9a482c4ac8aab13da158c91d82a68acf06a4ac489ed03362764381835f13be1d443f981750ac608241a087cf247621644a989590b1a2aac153850b13d2436c11787bc854f4ccc1534539a2a629ca23ac14310ce267406c819902f2266c8ab918502c613bc085893723e62d5222dd2fd21c905de286813d0e0612e42bd817723d1101622d912e877b14a4926859301d254b2154cdf504523c020e5d1d7127e1cfa0cdc19b16ea10140cd8b7703362dc420294790396066c154836794ce2dca154c19b0412191c0e584050fb651e41548a890fee0ef43a5834106ce29842b387731282214c8a28609145d0ef6a5f83671282214c8a2860916290aa60e593ba82ef04f425c81770a1a0f044508539106611d4a1741cb833628f40cd8b71080a51e455f8b2f02fa08240e592c91629072ea5f894110a61d2c92a912906da53645af419b8396066c9ee41cb880a066c5c1819b16f60aa40e5819b22fe2cd2154c19b27b2066c52141cb8336290c2b193d903962dfc37e8751119e2d2c8dd923a83974f644d189a52add066e15483bd03961f240cd866d16f2002cac48a8a88272ccc0568413164d1bc654190c115090ef60cd83bd055219b6202886905721f6c5e8462194661ce450843bd8336072c1de862122c6051c3e485610cda002c378873927aa45742098a808de302b4209915d164d19b6520897b0e722cca310d3bb0e7253f21dec2a903961f240cd83412b121bc40058a070a2a458c3e485610f9621fc35e87710216104c30086210a4e2ad2154ca1b0335072e2028abf148a0aa4336419b8396066c2029479077a3184202819b039651e43ae874b077a15841a087a7144e082432390cb1282214c4238a068f4f10140cd81cb28f21d741de88810e9615843818209297e25044a588531556069489487a722122a143308a8101b652da3aecc65077b0aa41de899b133a55bc1de8aa5147d0ef63a5856106820ef41048647219625044298a2722521d7451892eb14711d761a085610412191c865894b15562504429874b2252158488489b5146a28e428b9107266628da1dec3bd0eba25f44bf956e8ebb164c10494bf1282214ca5d92548b27260c4c0956e877b0ef40d489d8877b1d2c2b08703041252fc4a0894b10a62aac89487a7221206a44f38661268e278a154c2a90b25072e184819b080a1f6ca3c81cb0f7e31949dd841d077a318220eced314f90ef63a6856106821c0c8e4923b12a620ec1de86b3232e10748ae8a34883b06948ae8a8083971014a3c87db0336072c4cd899d0eba55bc4f641cb8682072c3a683090ac210745078a2724aa1c0c4a98959247620ec5558a3525da28dc1b1874594762c4462e441d883a25f44bf81a92ade276220ec1750e9a15841a0870323920dc40d48b8f12a6256491d914d1556238c20e850b078a1fdc3de441d8ac220ec86586250c1e163491d8577026a127c15387f702860f1443c89db0216024420e818d2382226416942a793ca2d844f141cb934e26a452281a92ade27ca0cdc19b080a09640e586f118c214543a585610682082432390cb1282252c005885315564e2c91593330cc20a9c54241cb9702002c548419b8396101412c8561033627fc2c987450e962c2c4ec8b190dfa145446449ff8ac22de45be89ed16621bf428a874b1193462c97588cf06da2d0409a47458336072c20282590ac20d042c9874b06ce082432390cb1282252c4298aab225249541b687450a2a161c999918b16851d164f792eb16c5164e4f982e5a2fe2cda0cdc5930396101412c875d0a2e15841a082a90e962a5c1048647219625044a58853155644a40d48587266628e451b849303350aa60d48a4483971d142028259039615841a08a2713b22c7458c8515119e45844ff87710f95072e3a2840503962de45be89ed147e53844648aca83971d143a6840504b215841a082e506e21c0c8e4923b12a620ec97682a9119e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc4ea89f30b9656244ec92f915ba277a344d2a1264919ee25385ff19b519d6599834d16fd19b65ac834d16510a9615289a68c531f3c5ad4609a3ea27c2153d109054d17f62a190a28b9727b42e4c7cf13e516be3e78b368b1b0d542e5422f95ba16bc1049589035201442b189ed139227644ef8349002a08bc4f78a930c021bfc5c38cda845f01444ef8349002a05d44ec856323ea1b7c4f987f30ea22164381895312b248ec2c68aab054e142c4f490db045e4de22d7d3d90b5e0e345d383810b9208222e5c349166916be9ec820900a216bc1aa85cb0b9306a42e445cba2fa480c28280330fb645bc11b955a8b930d542b1857713da27244ef8647083205d43a6876f22ce252c270850b0a2a278c45a88d713d227bc20a86e524124de449d89e68b5f00542bcc3550411159e2b789468a731264a954495892a22f20e4c051039114ae028935c8a370144351451180a250da043c0872641143e02891a689d3014451644878522293a129c05104a511e6292918082530e2c0944475a22e320215ec051057911be028888688b70144a97443f80a244c208dc05102350b1602882c48583014416042c780a20b1a15fc051057d0dae028836a86c301441b0436580a20d9221dc45d1d7d0f563ab89ce80130144004403780a200da1d9c051247d0e4e02881cc86e701445dd413f8af204fa1b1d2f102550d7e2cb83b284d709ac90e401d803a316a18ac05112410ae60a393f684934a9c12442b589860f52155c3870d5109b601f8c8c84ab1d94add421580a21722102c7092365072e2c18486833716bc13640e18faa2b1a065c0e1026e032a0bbc765255d04d63ea8b6e802b1f0c00a4129829e32fa028c051026a28f2048c41f09624bf41f7817b02f22cfc01240518252066c09a8051012232c45b987552b8a4574544850500161f0c09cd5950f7504a60cd813516e202440288cb116e62d142ff911716ce143c2b484b904125714544800b0f8604a45a98b8b016219242518c7f253e22c438d91d70e8e11e456891c116be01b4085867f0a7104a609a819b2b8a2a246588b730bfe445c5b3850f09721d544ca9033246a2d7c2e5849d162a1bfc09e84e900da066c09a899502c642fc15c82ab282e29ca028c135033627ac9dd80910eaa0d7c5978175041226544cc834116e247d41c680d7262a476cac48b73033e06745af8b150a0a150ca1987c10f86198428e8b4500a2557c5b38b53022212644e64091833604d45bb8373162a0d7c5978b710122445c5b3812916e6355428791c912aa2354a384129833604d4048911716ce15a45bb8373162a0d7c597820916e20dc43a8899513321b7c294954d02522a241c7821525f62d140bb8b5f01b604e45a98b8b2662192425190790f16209209cc57521ca107c25882b4825304d44ca89992add02460cd813516e22ddc1b98b150e060d7c59783710ea205d41048993132e1d9c1a0827b277627ac09c812916e635542f992c323922f4c048915112a617ec2fe8255229a1b2c1028314825304d40cd835f165e08244f5870306e21d440ba899513320d041c98b6721b64e0c085812907364c540e58b530162192499d88231052214c45991c90f5e1a3421f41cb83364e0c1cd835f0dbe04d44f58703165e0dc43a88363168a146c21d8b5f0cca14c424e83c10f5e1f0c0e58954887709043734393826a066c1af8b2f0412035c3a8857b02ea0d0425c856902220e4c5a9892926762d14411841d912249dc20a946e87270d040cd820906be04d459783710e0615a404887c30a2212e436f81390ea215ec0ba8995133215d41c98b450a4a441c5af86650f5e254c4aa895711561d3c450891f08de1e0432a86531b2e47821c9c341033604d4104835f165e02443e18511097204e406b8703033615d436f8135132a26648cb873f033217e42ab92350f2e18fc3298d970e8213bc49b8b5f0cca127489f89190d31024608885110ad212e41b887510af605d44c991c911c2254c2c6914d0c1e22ac99d818d062a0c4c94c94af082a18a40488b53014e09541cd85c70aea118c1c9915e86e704d41b98b731aaa002cac48a8886e71c2c50d8529028e21e433d82ab27710be63e78a90856f124c5a080d9083e0ad607b807f24cd04d615a8a3f056a066c09a93bb056e1f3c3eb8a451962290215bc19b026a4eec88b82b5147615742858a0706be2bac35d93fd0016290429486df196229141b98751042a28d4336923b00da1c0c34442b5826a0694545819b026a4eec88b81a5150e12e41af8aeb02ea158c15a8a8d0fae0adc54084a7221223ac47688d5123e0be43aa841d14fa2cf4536441da98a19844798a6c85f31f5c88488e710a623ac25385ff0aee2a443a886fd2416338c9c588911012198420a80db0922464c2779246856f04d40d2819b056a2a343eb93bb222e2a1c285915d028e29f415b8c5d11d62354a278a6c856f127c25286f0856b066c09a93bb222e0694543850b0ac60d7c57586bb27fa14a436f8cb115221f3c3a882151502442447388532392107487d867b00da0db433642158a524bec0cd8cb12a9a1b7c104835f22ba02142828147232e058c15a8743071e1cc43bd878d0f16048c15586130c22273c5f480250b6a085437c416f8ea219b209ac19b02de5624513835f1462258c4b28a3f056e445cae288cf2ade) (ReplayFast.packedGroup 6 0x20969e18a40901302ec21189c08e5f51ac39791211a851fce0fb8dc08f9b024405447cb9a3a37640fe8e3a8f7b2f7ca0647a997f631623d3c6dd17a11dce1108e488ee31dc46d2822b1ca91dc611382251b5d1dbe63c8d2f044257323b2c7e918d11d761128e3a8ea7191c8b3474f922e4cba3a2c5712b311cc628b937a8e53036c987470f82e253d2244c73b2acd04dea2881370966122237dd43521de09ca243cea1090e0a4c13e8e828db3153c2a492d723b91b0e2dc91eb0c0d1ade7bd8d5b03f23bb234bcd7720751a263228a9b266519ee14486ad06f119d62b781170d8656c2334c2c702060afa304c6090a060f4447a4609917e12442aa81a08bfb305c6b745fb8e1214948ac45cb83da35322ddcf59207a07e46cf42538682094a2d8c01520d1167600a8ff90d5a3b122c9d387246d161e89a9226895f166c13a4413802a02a21fac3530d2d0b962b5876c84cb0b1c17282c08107014426487610106099490c43bd8db2509a041c13701b6020a172c2af2b1d0ade0b78014821b4d4439f92bb1b2d03f608680fc8107167404142a582460a940b1426580a20992152c041007e0b1a0bcc66525b505be1a7820882cf12d430e413f81de058a055c3c915ca4cda048c5bb0047008c0b783bd166d008e09f80ab02de1e8c048917f1302008a09fc0910f460a9409f4091877a05bc4c087a3015602440a188671302260c47c402399fe164c0114091856e02441de816f16662cb457a86fd294e0bf45594091877a02ac29482b702de050c2b18983165a2bd412481172b7e2c2c2a185510aae05e44fe813305ca059c0488b2723e62ca2172c7030a162cac1728b272abe2ca4a3d88e7261a214c1b6929b0f590b969bf88e7116e214c8628b30856f0ef415b8051027e05bc05581430ac6260c59688cf164e0b9406c81990a8615442ab8091165221bc35987dd0bf90b965958b33164e4dfcac488eb1616532c559413f815604fc8bf816f0156260c866413f827e05bc05582e502de02ac1fa917f166a2ccc596930d15420db4085886487eb02ac8bf816f0ac6104c59843bda2fe02aa1cac4a126f904fe15b87db174e1c640b780ab22fe0d9459a8af506a604fa15bc0ab077a05be0b782a786120d84a29801482df02ac46783950156050c43383f516020d144ce899b02de05d415388f9168e1c6405587cb28e6322408b8b55014e471c2ba82b6872b0e5446780aa885b0d943ef8032872b0fd40b783092b1202ac0a188670a2a1c642c185630c3a0e5421687cb097a148c33492fb0d5a52b4257858711d623542d888f912fa25c459e8984895f12bc2538f95161910b61ca87190c3a158c2168c5d221212bca71903c885b23a4475860f11aa466c57b42a78e320c241b282a70fbe18741ca906887eb02ac46780ab0ac605bc02883f502161c6409387cb072a18742e595892b8a1c643ee95bf1ffa17f4359842c8b971f7ca29906887eb0fd42ddd5c5015516c64bf91d112e512be2498b412426036420f848d087b440c52f43f582de1c643ee80510e3218749778395a9be53fc5a342b9897a1b749c183f50e850a9e18483451fd505be05595c502dd092e012911101a108be88484a70c06250a0b7c22f061202ac0b781b30b62269c4cf92a725624be44bc86df0a5505be055856302de2de45c087512b122c6438183712476233c5a4416f845e02ac2b1816f0045059e06c957e804714a40a1924d02ce01fcab48023072a4e0c09942498286219c2c182b919d209220b7c5291b2a1d4c36f86fb2ade2644467924d12fe26a44c3850b00da0dc40b7422f81560c241b2822f027e02acae287da845f0c2433a8bb5069a0d142948b05134a461209fc033010a092c09f859f0b4e266c4c289710c3208ba125cb7916922af430e822f8c0641a209fc529010a01e466f81430b06059c8138205220256140f587051f124d247fc82cd12fe47c207cc61d0a4e2f6200cc00d00320d8a057c187031236fa055c5cb01561f0c91087450de202ae0d4822f0496182446087450b9627bc4ec8a130dfe27a40558385015e036490891d515ce13cc281893713da1f7c4f285730d1102be4f689e7015605f43a2824b13b218244f78a1313d21bfc11788c10b9607142c185630cf6127c4f1945f0e52147c4f886b30ae61c3c9938bc7299a46f2055c7450496276430489ef142627a437f851512c2257411788c10b96158c4ef92c113e215cc05580d913da0a9c33d88eb13c6235428f8a75296e12bc95486b324f902ae4ef89e713da1d1412589d90c1227bc50989e9258227c42b9825102ea1bfc28a895f12b608bc4608563054e19ec24f88e711d2278c66d8729115e147c2dd85fb0d661adcaea9327264a4de41cd8c9101f2105ca88843d015602bc09f46098352172c383937713da2b74117824b0b9618249a289f113be1d144ec817506ca0d4c29089e70e0e158c39889e50ae21d3c3ae825106da1ed444195911ff11d76290896112ba4aacab293248e9f07141c687c08c131d142e58563140227a428586092aaa27c44f686c3238a0a9a304c9e913be21dc304424b8b9608bc0e2922f0716053c389819f029e092a3a3c64516091d16117871a8e632684270c4e10c0d1c6e0d489d48de308241b086cb869e0052354c3451669172e0d485ca87df15d449b84f507dd1a8e25994248b97)) (q (ReplayFast.packedGroup 6 0x49124e6c8bf255123e645f88f8939322fc8ee488d917e22324e2c8bf22ad17d645f85f4936f22fc89a49a9917e363a4c6c8bf230923d645f88f4903322fc85845b5917e16d2012c8bf00490aa64c68819043a0aa24a6c94d1f7637d41128f00930727dc4db8091034a27122cfc59f29e525ce1158f211dd207cc6a341ed844e25cc6ba81ed1aad25ce0fc81ef1eed250e8999216918b23141138d1b03f23822462cd0d1b8207cc6e3489d913a3d4c10c8fcc913b089c1108ef88f031e0444e4817a1223e340fa90348f4b41641158e2c8f03250c113822b1b9d16ee2dd878103f607f46bc4781a3523c9a0b5c8bf01de02f40b5476381de44521cfc66b288d09c645f88c484b304ac097804d2ba904e609c836104b104e612c839f0f161414279874102721e9412c878b0f0213fc27c827b13962fd4793810304e20c8418f90a11f5641f4104912512e50e7e1b58258827309641b582590a0a13cc13d87810f161d043b1839f139604e46aa47638a0a13cc12c878b0e821d8c5fa8e91244e35523b1c2590a0a13cc3c587410f2a1d8c4e587a58eea35523b1c27b1182050c9cb850509fe4284a0e83212a9e41f4913844d0892107c1948d55134e260a14fc78b0fb5096613d828906f24284031804d04b20a7c0a1812f09e65754556857128fd1a5e0d288c88653140c2798ad4853f09641bc827b051242842d4859b0cb6082403183290f86013401f85a30a0a13fc27c84f300ce1a5c0df829f069e21ac0de8a172a691a5e282850309e61d0c30c84b510790a7e4cc829f14290ca612c837904f60a2419490a08bfb0bbc17e8b188653434c42f425984f619ec144837900c601149e283310652003412c92e326724f1212cc69706f2018c022850504b21e943ed825b041109661bc814300c609ec33d8289008a4f1419884ff04b2553c4d493e5009a00fc2ba8209110608d42fe899914ae069440b45fd8daa17f49f793c914311a5e13d867b06f2018c02293c5051242843b1850506521a5c3e04259841209ec33d853f21720de40318289008a4f1419485050d2e4a343ed8258919309ec46449b186a2290a12cc50509e61d0412c49a984624f12031c27b06f20a24081806302551b56113822b1b8d1a5e11b93c4853f0a7c9d7464b8c963504796464b85220a547a742ff9db20bbc17d89d880c70de413d82892142040c03182ff09e604ccaea874528fd0cae5d08a8e85ff22fc031869704f61aec33d8379051242843b182ff02060514012832b0ae213ccaea93e50286139436a864a8f4b1f0c9a887d08c97192c10446d5834a290c3d28a3e8d2f22fc13d86bb06f20a240818145183e0092269c3d70c31096612c825a80c722fc13d86bb06f20a240818145004a19ec850876305fe018c886832b917e13fc27c855917d2028c9e24063917e0de413d86bb0512040c0a280250cf642843b182ff09fe13e443192dd09a61564051833b28fe050c13d867b0706018a14fc5fd0d2e0a7c76f81f71a750bfe45f86bb065643540a282fe80c709ec35d867b06f20a2408190a10ec615cc27995d5009a018c4d487dd0da9018e45f84ff09f2018c86a8a6f004926a645f837904f60a2485084f30a0a1d0c9cb95d5009a19ec2b990b90ec613fc27c86bb264e2fa40a290d510c6464407b49a796822d145af849d16e1269657390d92711268e9d28a14933b446c55e4985930a331a4ccca1505de289a4cbd0bb0e0e1f7a4c9c991186233041468c92932326446088c52932309fc14c8ca6930f331c62c827f1959261662c82991a15260e7a8829921352606294874292ff25fc706828d1bed25fe13f82991bf925f67ee8e9f098e3f124bccf65043639124b9c21b1c1d25c671d8f5904363f4a26fc5711d0a4ca426f437786ee4d4409744fd89da13f43a046b78d6e3ea413f8f9c8d6f0a641468f988b971adc4b881f30b9525c66bc81ef1e4d259677e82251be125364b282191299259679b821f1bb1096e12d8f371bb208ac7af425b92ca096c8374965844e089472049439e960894717464b8c96250a4b0c3e51355229e45389611fce0a3c8204961914e0a6c1409010914f3b5475382831d6517962f288a68e37275c38d89b092bf2c5c32486471645257614c82a31d65255e4ab8e8092b7252c77f49579d1e088c6d8494b9eba088c6eb4947988631142ac4943953e192454c493f9e163d3c1418f1c83ab01440ea956b259d24ee7d590430446383a43ac03f10e924c610d8f268d77265435d809112c51aee35d899485db07dc69b41b58e2606d40dc838b029e0bb2494c17d15d91b26364902d1d25121e2438a5092432c24512809114f6069451245418a824c12487c90f15fd03561e880d52891243e04892fe8037006c03c801902c523ce9ab906891c7005482648e1844a3be200cc8bf002e006246bc52b0a1e54e40e848c9869e02a209ad239026922fe4cc896501224ff206fc51301bd22f61ee8d8c91632cb4593839d1651229e0c994868dc71b8c89982c683cb097c15f837b03ca5234899484386f6065442146898a161574344424588de097c12282e291231acc3b591e2910f1584a34488396e219245a94881aa3622047af82211e01220610c82271fb121fe57f82fd157121de54581a516e1219634586871ea621667c781ef1b3520ce57f8345165d0d0e1a783431461) (q (ReplayFast.packedGroup 6 0x2439e4a13960227b24eac4a31689273e02883410f9a4e924d2c9a51d163d3c14d8f1c934b269476582991d61269614b82a3206d1b263648f15134a405a4ddcf5121360a8c76649a585463aaa4cbc54f21560cfa4acc9b722dd24e604881a5150524a6471892591ea31dc5a948f5a2e2127c5a748e396e245c45aa48ab95122a1424f8a8a90af29f45038a1315192096005882490a33bac73f828f1db91eae6928d388eb32dc40d389ec8e932a0c3248a8a8ca3194477c82291bd9194610e82231ba116ae7d290390446381a2c6c7c30fa21d54565457ba1e20ba2298c71329b6286c8a144ab82420092055c0850a5212cc0554471939e46c21a5c9972519094e301869e834301440d08afe849f1f3c24f847b239506860d0818f049d092602895b921be1cfa0d0c1a101220922127c05125fd09260288a228343014453b41778f9212ac8e440d1942e0344012414d936a288c1788a2681cf290c3ea8a3e81c739f451e4023804628f2043c58d0695008e597834d16e9005e07380e328f21944124802304a61d2400b84b101b2107c0d99045165e0d3401980410482021a00bc7490492039c0118b7701c651e4129865110ee06cc5af80d702ee2cbc1a680330082053400b89d5034227ac94489c48343035c1a68e7319ba05d434e874b0af615bc1b68387048e1eac58a89530a6216ac4558b45049e11c425a9008802f035c00b80bb02f624e412388f4829b035c0a68149029e285c5288b1502f624e41b8824711c505de3a480d70492008c5af865116ee1d2c071947904a621dc0d9817d070239948bf8739242205dc0d089eb162a13cc340804f008214c42f4949316891d2607388770492008c5bb869d01c651e412986510af241c234ec6610cca18145af4249849219843028910849321dc51e8249094e127c51a90c1147109263288a3d0ac2291443b80e328f206cc1248a270e0648944ac8aab22121cc462e8a35136a2b0c51d424981ce038ca3c8877147a2914328856110ae2904124909903660aac51a8a1523ca180c84a4249896212d451c8a352212239c47588b710a6475c8628a27049226d47c58a148ca3038c296cb1b14850ce62e1865081c71a740718a3d06722bfc46482088673038c34e8a3d04a60ce42ba80e70a5a2cbc3ac87990bb21d24104475981c6039c2ba83390d3a28f4129852d165e17741048a3d0e930d24a0080328a5b1d6c0be8aed05621e6a071c69d0a5a024452283390aea039c3a480e304111d2602887490ea21e6c51882b11251038e0488759148215d48708a1501c6202e5e1941315bd038e5228877122228e49c5849f01c51d66028833901ce06cc36f89ff0b161e644da88190bb2438450a9413280211e44928aa48d3b21dc34e809110151a766aa857501ce28f434e8759233e0a9c5974759856e2bfa34ec0510a5b15d4073839e86730ce456e8360867314b4073857501ae0ce43ac875b19061a743cc89bb001e4d4a34ec5530aea1df437584692b5a1b1a296c0e70aea035c19c879d26ca1e6c158852d088b111400781d08a5b05f41c092f28673335400789bb0eb605f41c0879b134a0ce2073c1b301ce004402587dd0d3a2cb43ed804f008e2f0c3e188770a5a008c4d389eb16ee2d145af866510a22ae2296c877165a14b451a860314291a7629489fc8a5b1f0c3ed80e7009e011c5e18b27165a21dc2968a4d0fb621dc5e187c312221a72296ca4d147a248c5558919116e31745318a5b14961994884852d283d29365248a5d093a2932524c4a7093e2922596c0e7009e0104aaf83292b79039e3ed90e10fba06cc9a9846b0aea014436f879f23b2150433580e701762ca650b8198964f4e0c3ee4833804620cc209487b949e21ea58ec57521c207441c9854128c92c6e0488b74869728c41a58a4288c706cc0128a51009e118a588c01519bd2c366ff8dbf051e3912585ca83213a2d4a584cb7501222c6a580c2fb15752bde2948981126a4922132c5210dca0992575c307049921de51f8877147e008c5b841e783ce223256ac015204d2b46072930295970e248db4ac786f627cc1bd948895832dc451f8abf834a2aca55ad38904ea166c2d187050c322602559ca3f151602445b84a618a5229823b2d53b0049136626c8764955b097c15f4aa59b0e35a410f8d1c937711144dd4a9fa0421c848314a9ba5c21774a008162873f43849a081cd073d2a6605e89d68d6f1adc7778eff05063bc254bc21b12fd2a4e0f993be921b005483741c7a80e071a31bc6370b6922fe385890d05d5079645f81e4908722fc42146d9917e1b62304c8bf0c11037645f80dc8b0f22fc2c3424b917e092a086c8bf0219098e45f82628d1f22fc34745db917e176a0bfc8bf02fd1f8e45f87e2834322fc0d04467917e119a299c8bf0a6529ee45f91fc94df22fc8b24a67917e3f824fec8bf13f90d7e45f835e86d322fc1b44a61917e55a252bc8bf24510aae45f82aa94a322fc8724a4f917e365a519c8bf173528be45f911286c722fc1b14a2d917e49fa512c8bf24d1286e45f9564943322fca694a17917e47ba4ffc8bf2add27de45f8be8819f22fc06749f3917e48624f8c8bf23e1278e45f953093bf22fca7849db917e53b218ac8bf0629016645f805883d322fc0f4490d917e24324ecc8bf21a9275e45f931493ab22fc86449cf917e) (ReplayFast.packedGroup 6 0x50025dac30f14612db65b68bab89ea13ac9eb80ef081d2db604e92d316d92ea65f88cd3031630725d3ccf10ed6332a5d1cbe50ed62fda5b6cb9b00a22e5c150c20905422db40788591174608ac5fb4b6d897a28ea150c54f0a7a1e7c25e82a117462db45a84ba381e216441158bd5098e2faa5b6c4bd01622db41aa8be4854330845fb818b19b10a5614a8c210526330214ac295054230525d0cbd517ee0a3c5f04b9b897a130c8738b9b01392e7e61385ef0499027629e85510a9e153427c944d2776027411f8198973713d4275945b01ea10225cbc4b509ea13ac205940b08112e4e2a284f509ee13e4275803108a92cfe963836092e725cc10f8b3e971f08645eb497f971e3bd4112897e9723179c2e04b8f83ae087c4bf4b87970e086c10f8e86970f3a6c1128e8092ff075c6f482191b9513f627e897f1b8d1c8e62b8c590ab11c7638e871f1eca1c8c7ab471f8e421c7c7ac4b839e0630bc00c496592ca5422083c10702020b024b2c965043e08646ea4b819d0e055c69e4b7f88be0c1498b865b0ef2449222fc78908be19725bec27b0512447c1bc4b75861a287c5ba81fb04322cfa5bacb75043e25cc0ff8d0c96eb2cfc0ff8d3692e725cc7004b6f9e7a388c112904a96cb1a443458ae096c70f9c1ef8e2896c340841118e0096b7366c6c082211ac92d3e261810110c510a606c85a908512d36969840c803f08d4981801e80ef32bc03b8cd8969732ec0fa8c66966f40840fa8f829417085c2cc85a911ad23f627c84f509862cda035c4ef09e601aa462c8c514151dce72f88fd044e1dca523ca47168f2d1c11082271ded2d1e7e482191e952d0e69b82211a8d1dce3b98e5e9683418c0f08d8294ef38bc10f8fc885b30b6453b48ff8ef24c5a470c8e11bda08ac7e648e18442087c71a46d59f4a407c10f82191c0e504c78f46b98daa1ae2186c30d11c2087c47f4b3f9de237941128fa095c338f483582251eb529de6d38da5043236aa47fc2191ba1227644e88fe8b4b1a4c11185a48dab1b5470482251e41295e1108e0892e7379410c8dc683db07b469048e191c237b2482c771120912be23581cf002212ba462c8c50442086479e48c59dea089c7df41ed918a07b44b949ef81222bfa4d8c90f1445125e24b8ae0917f29dc58187d70015225e94991f918fd17062e081e2910f557445f41e58e160792344c7d50d1104d63ea81348f931f2444347a184f61e8233dc27b0cf5020e1c180828ccf1f0c333463b836e18ea31bc085257d09161a789b082e70dec12240fd82e603f21afc59b06bd14be0db863681ab01e406a44438a5e110a1b1c6bb06c50076261801c8bb701442ed435f80260d7a197c05114ad0ab619782ad112e27ba582c355069e2c121fac27b07e92cde0358024966b1fa40e6934108c926766ac899d1de2089c7d3499d84320884790446f86f611ba25fc54f0a9a267425f8cd086ff281c5468a8706fe29da57ac4331a4d2b0e0488a149577189c047820e952f328c1408c1c94b729044bdcb73080a25ea510cba9175615624ceccfd19f6156231dc63b15d226dc3ba499182fa0d8231bc5e90c6d057e3ad815e92eb0d0c57a8349144524a638589808e4b0bcc1bb45858e4a17121bbcb150122289a16bc2d706c20b5c1a085b304f60dac09793bb0e7223040a6934514b64a5200cc5b300320824225827b01d216141bb892925123002494c44b041200642c293bb06ef03a42d986bb02c227c41bb93071e0e29b442dc2ef14f90dde077837729691616225801901ea24fc78985b30d7610cc0b089f110b60bf45b98a8d0b0a209242dcabd0e3e216a219c27b14422672202cb730122290200cc2d7003208241b0836b0eb6112c4ba893f0b6626441bb8f0f080a1e342e28a971bc5101616b836106d61d6c2d9827b139624a42c284fd08662d4a00cc44b12ea24fc69c82090b66264416b827b0d760dac1b0875b152e0ddc7878de3080a321400c89d8880b18fc6f180e5080a392c784815d2a852a5e2258975127e34e411b8377152e2aec78886871e1d2a5e0f982311db925d610480f301da112c69c897508960b5c1b0831926063c1c1188edd03e629b24bac3771bc5010e2e88042889708240b4c29904fe0b5c2d9816901ca39844c8827b06d60d843ad8377239e08744948f9d0f1a0c946758237225e03bc2ac844b202a40146b69029200d24a63cb91950e4b15cc67c416984fe0a6416b84fd152e08a47ce9011166a08cc3c58fff139608dc118910b202a0b8c7b782cf02d116f62de829904fe32a22decc55050630ba27ec97f15850dde2d9828913262cd43c589cb125217343ca820904f61aec1b089751aaa21dc27e837707aa465ca5284f10bd6293c5168631060a13a435b8101152e09642de868d0e4a24fa4bac5cd05121e2c067c6bb019d24a61448b350f16272c49493430e461c7c13f8f5692530a2459a878b13961cfc2d9810b0d7635543c5820906820d845208b79019e25d45b980910caa2d8c546892916ae105c0b88948966b0dac1444b2d99860a3461942b3a7120accab14b1b9b8651e2580c707143645ba49ec5232b3224f45e44ac39b8a0a0c6eb45bd9e220a0c7b0433787ba00d42de8431066d298e4e581a094bb16cc0d04a5b8f861f32364c1a10f221e2c3644a4d9e023a7c1518fdc94970714103400989d6)))) (q (q (ReplayFast.packedGroup 6 0x56411182d304563d9c44f8fa11006068495e8e990476396c029883f021e01ca0accddb1bca08847008051034256e495e81cf08d638346da859b00220a3c1d0823b1bee225411e8da904ee43f470583091575044e05c93a101e3193c078822304563e8c5648fa081e3193c7018de5159208845b040b98c9e3e9c704821f20420ecc18880b92b72410205cc21f20422b2481781a100a21acc95e81cf08d63acc453859b00220e8413b84af112a0c2416487eb21fa565c7bb823b047a399c55d903e815b2ccc546836f1631029675e8f7f1cd6417c796828720b9027604b80be8127121c7504077868e0d4c518405b80b603bc098805b0aa213e4049405b8aa213e427584f509ee151404e84bd0d8e01dc02d854d0a7a11a45a880a50062066407a8131277502961ad8beb17e210bc5f6407780ee0eec60a92d31772055c969944d00b612f44f44077a5a60eeca26805b097a01dc5d6815913d101de1dd92d3289a016c25e815d13d1016e03b855100b64b4ca268b9280ef016c02592d3097a130c098812c80b712f4261805b00ee016c25e809d0d8e153429e80ad01720ac415080ad097a0274363805b01720ac407880a50412088400080970462011c0d9823501de23f205cc0ad00b6153c26084c309ee13e437782750172011c56340b98986130402d82750dde02b405284bd013a1b1c0d9855109f202e42ee8842817314f42a684690a9e1e7c078829512421d1c57c40ad814a016c25e809d0d8e1304261805104120e4c22d800104462fac5ea934d098e2fda052c05b097a02743638cbb014a164415894b32b72307466982931752288a052c4bd098601de02582af0265016e02d8cbb194601dc0d08a9705064b84681407780b6328c65d84bd013a1b1c677854d0a7a01dc23484f709f2334c052800104620ba463382cd015a2ea45158a28815b08c46338cbb04124b844af82cd046e08d46808c070bce015c0f18845154e2b3c119830b19c902966698ca3097a02743638cef0a9a14f423485510a9e080c187833d1161016e2a6853d097a0274363807708d206cc2a8854f0a8a130c27a84f709f213ac02d8231000202b419e8b2502264b843cf82f1011a083405c8e89006202944e2420d8c4a332c64f8cb3174e0c3c13e90e9041902e6970854f0aa208c419e8001006a10e405c8bbd16b2336404e86bd067217bc477433989ee13ac3a18cd107ca2e22178c4bd013a1b1c19c411384620004056854f0aa20cf42a6853d097a0274363846905e2044c4268bea85e302741fe4113897a0274363944d02260bc46658f17125d0bc615d8bb5193d0aee21c8a36822712f404e86c70226062c60c82f11825044ea268ccb1e2e1ad2056c1a104124af4adc82231741016e25e84c309f213ac089804b057602b4028805a815b02b4104433997d62f945f08ba3061e2ce2056c2bb022613dc27c82e90a9a14f425e809d0d8e01dc23485510a9e02b44f08b6d25c20b343cf83390456332c66c8bbd08720a0c58f8b2315e60f9455884be867312f404e86c717d62e8c591839d16410aee08984f709f20ba42a6853d097a0274363807708d2153c27583b325c21e7c104940b16da250c15d895f04561dac2c440b9811a19b405c8805101a43f43f78de706720c3c3b58ca6822701dc08983b317762d2a426c4bd17ca2f84178c30f1161044e03b854d0a7a12f404e86c708d20824a2684f709f20ba425e809d0d8e26cc02881a121be0bc46598be31772305465c843907ca044c4fa42f1909a0bc451089dd17c1288614082cd181d277625e809d0d8e327c5db8ca108720f944fa484d897a027436389dd1442044c140884d193d288625e809d0d8e306460d8bad08720f9458f49dd897a02743638beb17aa044c42649b3a89a13dc27c82e90aa2153c2a6853d015a27845b682cd13663c5c1158bd502b628824d9c4bd013a1b1c4d989dd109a02c45f54b6d97c608ac65749e1993208ac5f040ad98be08ac5ed4077836615442a7804700ee02b45d58393067a08c404b80e511f902b601b8b6c80ef08245cd800113c200dc97080ad044200dc65793d719a22e5c27b84eb25c21d0c03b4b9783fe03bc5de40ad89ee13ac9eb87430a9e14f43cf8b9b000212f46518cd31a060c3c05649e1973600049eb8047097a02743638bab289a2f046778cbb183a328c2c88cfb179a564c1f2815b172e0c3c4f04bc184120e4c1108b9697571fd4160923e9737011c0d98231012e320c11a8599280223f25cbc4bd013a1b1c3fa80f096db15442a78bca969714f425e809d0d8e1534150c46905410276870809c964b2db4669822317c92b2602887e892bf2fdc1158d028b132fdc5f08bef0b122f6a04ec09d04111626166872116490aee27b84eb0e86332c66c8caf19a22f9462f84390e4207d4564409d9736027415782bb09ea13ac558840f25a613ac5cd809d05760abc55884f70e8601445cb895f0b1208ac1118ccb19b232bc668800108721c841188ac903ea317a2c4cb9b013a0aec1578ab117560144669858916da08c40004ab18ba6143a2c4cb9b013a32ec1578ca318ce0b3427b84f905d20aec27587430b1233ec5a58ab092bf2e6c04e82bb0a9e14f4028879f17560abc5cb84f709f22f945f08be317e22db4000823105d22f6c166895e96db088410f8bf0813b02745b68bbb8bba) (ReplayFast.packedGroup 6 0x4ba4aea428d86c2014418f892b01ca193a143d3e915062a04543886f151102a630f80a900162de2054c61f00162d24301886a801300240544245960a0914511428185320a0c5c1427d84fa37f41408e0c84fb0a6c1478df68373156439182a3184505e6143827c81e31edc0bc822901e106366f9821d1c7d05e66e78e2f043a37aa0b8c3e5212905963eb841a827b29b434b8a14804300843e78009148904de0d088c90d2e0f142b18a7d150a22ac2858a910e0605e208cc84b102a4f0202cc75b0342014465e8cbb1e421e1c3c6904112ba0a347f3831f02060c84327912f0b0a4cfc3a2911c804328f4004c137027a2a2410494791aaa002436f8aff0d9626443788381033a04f409b80d715110026104813d054e2cbca3c8137151200846aa87c30f32002439f817d2576196c1c09398804304f43e19479026e2a246aa82a7165e135c5b38009004202c432481710682068408b805910c205947e04059816215b441588b50a6e4cea004c171026e04f45448583132a2ddca3c8d550f8615d41618051034200245a2852504121bc44c8875b0f2e19543298a4f0e7a184451680591f820e7c2608449083e06f45af90cf0cca3d32004c2090586068409e87c328f204dc54486f10aea1d6c3cb863f132205c45bb869d07de2d7c1e08009082a11dc45b89191f82180c34c4009826e04f4544801716ee1a746aa94790ca6265432a8a4f03421bc43e1941b0012046462781bd1f8105c609e8137151251e46aa8171058606840c689a7083e24dc27a941b0de106364ca87c3037105c62498137027a2a24a3c8d550f8600842518499168a2d7c696853f0aa610943cb89130cb504f609b809105f104de0d2813d02e251e46aa87c316ee26545b385210dba15cc86d810b026e2d7c33293f52ada1e9c57f8b150ce22cbc3ad8a950f2e082420e80210ca616ba09bc137034627aa09bc57f1aaa51e409e8b672706436c02689950242063453a83c915ca04dc01281450cee21ea0c6c7c328f204f45b38d550ae655b457f938321b6013425e8995031a1bc43ad817e831b15cc9c186dd2b8224f209ec17128f235540d1818d004206944f5813d0d661b7c57f811708862d7c25c8b452526234441688db041112e62bf8aff022e0f2425c81470e1621a44bb826d026112e62b484c515de2c5425c88310c1e0214267839b0d45110e0d294791aaa04f436f8aff022e063401081710412107624c8417069e252209ec1a3034a27ac09e850d168a06340108d55098a15a45bb84e3041202c4324844316be036c20e44b98e1e030420e4443882e199424c89071439107604284b322ea1a8c02480f6827b06945bb87c3034627ac6aa8bd1162a1c0c09e8aef0a5206340108569097205c42be84cd118e233441788d311661c3c1df80c1041202c43248c7f168a0214221841c899b1f0c6aa9479031a00840d281a313d608245bb8bd1162a1c0c09e85290ad212e40b8857d016219242668aff022e4a4c8e088db168a0e6c411882911a622cc04283bf088620f493b84b316bd13362b484c5239a465c15b810b238245745c542b785c2502c163418d834a51e46aa86290dbe1aec36d81a30f862ddc57f89eb0a52063458a81470e1645a436c82090de21b2c2bd879126224e6c2fa823d0c79063636f8aff0aea131425c813d0e060dd40c6882f10fa1c3c8e980c1165e1d6c10486cb0f220adc5a2850d227e2d7ca77926f15bd0ade29486bb010a12d40b580f6831b045c359856902e2208c46384cd099e14341cd8b45056e029c0b7818c856f0adc3c884b508c918a6a3c81a30ad205c46aa87c305860d040d086bb022e06945bb89eb17a22bbc58a813d0e061b8c0c680a70c52231c0dc84b90afa2d1428691c107362f0c4d38b5f0782199445088bb12aa11dc29a87ae8c530b0c0d081a5034627ac3e18d5517a22c545bb86bb28f215d431446e396ee1f0c6aa8bd1162a0b0c0d086bb28f215d4411862990fa474c597875b0f2e194c32a85af949e4d42161d4790aea1f0c00a879b04121d6c1a485af01c506e62fd85250e7e1d043098705145900863148b52802706e400980210585125624a86850ff11af67dc821b1c39075e4bf81d68d6b25e47ee466d93da279c24c89e48c4b0d5432e905a8bef1b8c58345ab8fba1e6a2c8c041279516262e981d1009620d229ec75b0c7112fe5298b43044e08646b34487855a0bc222dcf51044a38ca1ecd01d1c02408c81083d91ee110ce0db821312b10c461c7831087fb3b941138f8c87434bcc1198aec86df410c1158e0e86b7267421a8347868e0d6c7d3822b1bc90d6e10f8a56868f2d847d0433d844e0cf4118885903e307f40f88d56867b089c10c81bb113a07f46b343399e763b8c0fb8d3e86231efc9aa430f96de0c3c11582271b950c3e4808f28861708c42fb42f192e61c52176c04716390ba68708464859b0e0499142a18bfa2af41798aae84173c741059034852b3d6477681f71a990a1e5868223213e404c1478ed684fb3e7c74f828f1fb9043e31f810f0ca2088c1768eda84bb0bfc219814f186d08367b18fdb0436390a0e7cac3157105660fa81ff1a69044e7748f5303ee351a087cdd11b8207dc12e40f19dee088c6e740b98c9e16ac05c80f106220ecc0878de504423802087c22304563e82078c0b901e2193c01783e50226)) (q (ReplayFast.packedGroup 6 0x41487b8101225d04962e7801900a21aec1548319064a09542c3816d0b26187488281c8820b068400c820f27761b84104836106d61e4413b877f0f26173c02886bb008a27dc09286f50d4e0412107c01904120d841b5879104ee1dfc3c985cf00a21aec484831f0d560aa437a84bd225e4eec092c4bd2bae148c09289f7041d09de0d089871a0e316418f8988841f4b5c034420b9bf640020b6c5cf09ee17ac38b816d145d072609284aa831b014408183170e1a1eea0b4cb6714760526048914a827f28f43eb8a3e8237256c0c6821b04523f5a082c3f90c3503563d58d251ada0a8c694401981aa0064355811a803300643ef80d500a2041409f90a100324e1a09fc1050f16035400c82e700a204fc104831f062e1f740a493bb24f218720a4d18d15a2262a09fc0d5020a014400c820b15a609ca082c10506c1019e033875e820b1dec00c820b24ae512c3ee40d581aa1e1c082877b0f16006410586bb06c21f746b58711282e10dc8f385b4820b03543c3820b0d760d84082813da82e10ca082c0190fb9035600c87de80cf149c28f812e80330d84399873b0e6a0b9c10583c5053e1f6c3c6877b003217a403380d50b060c5c19090af09f256ac86740d580ce0c5c19085e901aa13fc2a2837b0b5204149ff93ba820b014445290a081ab019c18b8321063e014406a84f9114a265a06ac067062e0c8418f88fb0bd2082443b80510d7606840e490cf06f615642da95c90902041492b829d01aa4eec4d2813f0df2193c1bf8bbe80cf17a410480510d7606842d9899324ea0b0c29785b50c660c6c1f7833e80330f143ed82090ef61e3443b829f0e661cec39a82e704161f0c02886bb03420d0400c858313221f34033899900b204f42d9899324ea052496b85070c32299c53d83c925b20c642e2888311ea03c20a4c14902861d7a09ec051063e0c5c855864f053a0c8a033d0d9029e0df4ac64019878a1f6c104877b0f1a21dc14f87330e761cd4173820b0f86068420a82770836019c16b8281003205a49838f3f0596266434b8a7c80cf21dc104841b0612068418f8321027a083c03382992a0d083e107813f2775083e02880370839019e02886bb034200ec4ad8687053603c44ab80ed01ea040c1268b9f0ebe17bc9418066827b014435d81a1027a3bec7ae8c4b1eb60a6c3138e8f02061d7c20e8dd3011a083c42a87e10ffe109402681330e52093487985ef00ce0b7c15c442582aa1aec9c18f45183e00d44e28d4715263ba4879823b07ae39540298072883b54648979382827b06840de813c883706842de831f0f7a106c62682991a09106e2a585470836314434380f3128d106e14c821d191509de17387350e760f1414f87db082a08243bd878d10ee1ccc10581a100b2106c6198277043a0c7c637441b84121aec20d831f0642193c0728b9f049a44bc9dd85ef00ce4e0c89b441b8412190c320927503423c644c985b30412014435d833f046208d4192821105c63dac53385e10bda4b5c07f93970ebe51240128045009a13f41148f251e362e0c7268d3b1e461a941c882d500a6170219fc6bb067e193c080858502d61d7a20ac2090ef61e3402886bb03423a4418b831913260b0c1f7864f0b0a05ac9dd43ef83421adc161899300a21aec16b828102d2252c0b58584878b1f641b5439f95121294541437f83420bbc58a84a5161d035657283c909661aec43a812b01aa00921bdc6810afe12142ac402b805600bc6dc431da0623abc1478fe281a313bc06842e780a2437a13ec27d1b650b0e2de8276856b0bf4536428d8342209442b4277965a325212ecab9142a073c9e4420b80a209dc2e7825d0ba2082c3ef878d2b32174c2cd87c30d7606842fc861d0542149c14689f1104a0dfa146c1a100a216cc13a810522a909de12e820b00a23fc43ee420b86c209742cd80510586082c8508275020a21e2105c5d10ba617342e7825d04ee1cec39982c304120dac3c6820b15be15fc8c5877b00a22b040d089930b660a742c284fd051a0a0400c899902d23cfc165925a851b0dac0d08f6b00b23c64324822911062a0c5c181a505aa289a105c25d0ba617342e785d10e76184c161820906d657543bd878d0b36068402889a7056a13fc2a38879190e428414684b70b7a082a15ac5970b32174c2e685cf0ba2097413b873b0e66184c161820906d61f6434095d50ef61e340288ac10b6e166c3e181a1056a09d44c985b3053a0a3409984fd00fe0b9c7b580590c9e3c643208229046a39347928f1b1a762e0c79182f980a60e4435282d517210b9e0d08281133205a46a589cf03e63baa161c25d0e7617442e7836b2baa44da13bc27706f60d8213bc3610ba6173c0d08319062e1adc12e81550ba2173413b82c304120164327821d01de03940798e4d1e3634ecaa1893e85870e0c3ed428d80a21aec161427784ee01442cd85d30b9e0a340d08319062e1adc18e825d0b9a1aec14085bd003209fc1c187dd0fb61cec3c6820912960b0e0b58cf884ef09742e885cf0a4657543ed838306c909762e885cf0ba6166c02893bb04ba09dc146812f06d60d849c183850fb90a360d080511d2209cc2d9427784ba0e1c9dd425d80a24eec2cd81a1051a0bfc12e95cf029e08ec1738ae7242209da146c051277617442e785cd0ba6166c0d0820906d60d8414685b3025e) (q (ReplayFast.packedGroup 6 0x2bc455482f716050a0e04892ff034a0ad4546407780ee1aa4521428189e24a2a13fcd9b00061a1c6ce4277960a002213ac5d5104109b6112829484d32ccc1a48a408493282453b822b044237aa082c019020a16ea102c019034208141248361062e272c108c0191b860082105c59b0b461862102c20507060d82102cd55003206841b083170422272a0e0d58902834eec051c36b03821b740a080a306c20c5c13441418382014415980a38032028c6e1836081470d8413a81c10a52014435d8019034245fc104934d06d61b743c987910efe1b6c3678021130e1b8413680a302820aa419282330462299c10582050bf64d8c2e58bbe828314a402886bb0032070c99f81410202081453d4275a5ee0d82105c01904160682136c0190342315c655827f1989095600c8a6283f707ec3df4211872600640d0805104120c5c18c934121da05e2107ca45144e0dd450341fb941e02441bb8b7706e22cba0e0c0190a522f449a8873f0e0a274c02890a1109206844e591af0043008443b416d8f2a0c12064c0c90f8642cc5bd957916622dc41b28015069a039a064d0b301921f540b68a8f0122290a0b6c7d527b503263e1957921660d9485987c32af2008c00a40c7818e362c83a83e520f5031e0638d8907ce41da063c3df1179001e0638007019105865ae8ae882b33a145cc86e5223904de2b8896a8237542c1634117812e481a087c7610c71042624f8ab681e335cc0fd815880b338bc71686831c6100661b58019041100ee0488a3a803712944ea401986c2006c12a80590f0e00640d08051007613ac27c84f709ea15142a8805b00622f5c623819917fa088c9dd8001063e0c646068c3d288a09b40c9804d175e103c62083e51501035632f8a8680772b7401d832506320c7c00d825500b21e2c3bd878d0f0e014435d801903421f0c07887d910ee1904324864327762c2c9838231134608d41088237021e436c08489c508ce035425a87e9022e180c54086971469045e18c831f03423b1c09b811b022e402c1478ece826f3a5c7b6828f1f25045e0d0831f06323b1c08d811700ae0154691411b9c7240347688e7b030a0b54502411786320c7c0d081171d4a0a0480141178bce0a3c35282d502363b22087d4ef0c86190495e810f0ab2045c19c8d4901ee1a0c2238f0d1dce07047a18d4505f23d5a08dc3910b81045e0d080f5010a269c49f410f8a8e2ecc07a89c081e300ec18c82550f161dec00c81a10f864eec41280f1046e1f7455992bd251a11f4150896f02da3c7a078c03b063208dc3ee89d3251900ee3c387c3007603c44128add03024eec5448ab30fba136c4e9927922de2a1c54086610aba08ba078cff500b21f6443b864921b6006c12a878b0ef61e3400c81a100a21f0c4348add03022c2c087811b0ca2255c348860305ae03c408b84b51469046e3f484af119611a2087c8770c922b7458594ef03021aec1b68317063608fc12081370212119c25a8a350c06244471b82231f9d00ee01d831700361e2c3c381a1257a046c6f182830c9d00ee184801b0f161dec3c6878703421f0c107811b0076004402681612b32462c0878825150e0a34360897b0c41043e00d87870f1a1dec3c5820f003200ec01f8011053e058201dc01b003201643c3878d0ef61e2c107865104aa1aec4eb89a315821a4434180f1007603d411e810e841f01443f4804b041e09dca738362803701440e6801a81331ce402886bb062e1abc13a9303153202642144281898e0b5a00dc36104aa1dec3c687870032039407780f300360c5c981866f0572014401b81cb2a3244bc2688bff187e064c14d401b81e603bc072836104aa1dec3c6878700a21aec0d08281006e011416f89f700360b0c863893f13b21614ae489a685bf014435d93bb2656253c594429b89f631245d8841115020f9c62242818f0e297212ac361034206f40c04059834201640de836103032b744d1416180a22cfc0978259131613449c140598f16060416f825500a20d043e18059167e4eec4c587d90f9a0534790405983020d8402c8317050101663c581810f0e3d740d0829b06c2462c0c082df0f16095437c80191ea61e1c7ae81a105ce03a40b08e55134601640c9885b0e4224d454642e786c2462c3c581811a8e00647a989a303fe522a16fc36103020c7c140429fa17e260212ac1810f161e1c12a829f03423d7414dce8f05363c8216bc1a114022d9c51d918b22950a7e3c581a104aa257414f42cb8d760d849dd831715310ae61908360853f1e1c3c581a104aa3b5414b904084ab06043c5877b0f1a1e1c00c8255050306843c58787194a0d8402c844b05023d7213bc05102fa4cacacc89ae84ab0d8401b80512a32072c88f8321062e13448c5912f19ce13ec67e80e501e603bc6048cf708222f3c0c983e71501072e02895192b32447a0e4c36100a20d040e48b3f277605340e587cc841f253c23a8c1e83930d840288b3f27762304aaa801683030d84028923f257a060425787390cdd060695e878b0f0e229c0d0416d82da1a443458f5a82db3d2c3418f4c81ab035442881f71eae3a341478f0c824b26d404889ea820b08241b5877f0f261e441b080510b9e049400c8277020a028e0c080950ab2028c1544125897a1c9a082c1a10032083c9dd86e104120d841b5879104ee1dfc3c98051024a) (ReplayFast.packedGroup 6 0x39e01180e7034a039c0488a8b0faa2a3a078cb1b0fa102e6955827880a3012c1604045800e4f14a0590df008a4fac3ec80510031011600393c50ba6502c86f8019000e4f140d98b070fb60112028c007008a1f6c85c82cd0cdd0116003879900662c6c01cc0451fb208ac6fa4019800e174c0e8800f003223bc2d0821721be0b0410583c30bda4794879940b00721cec0198799010d011610f82211c8100e600390df06e6016c870940b05ba162412680ed01b61dbc232866d0491006686f82650ba60744870940b036617e402280190d1e149438587410fb6001c8ec92c90cdd0066003800d0022149401c86a307ae09ec00787191416235c1ad86a10e0a1d043e180510fb20c4443b801901c623d40488c5d146e23b432494208033001c2d2801880a3003c50583d704f61c641528087000e3fa446e89f900310116008800d00722d445b48649054a34bc4f44039896a09c200cc0071d8241b401c9052800f0114104805121be001c0ea801903424d041c995b921021cfc05c8d550b1a17f2051c421190d027eaaa93ba808b0114104409981e235cc04c8d4f1a7502660fe8dbc808b011404c809f06d6028c1b0800703aa00640288021149655544c540d58e4a101204fc09f06c1028e1b093bb013f028c00381d5008a026432781a122560a8204cc3610132001c00c9221004102669dd8007014635541b0801901de42fc3ba4045800e0684028908101320bf417d8045013e35542c6828c813f001c00c81a1014612b417f8a1311ca2b2c2e44099800e02641088360813306840039081037a146c00c8099047a50a478f871d2a6a2de407a86951e39026600387d11aaa146c00c8205221501165b980a313d5001e0038208806f49ac92780de800f075400c81a100a20d841b58105006e001c02280990f2252543d4820d13960a64190831718ae37640b6814d000a1c7c52080b116ad0266003803703aa006495e82a8808b075400c80511276383c7d594951261001e01b836103aa00640288007062e0534022829b23161ce4460893a808b0d840038317008a4c0c14d404586d60d8400383210f221e543ad8051008a4d040a04045820a027c06d931c800f0dac1b0875b003201440038795288e1b22003c03703aa00640d08179003200dc0ea82a900b60dac003879302c6072449d4037872600dc0828a0d06d60d840ea8019034203540de8045149a3a7c3c9828b134602647cf40d58032035407280f3006e04141b583610eb6001c0d08c5718b23d7c6a68e571d263d440ab95431e8e012492e879317e9011600c80d5006e068410e8ed7052e410a01bc0d5020a32d41b583610eb6075402886bb003200dc022858519f235c44ec853b0a8e323c68381d9043a1c8a06ac10506d600640d0805126161e4406a898509d103560c0836106d6014498586c9062e05343c887952902041450681a10132209406a86c112f628420c0c36b06c21d6c028930b0f2a1e4436482b9028218bc18b814d290224b40d08019052a04145068007211e03cc00289bb013210341ef88251501050600c81a104fa15640dc8d088257285ca0c4105825602ec05e836b06c21d6c0038051003206840a094b301ca0634370836305be4a2405181050301063605d80bd06d615d41b0875b00a21aec16589f702c623e4a8c41418aea006402887972616072a095c36b06c21d6c0ea80190342014414f82a90f220acc4e5818d028204ac57a8e0f12623eaa095c05106d600640ea829f05521e4415981a11396040c1b085750f5219543298321062e39940f4812b0d760aec92b8147032a28b215dc361000e006402892f50b960602095c12b0e8a04ca0f4c44d009a07a4aa742b58aea1d6c35d8bc3009a51140bf42b3853e0dac00c81d505521e441068bdd03410a7e1b0800700320a7c15992e10cdd0ace00c8361053e0dac2ba80510eb61e5ca4a829a853f488400b429b800e19ba0e5c45d03950a5600380190342353469982a31b45001e07783b3000e006470781d50342376414c8e450a360a520e5c01903422fd40e589ca841b075400c86b4800f082400383b3014e075435d8019055203a42e6851b040a0834126862b154617a44e890c10f6508368a7846127c61c2c2038740800f0a6c1d980a703aa0064104821b12e203a407a8e571ea20a7c106868b216a11cc48a8815000e002c3ac80a316f10a7e00c80e91cae08f4776829f03ea3c9a14fc0190bca09047a0429b83aa006414d8fd907663c040d0851b1fba0a647d5429b87660754053863f00320a561548208851f2dc40488a3e83ab0754104427d803206846858723054630920eac36103aa0d8418c831f003208c411b90bb2b7200840a682e3003206841508f27037a097212ac13f1481075618c814d06d609f412a8327003207548ca427d84aa09f40eac1d51fe909f612a820906d601443f481bb064e0c7c18c801903421e5c2b9827d052a229c1d9823102c60b8c460828f05760c7214ad2bd04a909f612a8f7504aa0c7c02881a121da09f2147c1a1068202c45a8886d16ad0956147831f04a90a3e14783191aaa08dc333428f8632053600c8051173a050602880a3029a0504147836482832b740a041c18b7218d463d414d80420a54028834102821f34051812f003207040a68eb6852b028c50081a0851f006494a428d8542))))) (q (q (q (ReplayFast.packedGroup 6 0x53c243411f80ce035400085a70c3a01ac2f580d1896a03dc0a887dc80d712d48a7865506e602f405d80ef01ca01ac47e8b7e80d71e0c05e86bb0ef2005422e8bc700d6542c10a401586e6040400a406b86e6277c08f8015803a0b12000c0d5041200044cd899f002a001c035894d0fae2652035c45708ba03bc20689950fae053400584a712da02444b34015a952000600380d50ca6019c1b982090aea00543ad879b143203444a6800108ae114422e8205017a03bc892814d13b20f4c106914f00d6102c4d3420d829a10344d340d19aaa0cbc033401581aa195403383730412001c00a80e304d207844a6800108ae117405e80bb01de03940a6800b041a28fc10888f3229e281c50b928904960344a5542118bf210344fd928914923b0c528420d81220d2441341e18fae09541538b3082f3001c0be838106750356104857501aa05e40f08007083e4f1407780e501e6321c45184bf0ee61424523814b153a227488183e7118a297c0c98a8083c3001c0bc841f278a019c2ba86df0f3e476485c875703c2456c281935882f3001c9e280f3000e15d403381790dbe1e7c3ab90b923b24f141048a470a8201240f080bb01ca456caa28a17134e468400941e1800e4f1407793bb21f614aa0bcc00701aa1f0c9e28067041215d43ee8755057a05e407993bb148e269c293816b133e002c45541d5911e07520cdd50b0d7614441c58a9882f3001c9e280ef01ca03cc9448a47134e233c092950b0edd0356003820900ce15d4a3b888127d63552033c0d50042019a0a5c41f174904ce00387bf071e075a033c0d510ee001c0bc89b101aa08243ee814b278a1e0c033935f096a114c9c1800706f20a24081812f2a4a2ad2033c00702f2052c9e287790f0608240f480d50fba26c41bc82890206019c15a8bc32b921e8402685a3265604cc3a78af680cf001c4d8814b278a1e0c1bc82890206124c2ba89a715b2019c0998085009a0ca4863414b800e26c40a5875b0eae1ddc3d0414b800e052c10480f3148e03543ee89b10d7615d43cf95db0e6e1b7444e816b133a1a4409781e10059052e06a845d0f062c9c22884570ef219543ee89b10d7608242ba80ef041a066c2bf92fd26b2294427a814b16fd066e22b87830d7608740cd89a70421066e003845d08ae1de43c180bb017a11e4292840b10320f340cd867a843b117422b80bb017a08444d384790a4a102c40c911104de0f52108c0070c964072106c0e5017602f41a78343147a291451d812b140e08141278a38840b02f49ac84f502fd05e600389b101aa0824440894d01e60394228814d10ee00541a78a3d094e127c51a88a3147100060bc800083d3001c000858f043e2e3a0f0c29305223a3c1108e808297001c00e81010509035610485810eaa07840f4890b0296081406a81ca840b242c1028921117e2bfa102c2090b021d540f081e91216052c15041e9800e0bc44ce80ef017a02ec0b1813106c6040489241e1a776001c0a582092ab6072c4ba80150fb20784460899c802b001c00a803301de25320f0c0070f0619ea0a8c23f131d052e1c487130eaa3fec104890b2946001c35d8af505d60bc40a8814b14a10766003837883ab26dc4c741cb93de288a0e4d289047e4aaa0dcc40127020ee4ab9861c836338ac10f8fc483433f4c10f8e3a832b001c6ee82231ed1060600382ad204d0466239835c805f001c00a402d800e00b470c802f1e624f140ca8e6f011608dc118906b1f0604646c180f520b63a8c0dc4119800e0654737802d005e4f141188f8300ae08cc825823720d63cc470c808b03de04649df402f800e06c40168e190302360c01481951cde014c0d08ec1009600bc04580c503a2438440985d320a61ffc83183e500e906c600381811b060684760804b005e00b470c81951cde072483581d108d64b8487085b70ba60abc8369021153e414c8318ff302ba0e4430685e303621a949e986630b29072600381811b060684760804b005a386411e90e103a23e0c82985d312c2418a0c0c007005e0654737802d1c32022c07a905b03023e0c0dc906b046e3ed4120940b2096179483141b980ae55220c0c00701ea416c0168e19032a39bc1188181047a418c83590a908e6438419b90528343001c017802d1c32061450a402f800e00bc6c180f520b600b470c940b21c2418c829876308622d54854823d166d00be003802f1f6a08c40d0402f800e00bc8318203030206865328f828303174c0168b95041207440258181008900be00381e0805b001c077802d27ae2d0400380ef1b0600b40d0802f20a6177c21a41a1800e03cc82d80ef1b0600b49eb906307ce0654737805300ea1fec3f590e1081a2b1444990a9047a3e0a016c007204203bc6c18f31005a03cc82d81951cde014c0fc93ad0ff6203c0d08fb5011e03140618473032641ac120904a8343001c81080ef1b063cc401681951cde014c0fc93ad0ff61fac11b823120d64ec47c14195846a06520c0c7350301065600380e51c3203b482d93c501ae4384829846508622c2a0c6cabf16e10606003890c82f3001c62b821919bd01ae07280ef00d505b6003862f0c6218b44a3816d18060c120b6c007113505360038f5120c208647e5407780ee3faa0a0c0210d761f0c3aa925f0d9e1b6c44740e7800e039c00a4105800e008400a87550ec2) (ReplayFast.packedGroup 6 0x17fc28c8b53003603c401087c306c62d9c5c5811107de18fc16b86b30936233430788a912660fa4273872b132a2dcc3aa84c50ce619e450c887e898b1ee4a60908512de17ca1f7cb6716a6050412a8b71005e0fbc058820887df2d145a98187112d04465b387c301e212540a0825516e22d4c00d8b4500421d5433086850f721404262929f112e1acc085811107de27ac9c29152898b050412a8189005d12565a9814104aa15b45b88b73168a17fc28c801b16be105c1e084c516ce2e2c24a44c58282095407880210eaa00bc3e184ad887e05bc57f414181e200843e18141098a1b7c3aa873f095a498a0a0c02f013e25d4104409f81e2008404f80f100421c1c3e1814126a1141e49c8a3689fb377c1158f8c89d322349a840f181ce1f0c078436f8b3237ba130c26110c507d6127810d03ea0a2a0b0c36f099d001e0038160816f001c05b43d9800e0f6219ec0070679136e00388dc85b3001c16c4347800e0d1a1adc00706b5135e0038964899f001c56a44cd800e16c2264c0070c49131600393ea897f001c37b44b9800e2e1a243c007090d0bc600382f08493001c12440a5800e0292257c007111512ae0038b80890b001c2d54481800e1af21d0c007074111f6003947688ef001c5ba430d800e0c3223ac00715c111ce0038b5a88d7001c4824469800e2532233c0070edd0c3e003830e82bf001c0af4457800e1ae2228c00716c902ce00380b283db001c0f6444b800e2df2223c0070da9110e0038a46887b001c4624437800e43d221ac007230d10a60038b10884b001c4194423800e2362210c0071549096e003825a883b001c50f441b800e1e9220ac0070f01018e00380628827001c37d4407800e3482200c0070b390fe600384128067001c01943ef800e2c4a0ebc00703ad0f56003858e87a7001c2c543cd800e515a1e2c0070d250f0e00391d88773001c80c43b3800e3fb21c9c0071fd10e3e00389b88717001caed4381800e57321bfc0072b510df600383c286f7001ca9b4379800e27ca1b8c00721510dae00390b886cb001c2644093800e024a1b1c00729410d86003946c86bb001c3b94343800e2fca1a0c00726d10cfe003935e8677001c9b24339800e4aea19bc0071bb90cd60038ee0864f001c61a4325800e30ea191c00717cd0c860038e16863f001c7c0431d800e387218dc0071f0d0c66003879a862f001c61c4315800e4122188c0071c250bfe0038e6885fb001c80d42fb800e415a17cc0071af90bde0038fae85d7001c82842e7800e3df216fc0070f3d0b5e003879885ab001c3ce42cd800e4152165c0071b090b1600390648587001c70d42bf800e3e1215ec0071e650aee0038ef28573001c6e442b5800e3caa159c0071e510abe00393c48557001c69e42a9800e36da153c00718e50a860038e46853f001c75c429b800e3ab214cc0071a550a5e0038fde852b001c6574293800e3372148c0071af50a3600390588517001c6c04289800e407a142c0071e6909f60038f7e84f3001c70a4271800e344a137c0071e5909a60038e5884cb001c7b8424f800e3542125c007203908f60038e70843b001c7364219800e393a10ac007066908460038f68841b001c7d94205800e3ee20a8c0071f4104b60038d1e8237001c700410d800e35ba082c00720c10356003906881a3001c81340a9a93a1cd400c40838c8e00b201cc00700723e6a033d07f0456389200acfcb043e38ca009c00700ce000436f80d50ca6004c00a845d270619a435d82c7021a542a00ac0070aea019c00086df00261e6c10481051299004e03380010dbe19a4009801501064eec03380010dbe0b1c09185290d7608240f487d901aa1de41b9857525f6009421191ad10e24c4c0994083800e004c0008209002a4e0c03386df057e0b1c35d80d50ef227fc0bc9215007e020c25a95890a56082c5ba81ce8107000400a80d72706019c36f82bf058e1aec4ff8f912429005603380010dbe0b1c0268209002607a41b980d50ef2218c229844d0d761f643298575002a4bf4512814b02fe009418a817b02650056003820900260354229935f00ce000436f82c7009a194c32a86bb149e1f643bc89a70a4a46843a1812d0c22278c4c683150265004e35d800101aa11749c180670dbe19543298a4f0026260408d401380ce0354000845d27061de436f85750e760b1c0b5950a8003035432a806700021e0c3bc806b0106115c22e80bd017600540548bc7081a021403d8013004902a6104806701aa195400087830ef2020c00a845700d61f0c0688151015204220a8c15114a206d676189a6802b0dcc261801516fd05464cd899f132a002c2538a8081a3115c06889a7087a1812068cac101a2042600390591f8e08647a440d1880a17fc056cb45012228d2041c007010601ac104830d00021f0c05687dd2b8a02a2056c00701aa00043bc865500ce082424386d70fba4eec0da89da8107001c06a80010f062f1c03382090106004c24382ab2775020e00380010fba430410484b526be0354035830d0ef219540338637010a571428083cd081a0ea404180d10482075c05686d7289502b605681510c02042455c41519566560458b40d1810a0342035c0d52852035403581be823f02445af406b800e000406a806706e608242d385ed0bd6187403581e9023e101c04285072776)) (q (ReplayFast.packedGroup 6 0x12fc1d9811304561fcc686403b84b611644318723085208945fc401b812600ec05640018036000412e401b8036097406f93bb010a281c0c68033073e047c2bc8b088037006c055825c803700849dd8d9500122a2405684a10036281a055ca0715124eec52d812b222e2c243e980aa825702b40048a890942281c9dd80210037006c0c6411f95124eec88b8a87140e021412e80df023e296c01080850a4e4a0c53e850b18ba23ac46a944f0319047e85f84a881bf281c5448563023e04ac52d401b950e317447591d70a1602b436291f302160974301925907e500065038a892776002400087c300362b0409f839f01ba047c53e80ad21f621a4301851301be01b408588eb23e6475c54383f307364e0a09fca0700124eec000801b15820e7c09f411f940e006c9dd87d9023d04fe56087c3140e2a242b193bb14b60a0c3ee860119e649b453e412ba77602142938a890f864a0c53e85ad15820e7c7f740ab94b62a249dd8009015a0a1c1ca88eb11aa2cf453e916325fe1afca75401b9612002456087db0fbe21cc12e87072776006c4b48a890ada1f0c8b380ad01562a1420b8a890ada04ac45681408257105c2bb88b7025619848b78a7f069a13842b3412b826a138c925411f8256047c503412b810a43ec3e1812b132a2c5454489ff01ba14b41fa81ca8257021487d809114fa1f6c06ec7d9023e04ac9f68009025615b41648ac100361f643e1811f027e0db41cc81fb06ea056454284170cca082406e936682b30d943e180ab015a180c06f88ed123e50f200dc01b094a12644ca80ab16bd04fe3818009025615b456087c3027e105c33287ad12a622bc0a0cafd041104fe095811f027e2a140d28b5e827f1c0c004812b15821f0c35d80ab015a180c104864901625184a4c412b85922b043ec87c3023e00244b18a3d148a281c10784a50e0604ac47388ed08f6247c51c80ab015a180ca1e412b894a258c3e1933501be138c0568fe5015628e208fc6bb14c1033e522809116ed00262838b52800300040b789b08003002421589b1005e000404881a5023e2a4409580ad019e04fc52d93830dba436c02692a505ad04fe01780df11d6235437e872d04b9047e01789b1038a047c095c0850065047e21580ad0a26037c47588d5019e49b491e934514fa1acc9478a5a819f033c5434001805e00241fc80011512002c52d934500662d9c0678115810a02b2000c9b12b1200048c68aa1162a2cbc0858251080100264d88b0906a60454010818d001200cc3e681a5010a2a4454780ad0a26070208ac021031a26c408a8033010a006c07a8104822b01dc1a9918d0655044620680ac81e317d418c40dda8ba2bf2068c41f01734a140564001851e02b408f80ad01ba0004010828f23b6269c6648111022a1c1c1bb838d0b02097409580b901a20bd407840d185120a5406883b90e760a72095c0dd19920ddc056800100420a3c8ed89a702220454095825d0da6082c144914905ea049205cc0dd06120e3405c412b84ba0c240e5825105de0a2414b820b04e5045629683090046045408fc603039d0456289937b11d6475c8ed811f07820fc40e7806f01e1000600087d902231014ac483770dfe02b4147802123b6047c12e811501e3571409240018eaa037418480ad040e00049a28573087e04440e5841300420ddc147840504a217fc807400181e21c64088802101ba0c24056828f0bfe1334095800104120cbc4ba412b815a0d8c049908d00772e2c1ce803a82231d5419c861481e347d420240dd822229a4095852d2aaa10148c68125015a008414785ff2436198407880d901ba436404983770036466425d40f1815a486c330828f004210148c68125023e1474078411f823e28e2095ca3101222cba088cadd165e024451880ad00420e143b3834b051e1584330822f039d03c639c837681bb0e140be87612b92107c8d584f7098613044c780dd139a120c1af40ad968a02b453c405184be2ab402881e481cf1f7c01940cf87ae10ac1ce836305f5032617c843904e102ee38385f6812728dc0488b52803b03bc072859f0cba02f405d80930cba117405e80ef01e603943ef87db003a033cad287350a1210344d382750cba02f422e87df0fb6007406795a501e603940d580c8819f0b1c5cc838e812700cc043812b2775007607780e50b02197442f845d038a091400e911d09be43ac22583810e3500762619289003a449408080930de6288a064c0210cba11740a693bb0fbe470c0ac819a813f220c071802c804303243e180210fa2033c6aa87550aea0c6404f80130676500497092210cdd03260108209005e296c0f080e2813f1f0c0108d550fa2033c3aa833b086a194c00089b714e6091c85e4001836606dc00040218042027c07340218412033c2ba802f0f860f4c01086bb0eaa0324930847d10320c6419d86df12ea03c4196863b281217c2078c6df2682004a067c0cf14b6008407886bb0222149423840cf827e033c3eb818c819f04fc4ca814101e2008401787c3019e4884597834515fe1ba453740cf8042044406780f082830504088813f031a1f5c0788021019f1f0c0b280cf0eea0d0419c89be82cb00bc0718208828303c401087550f86280c18c41118282044412a809102ca050452d4111828203c40108755005e1f0c12a84ad092a2dc40a08b73168a) (q (ReplayFast.packedGroup 6 0x744025800f046e437c02b81b3006a009c019810f0192449c39a81cb0716006429f821313c6097456086110bda04040b2867d096d0406016846507b2220c24681f311ea09f2064d3870fba52740ea40b3805a015c01a819504ba07cc1a340a98c02296a02bc057046200b401a80a90ba60d1c05981ff04b902ce1068223064102a601a8057046202a40e8804b0726055c12e835b02c607fc0168ac10c92260c4da84b521e60f32054c0570462009c05b85d321be17bc0e8800d00962e549f98045006611bc05485da80af0eec02b8239053e0a6c11d82a1006a058c0ae819302dd015e9a080b3056217640e88011001e00341dd805b006a009c02b811b078a056c0b180c9026e27a2059c5d903a2003411c8027016602dc5ca90f327e645cc41e40b3846208e410a85d903a20044007800d26820dcc11d83bb00b6040432e89ad0cb605ac0f580b30609040612e8ac1042a12d405684610c0612bc1e68a3080af0eec02b40c986e608ec32e89ad0cb605ac0f5830504be02cea188182806b00d426d80b307760a64138805782c606141c089b4806b08d407b803500ae18c456b8237000a1b9c1198291059608d40968357003e18740c98ac1150a242c3328a9080af09c411a812d01160a2c1188233049e0a4402b81930186204c3f081f5020100d60138271005a032401a828b046208dc0af8ac0806b08a41558231049e009c17c80350ba60744119823500960a44096829900ae022c0c28193282a02d2080c235274604b2013c01d004e43840d582ae80c708dc026c2c304520af2013d0e10bae074c32d818f038e009c00e8ac100c601341d690db015a20dc52d85ff0619018e2eb81d30cb6009c25e818f02d600740e390e103820c148fb907d254a147c0198783179204040be8259249a4bfc8ae928300c505f628f84bd222e4eec0bd817d22221f8cae7852a83a7063c0e380270bae0ec40e88012839f06cc07b8a25134d063e0e38027003a175c32e948f0cae167c86b865908a60e941d8862d031e135426881cf11de070419f8b4f134e289424641cf80661f7c8a381ca831f009c32e83b10bae071c00e818f03a202ca0c7c0270cba0e9405683b108b2114c2eb8657291e071c00e81cf11de063a0e7c1cf03a655cc07341cf867e0f9c18641cb8fb600ca0e3c5d721f2114c11a801d01ed009e00e85d7004e1b1c1da845308b211340c781ab8462101c12e406f80de09720c7c0ad067e004c05983e7103e0dbc186408d8422086c19b4027803a175c1eb81ab08a6490c1fd865d135a47dc32d90f9124e4b74929816b139218bc1ea800f0022009c0e08559038e0ae415d808d0166135c07682d90956014c03987fb21fa203c55d80c30612063c0c141c78cba43e4059830d24860f5c2df81fd03960aa4076803305b21e0c02984810546071a0e5c4d7061a178c059865d07ae12e410d81cb040a07363c180328397086c0fe85bf2a0a210446f860b0e4205420e0c323054e086c19241ab8382175c0d584590066007407b81af046a004c86b87df0fb608fc89341c18bae06ac1d481d0821b043408d826513560a220d7c54f0a92155c47f41ab803a175c921865b21f2494c317833f250a2494471833e803b0074019419b881e02b20c6c735006505be09289c2821f043c29e87da82d71e2401941658aea14f416f415f8d060b2c15f93a1059901ae2e690f880cb04749dd401d803a097407780f3016e438420e401d84ba0194077801d0e764f5c20393bb21f64bec9f9401d81de019400e87c32952527452d861d00161f74073875502be0b7c3f285cf136e263c00084b505da08cc035415f801615d400041598a4e4eea094c0852775019607793d702be097400e815909e61f7407384070bde04a40348065078606620acc25d02b205942828141080d05960ac815f0b06007496b806901ca456ca0c83c30859057e12e873b0e6603bc9eb84070282056627c855122b505062c1958905390076077845f01e6007405b843b125a117498d851f0cba13ec3bc8cec803b03bc0728141003a4eea0a0c45f0282056427685490d7605aa0a0d45521f605020acc25d2826056487d914f080d056612e9413217e101c09884610a4e0a7200ec20928262b74a1890a50282004c00e414184ba504c65a93f3080d04fe12782e707ca0c7a05bc40d016e02b208ed2890ec903ee51c849f147900ae10490e1005603cc077941301ca103405680b7023a031c1ef90891cea08847e1940f046e08cc56e908b20ee1a1c07d40c78412438401580ef01e6103405680b7039a0dcc07287f52826016c84890931cee08843b58fc7281e08cc56e80c703262a3c3a485750786057a08ec209005603bc07980e5282611cc691940f046e08cc13f8add1b1a03ee0c98a8a805708248708e2900563464969876301ea38d420d842f0011023e0858187098e29646368b50805700ac6f68231027e3782015c02b1026082487081591b5a0c8410188e125a63464029808f04ba030c0c98e21047205046f0402b841243840ac8dad0642080c47092d31a32014c1dd802b1b764d0413d808f035e38a41c8881d0fce03ec6fc82b11c72111c263815b2b9604720acc0ed01d238b42068d1916c602b20a0c1f31c0d04fe70381f304b904ae1f280ac823f0f2405640df9936448a055c3b3097e02ac11381f08157) (ReplayFast.packedGroup 6 0x842ba802f0f12041422d936d002900be00d80a704921054118802f28160974560823701130dc41158816805f006c00c822b014e1054124823109fa022412e81f32069006e2b985750a860234017809301e602dc077915b013a2b0427985030c92102c00d9082816f023401780f3004215cc2ba8789125a421c062801b029a4f5c5a6402f8aea02340108573016e02b4939802f01e6421c06180c5029a06ec9eb92d302e2350a062c0c30aca3dd43188d991ea208c4002939f04b9030e082909706c2089c7ba8f50805f023407787890aea02342b980b724e602b4079802f012e070c337402f80322b045a393d70012192401740b7811a15d4010857301e603bc05b8789125a10349eb85cd21f2053205bc0ef003203cc04e840d27ae2d1c04b81592776070c8d2409d81de00640799253009202745a3408d804215cc2ba855b0a7e2b040468a3b146e28f462e864911d223b4457891f088231fc34d8417015a19849438a38811b030c56085730aea14fc0628009030e023444b80b7015a038c065920916bd032e2ba80090042156c20b8afd115e246c34d942d0cc22ddc90d890b06cd03162ba80b71105030e00c80f504f102de2ba8035812200d205ace271a2e38b4206812a811b05245b3400b8042002a045cb09148501f60b994da80a32544028846e80eb275c0a18867004a032c03e8239288101ce122801880a3014410981e680e342dc9dd4063871a449a02ac02114b6002c000405395820084005839e809b50649dd4035834a0002017d0911b26420a014ca8f06aa281a013c01904da1f2a00ec16308ce049200cc01d00aa03dc0318019005e013401a80550432022c0298027056a3454014830d12c20f9419a823903ae064c06188130ffe11dc03a4029809a00d402a801900c60864017808b00a600a40138d15072e135c178815d00e21fec9e9807306f60f5c230407180a61fac4078a9301860cd40c9823903ad00be00c8063005201c4560863f040608b442e891b0c6208c412e84bf005e0012038c0290c62013401a80550032018c10c808b004e0ad468a80b704de2b5c1ef8431046e00cc15e878302320a1440985c72559018e12e8063003208c42034063809a086c01a825d03f2054202ac0ed003208d412184d70476013401a80271a2a0cfc03182b5066a0f7c203805500e1018e10d808d05ee10c43264057a486004c86b404d80320ae401a825d03f2046a014c035004e00640168029009a105401682af01ce221444c88c307be10bc7548062809b009c00c802d00520abc01a8d1500ae03b4062846b015a014c1ed83e3011608a418b83270872170c1c88231046608dc19a82b3009a06b40c986230bce030c40988110fc222643f388f7100e078c1d1813b04ae1c0405a80fd0fe1039e11a846a818b0f5c169889f100603b425a846b00a6022c0398c710352220a02bc027003200d468a805707ae03b4235805305720abc0168231046e0cdc02681ef00e30d649df4057806a006415c80570066115c0fc80271a2a03b4235805302ba01c43fe883916760c74059c7350c39015e0138019076600d4016802907ca0abc118810e80530c4411482b48033015c00c842304b9006600c8057006a009c01480b3018a039c07683570c6204b2073c03500ae006401480b3020206340e680e68203009c01a8057003200a405980c507ae437c13d83bb020210ac32e94550ece1c6441e810d23462e12080c019006a015c01480b3004e031486f83d704f60eec080865d28aa1d9c38c810d01ae2c2a086c2ff05421b3411e4101806a015c00c80290166437c2ec81b302024e1c01980c90fba0e241c188d68203009c01a8057003200a405980c521be17640d9810110be072c5588263160e0df2080c03500ae006401480b3004e031419483bb05c2040493080172775031686f827b0776176430e89d106de5014535842b0dce1b7c062825d134e09f40f9824a818b03b417f82a1047a055c0c2844e8167009c05b80ed05fe08744b08268805300d4014801900ae02cc062813f0066039c3c1810d026e0c7c18d872114b504de01489ab026d04fe013803500ae04fc0ad81378512014c0ae81f300e21fec3f593b103b60b1416782410629031601a80270166022c02980290032176402b8137015a04fc0ad828902ba07cc03887fb0fd6203c9d881df018a0b142f0846d0c56435c485868082b7014c1f281f72746212c400807102ba0bf209bc027016602dc00c84b5006619743c18944816702cc060801900ae03dc096c12d02ce5152096c5d903a2004400690df06e60eec02d812d13a20dbca02824d14d61b7c9308033002e1224287816305b6054a096c5d903a2004400690df06e6016c20183f706ae12d4019862b0cba1e0c399824d02d62ac415292d905ba0c140cb81528203437c1b980190bb2074402d81b3004e435c44491e50bd205ac5e1852508e2557c86740b3818200642ec863f0376080c87c822d10ba246c12e8ac101ee00be24984b5015a00bc129401980ae00d4013802d003202dc087813f01660f9408040b3806a015c0138019005a02cc05b810f027e015418882eb005207dc07682ff05fa057403887fb0fd64ec411b82cc821f043c18882e713560baa087c0ad096a043c21c8008821f0c849d08336820309740f98288803302cc11a82330ba6)))) (q (q (ReplayFast.packedGroup 6 0xc3401583e10082012c2ec80190cb6490c0d0821f28fa1e0c7e18d651d3a468c7e883e300de062c04793351379023606d84b3011901ae0138249096602b4301809a8077097406d8ac10002003c01c8027046e08c4a5b80ad0c0600cc01d80c726da010400c822b1f1e40e40f98d9a807700e4000800f01b608dca5b80331582097405686030462009c01880f51ae500ce29e801b06de001401982de806300ec1464001807200040358030814f38b410f8fc6806302b40138ac104ba180c01889ad138e028c9a9830c814703cca0981088063009c04d80a701e6110c018802a8137009c12482af01ea00c4470801880d7000401c802701b612cc572808d017e0922000c0390afe009c00d8233000215342a98427000e497403582df076e1054259801b24ba0b7c0568ac1006609741db8603076501ae11a8237013601ac05180a5815a025604a8ac0814712cc247406b807208dc118823526da01ac04d848f01ea02da04dc03921f2175c2db800100d6526c9b6801b0afe154c2a6925d0466001c5748235046e08c4013850107a211fc1e487c106f202b443b81031b9a026c14686030149026e013803b012b180c12e403b9e9208947164001846a08cc1188237036e00e42bf801b0076124407984ef0a0213d41e883c9015a00049b6949b21f2173402b87550ef221dc39e8a5b1aaa17fc7ac875d01a9015e02b8558800300e401d80f3036e08d411b82330c120254235830f0326000204ac237046a12441e483cf09de00e401d801b07c223bc26c80f5003202b400d8021158209740e886030bba00ac1b5822b013e29548b34039896200e202bc9d915d500e620f801b0076004c870880a80634f5c86f85d30c3a074436f804b008900be11a80f6804f00c4013802f158100ce00d80388063009c0188057012a08dc04d803307661144560403389260394019409b892600c4404809502ca009c00d80b10bba11940518303078e320c15883a0812b00c4013801b0026438456f89a680af124c0188809004e015c00993d705d1015e00d8165007314f405982d4806300c432a80270926269c06d814b0a1223bc11b8056806714244d340318062124c00d8655035e1d6c2a98027015a2b044d384a7012a038c9698032806300c401c85510aaa030c01380ad0036026c07780bd00322b044d3817f094e038a04dc027092621c404d80b18d8e1bac3f44095802600ee11b9474807300c40618493007215fcae49251083e130c02d8a51007621c201cc027134d00c604a80b10032009c2498ac10072269cae4841f09d613e427b84f50062122a05bcd7304b902c6013849301de269c2bf82611785025601384930aaa0254969809b802608dca3a89a6812b195432980c3004e02b404a809b0026085c198813d0462097443b86031ae5026e04a8555004e124c00d809b2616041c0da846281371554013849310e21fa40278107039d02562a585510036124c04d809501ed00e62bf8373016d009e01c8ac10926006c12e80c514b61804058801301be08dc11884c1270e1d5c0658bb3081a0a046a4868d10ca11742268307004e0ccca3340cb846603bc04280ca8163438405892d30ec502c62498b3506e6438402d90c115820064206832901f23fd405840df818a097401c80c31582124c00d8013046e08c406f8819101209ac0b280ef00d221946a440df8072004c249801b0b420f2c06f8117042e03f40428ff481fb124c20585271fe9037e2498039158209740628a5b0c02004c06f8597046608c406183a52702097401080c90b95037e1e58233046208dc06f863701de032e07383b2818b00e406580c5079611e4308870921c2004c11b830a819700e48608ac100361d5c36782df0196006404292d300360b7c009823301cf007c9dd40cb8162099c05b40c5892600e486080c31582006c40c880904d603bc1768019002602dc36f8164818706cc0db8012816f03ec1a78afb093e2bfa058c0e3093e2cac1a48a38807700843be8783007502be32d8005241d0276471849f09322d4a046c3c900360ffc24592430cfe154c2ea94c70a4a1212029c235046e0ffa01cc01b15822494249803911460ffc2aa8241033a014c52d8129114615542a9854d079215fc07b912f107900e656080db1249006e29f857500362b044929209005f02b490984a316a5006e2a1801b014e00bc0468039055e03d40768019031208cc049c771061e06740c98a068073006c01780f5003208ac04680a70042024c3c280391b4208c47cb802104ba07cc0b04093803600bc07a80190456023401085730aea024c2fc85d321be07440258ac10d3e248c55582a51a5e27a44c18c5d016226f2049c02f01da2b04017808d003603d400c822b0ae615d4929855b0a8609740498021015a459c3018b8b2111024e9b0930108a90236017809301ea0232049c7890036029c01085730aea494c1a090f908d1023600d8019044a1e3c3c480a7004215d42a1808d08d235347a38631046a00147ac83e5015a4c040cc89bf02b21cf402a408d8036006410f878f0f12029c01085750ece024c046936d135a3f7430b88ef21be1c641eb83bb04f61b3474f4093a6da06c2046c5d90036006410f878f0f1200bc05380210ae615d42a190f908423f4c1f280ad26020dfc1dd81d101da02bc4be94c303321ac2017c01b014e) (q (ReplayFast.packedGroup 6 0xe1c4ca836900be221a058c00106aa022a057c4f30a06015a056c3551479010e02181b8815317342694055823e013402a409f883e027a038c07100de00b2048cb2f015229fc0488a3081532cbc0d28a30814f01c400c407980f201fc0a180d7023902962b0875281470efc1f5811e8143005c045409f823e122a04ec6bb0175026e19e801881330004264409780de027a00ac015020902561fe827c80530004014408f88da0272046c00104ed02262af8496810f1d9c1fa408580022082040c00121ad01ee000865880e70004039407580020912038c001010d01be000865c80d700042cf40698002523a033c00110bd016e000958280b310440564057881202b202ac40b0159014e1d480ac809f12d4056404d896602b2025c081015901261d580ac808f0e9c05640458c2202b2020c613015900e603d80ac80671494056402f8ed22242015c7c70d85009e1e7867c803f033c9d4401d8016296a00dc3550031005e00082088027358c1ee83e71ac1003e7e38fc307be3592003c0b516c63462002c4331221000601380070002003c0098017000a029200bcfc721220884146401381e6003c00280ad0002001c013824901ea006404a88e08023180c560400f800a000400380270bf20034079809a800b00040038027000a003c124844301de4384206400f800a0004079800701ea006447082af15820974870860114b601044a240058002001c0138005001a03cc07a82af0ba607440258403001e00749dd400f855e174c0e8804b002206cc54d89fd008a0152006c24927ae110a002c027002612d49eb82488003001c01380010026195402d92d3003200141b9800d096a003c9eb83bb21c20744194955f004200543c1801727760adc07c401781ae480400b400f801a000425a8007002619542c881d0801b003456080ad000a09ec003800100264b4c00c842b04ba0eec87086030056087c0c480211f86359474e8fd300de113c3c18fd0801b001c000801325a647941dd861d24c200e2002c0070002004c969801912ea016c013930b0fd2437c00280ad00661124a0d94950cdd001600380010026437c96784b50b210006002800d21be1fa4969801b23ee26b42ec89c9086e00045669301259e164400c897501da0132000c005001a006c8fb89ad0bb227243f492d321be016c00f80070002009c00780ac801b006c002805b23ee26b42ec89c9003e4b4c0038001004e00bc027800d015a271c007c4b700650036002802f1582012c0278011001e00342ec805b003647dc4d689c9003e4b4c00c80070042011c02491f7135a272400d83191582196c1b98305248641f40b1850f00a6515439992d900ae56240288c6280af235c0bc815280a709744a28a5b0fba18048b582ad088d012612e87830dbe01a405481a0808f0014969802f009e006c025805b23ee26b42ec89c9003e1034a2a883d23464eec06b80f6805f4d4c002401f808e4c2c1b9925c800b009c00280f3000e03bc0178779135a006c001825d003e02bc0b685510a96171492e8049081a23c4a2a873b00ce05043374005804e00040038ac1005e1e0c3bc91f7135a006c19f81e9096e03d400c825d00a6149c02b8059121642fc87d813300d60dcc4c092fb054a00144ec830480d74bfc06e834f144d016612e8a5b037e1804186405782f2072403a8aa1024625d2029c007004e0cfc07a801900024eec7fa958901c6121c048890b141e075c120891109ad00be0038027004211a4079814c803f2b0412e80ad138e180c051830c800f00bc02b805304ba2b0400382330462009c035872f00b2180c00f8129015901ae02b802100a6097456080070c6218fc11a8233046206dc01385f90b9a1a7c527891d109e019c001801f2776021403f80790602082c03581bd25fe12a43c18669146614aa035ce511dca080479c8193059e29f2033c0671dca07cc78e406783f207bc7b9402f80ae014c12e8ac1000e18c41198231036e009c52d860100b2001430e81bf0796019c017845d15320564205402f80ce015c0174067804e08c412e805300ae2b0452d860100b218740038233010a039a02cc03101de1cba02bc233000e007c07a805304ba18c411a8231046e06dc00d80210132172c00283570c3a1de43c184490e764eec97d8131216e43ec27f813900ae0a9497f4053800e00ee11b936d25a617641dd8445086600e600b866e800f00ec0038f7501e60bb2003c03b046608c411b80271582097400380390112016201cc1b70036174c0e8800f0a7a0b5401c82de800f00ec02d8235046608c411b800101ea006400d8021000e0dfc16a806722160b5c158875b05c607ea003d0e10036001c3ee804105be0f0c29e866b033a003c25b81d10ba64c0403840418dbe4d32003c01b0eaa45ac3e082df05a213c428285010bba001c0cf87b103a210cc05095d2807708c4013803b082a03d40f6825c8077006c04b853d05aa0b7c0778233046206dc01380f304ba1cbc2e780398e6a0322019c019006602d410f8d628003000401d4033814e0a32000c25d0002003c01c802701de03cc02380410462014c019872e8083000402380f304ba2b0401c8027088626b404689c7015a180c051403b84ba2b0401c803b00d626b404689c71582097401d806b0c7e009c0108039011a02b4301869f12462aac06d80010ece) (ReplayFast.packedGroup 6 0x4df447388e910a620ec423876d231e00fa029c03b0079013608a804c807700ec0aa93ba80770024010804900b6145c99a88e710a6014c01d807f00b900ee01094e9007647241bb404d801200cc0268055010a01a2005c04914b6002c01a856b00b6296c63a88eb11aa1454ac4837700c301ac12e402d80de01841a8802c810f1d34004805f05c902162eb865721ae02e2000c00127a1011e000804680df000403740838d122b02015c02b1581020609a8ac0805f00bc560407f8a722b0203ecf8b158101ee0708ac080f3181c5604077a2822b0203ac4bb158101c69998ac080d7513c560406995c62b02033d2ed158101968848ac080c3191c560405f8c8a2b0202dc4a5158101663e38ac08013000400440538e960282028c1152499006e00d8a5a809f46ac048404b8612029a023c30900e1010e03e8090807756ac048403996d60242018c30903f500a68e18090804f0c2403b4025a2fe024200cd16f012100561bc8090801f4464048400d861244e2003c761012100161c1809080071604a0840018412000c560804f01ea006400080210116097405280ac8007000c00282090002022c560825d0c8e001c0778019014e01cc01080ad0d760294028803302220164870845d03ba026c089400784ba2b0410480050006001c870800d014e01cc35d8051002a180c1d985d7001d0056870803300b2011c0ee800f01550036104800721c200040458ac10c8e097400180e9001a011c00790dd055e00b41198074801f0204013400784ba2b04104800500061194035800701d24b4c006804b007202bc08a8064801b0084000808b0c060294018830d093a08dc2848b5e800f45dc2328ac1003204443018007043e08940078235046e08cc01d85091eaa449c02f400594b6000c01082091582000412e808b0fbe180406a9095015a129c00280610486027a001c2090006016c2e6806909a6034403d862d293a0214033806b002e003400a87db0e661cd4a1f94c500f21d3c053852b022a04ba00ac021158201840a6400d8042173403d949d010a01ac560805b002e4b4c9a093d7014e2c1c00287db0029001602484a701a20182001c209000a4f5c001824101ca03bc11b8019014e0d7421e8adb032600a2001c00527ae0974000808b01ca03bc2848ac10c8e0184001800d1e9607bc1188094800b0004045846521c217445608025055e0d0c3238043046a08dc23a80a70a120012013cac10bae438404280268097012c029811080f3076416389b080270fb427183f2801f0444009800e8037002c01a40058036001203ac01b0125018600d80fa80bf006c488405d803628e2024c01b147900fe00d8a26807b006c4da40358036281a013c4d7061a1a2c19f40259582005c04580750105008e39c80908037006c00b808b007a045401f401b8046143400b808b007a008400d80c1019a036c069802714b600d44ca8b5f004a26c433a881b118e14d456088b70fd900d60138a5b0036034c06d80cd01ae005c045803d004615a401081a512d22a149bf88e90c1e19d44878025aa9a0094091807f02c5009e00d80db01ae030400b808b004615a4010800b15122a149bf88e711d222dc307883b225a4e3200dc023002e022c01e8049132a006c0a18add033e02441b6838d16ee46d452d8079216d006e56080491512002c52d8995006a002400b808b007a008400d8b5f083e12c4013920d0a12122c04387db0cee1404274890e8037008c286801701160084104801b0c8e097403689028093005c045805f007900d621580350856005c045803d004600840308a890016296c294805d16ee2b0427280490946132c29a874d23f60244085809c80bb008c00b808b00421d2c02e4061802e022c011802115ba02443a6805d89962b0201ec03d00b9008e01e802300bb4fd40b74023812e2d9c00b80610046071457f85811582148c25e899501160d4c0248191011a1c1c48b808f199a048404c80a907060de402e8019041102a658a8aff038a022c48b808f199a0d4c2b789950042024435681750e9a0944a0b912706da0c4c43e89410832082204ccccd0242245c0a383890a6224a4ada874e811f15bc4ca80210d662c043688a1b0122276c8938175171a2c52046c06100462bfc045835314b61f7ca5c8b1505e6133a024caff01160d4c272802d00de0822011c061222e049c02480910046023c5a984e5005a51fc046870726e21b949b7953d058102360108ac1011605d452d87df052626845af91db0119023e88b8061132a0ebcae18a5b0fbe29bc046c00b1511012688b808b024e0184291899507060ef41a5867f111e2d7c1d786ed011e139410484dd01324f44024406180c22a2404691170fb61fdc00e408d95820234104406196ee2b044ca8add0a66024421281fb162a445c6ca808b0046296c5e287c500c2002204bc0170116017e010820904ba2b040588019014a045201ec1a900be00f400b81a31512055406b802128621f7c0c0405f802e05547fa8022807b005c045803d007f006c104403d802e022c0d18a8902aa0824056803f162a0e1c96492ab02f600f402f403f802e022c10480ad02aa02cc01ec03f007a3fd402580f504ba2b0404b8603243e0f3403480a88167005c04582090ade068c544899502aa00847fa91df0122033c8e4895310761064560405f829e))) (q (ReplayFast.packedGroup 4 0x36400480490abe0084002800f023e019447591d711aa23a43078513001a007c1e88503079e016c01f86bb033e066408e85430aae004c01e807514b6001c33987b501e20042009c009023e140ca1c816901464a4c03694ce801f0024281800d003e003c00a83bf0092016c02e8013082e46fa00ac0090092016c2af8021001a007c45c88b71076239c62e8c7500e205a452d8517268a00f40458d95004e019a009c503001a007c1c6819e8023002433080810115001e00488ed123e23a441d850109de00a4930808b010e00bc03340058022006c9dd804900420024006801f0e0e001c00280190072198402e8037022a058c85b80ff028a005409180730411004601a801d001200d4010804900b6069c01e855f001a007c01280650a2623ac8eb801700da09740088013073a05a49a28d950116009c03c4017806a01240d3803d002e002402485130042022c03c866f004e042c6ca91f302d1009601a8049034e00f408a804b0411003600b87a30fb60024045802100160024045805f007600f401287a30092016c006803f00621c0c0bb87c9004e142c6ca8168801b0024045803b007a00943a8886917a20034359930701060db40b4802b22c6009a012c0a100121d9c0298025006a1d2c02c856b00be1e8c02487db0016016c03b805d009a) (q (ReplayFast.packedGroup 3 0x476c0cf80150cc229c402e40038002003400f83890006022c859801c8007003400f80010006010c4d8802d0411000e004805f008e0822000c011000a001c007800100de0822000c009001a007c010808b0016017c02e804900b6000401e873111d6475c001807d04b9000e004805f00ba012447488af01120e6c476891f1076003400f802100161c1c01980030e86015c0cd86b3010e03ac02740038012003400f86bb0bf20114020807b135219840314001828614a40018cf500020142008c0090092016c2af8021000a00fc0088a5b0a2a31d447588d500c1004600691f5003d003e006801f23b60012003c005001e) (ReplayFast.packedGroup 0 0x480490002003400f8389000600d4011958b029e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36399 : (runProg 6 (evenMask 217) (s36399,get4 s36399 0) p36399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h72 h78 h87 h88 h92 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u86 := (R u88 (R u87 (R u72 Z1230 72) 87) 88)
  have u84 := (R u88 (R u87 (R u72 Z1233 72) 87) 88)
  have u96 := (R u88 (R u87 (R u72 Z1235 72) 87) 88)
  have u120 := (R u88 (R u87 (R u72 Z1237 72) 87) 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36399 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z7711,(R u1 Z3 1)⟩,⟨(R Z1015 u24 24),Z5046,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1879,Z6118,Z1879,Z1879⟩,⟨Z2646,(R Z6992 u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u72 Z180 72),Z3595,Z7818,(R u72 Z180 72)⟩,⟨Z1310,(R (R Z5268 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2025,Z6434,Z2025,Z2025⟩,⟨(R Z2834 u120 120),Z7189,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1433,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1433,Z1433⟩,⟨(R u107 Z2238 107),Z6690,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3015 43),Z7422,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4514 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),(R (R Z5787 u32 32) u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6851,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3193,Z7534,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R Z7737 u92 92),(R u65 Z31 65)⟩,⟨Z1104,(R (R (R Z5098 u78 78) u86 86) u120 120),Z1104,Z1104⟩,⟨(R u109 Z1924 109),Z6226,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,Z7011,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3651,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1326,(R (R Z5314 u84 84) u86 86),Z1326,Z1326⟩,⟨Z2060,Z6514,Z2060,Z2060⟩,⟨Z2893,(R Z7238 u92 92),Z2893,Z2893⟩⟩,⟨⟨Z489,Z3830,Z489,Z489⟩,⟨Z1498,Z5678,Z1498,Z1498⟩,⟨(R u107 Z2271 107),Z6742,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3067,(R Z7449 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z776,(R (R Z4580 u32 32) u96 96),Z776,Z776⟩,⟨Z1755,(R Z5867 u112 112),Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6880,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3210,(R Z7588 u92 92),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3496,(R Z7764 u92 92),(R u65 Z64 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R (R Z5154 u32 32) u78 78) u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1967,Z6322,Z1967,Z1967⟩,⟨Z2738,Z7033,Z2738,Z2738⟩⟩,⟨⟨Z300,Z3690,Z300,Z300⟩,⟨(R Z1356 u92 92),(R (R (R Z5381 u32 32) u84 84) u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6562 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2962,Z7261,Z2962,Z2962⟩⟩,⟨⟨(R u107 Z542 107),Z3873,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1519,(R (R Z5754 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u109 Z2316 109),Z6786,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3101 u92 92),Z7467,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z904,Z4924,Z904,Z904⟩,⟨(R u43 Z1789 43),Z6002,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),Z6932,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3263,Z7612,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,Z7786,(R u65 Z118 65)⟩,⟨Z1283,(R (R Z5178 u78 78) u112 112),Z1283,Z1283⟩,⟨Z1990,Z6372,Z1990,Z1990⟩,⟨Z2787,Z7126,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),Z3737,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1401,(R (R (R (R Z5468 u32 32) u86 86) u96 96) u112 112),Z1401,Z1401⟩,⟨(R u43 Z2210 43),Z6600,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2986,Z7402,Z2986,Z2986⟩⟩,⟨⟨Z606,(R (R Z4084 u32 32) u96 96),Z606,Z606⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z5770 u32 32) u96 96) u120 120),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2332 45),Z6811,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3147 109),Z7486,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z960,Z5003,Z960,Z960⟩,⟨Z1851,Z6058,Z1851,Z1851⟩,⟨Z2575,Z6954,Z2575,Z2575⟩,⟨Z3318,(R Z7689 u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7722,(R u1 Z9 1)⟩,⟨(R Z1064 u23 23),(R Z5064 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1884,Z6156,Z1884,Z1884⟩,⟨Z2651,(R Z6997 u92 92),Z2651,Z2651⟩⟩,⟨⟨Z194,Z3601,Z7823,Z194⟩,⟨Z1314,(R (R (R Z5272 u32 32) u96 96) u112 112),Z1314,Z1314⟩,⟨Z2043,Z6442,Z2043,Z2043⟩,⟨Z2845,Z7195,Z2845,Z2845⟩⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,⟨Z1466,(R (R Z5643 u112 112) u120 120),Z1466,Z1466⟩,⟨Z2242,Z6710,Z2242,Z2242⟩,⟨(R u107 Z3033 107),Z7437,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4560 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u87 Z1616 87),Z5793,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2490 49),Z6856,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3198,Z7538,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R Z7743 u92 92),(R u1 Z36 1)⟩,⟨Z1114,(R Z5129 u78 78),Z1114,Z1114⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨(R u49 Z2700 49),Z7017,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z255,Z3656,Z255,Z255⟩,⟨Z1338,(R (R (R Z5342 u32 32) u84 84) u96 96),Z1338,Z1338⟩,⟨(R Z2072 u8 8),Z6528,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u113 Z2924 113),Z7246,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z505,Z3845,Z505,Z505⟩,⟨Z1503,(R (R Z5709 u32 32) u96 96),Z1503,Z1503⟩,⟨(R u107 Z2278 107),Z6753,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3075,Z7453,Z3075,Z3075⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4588 u32 32) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1770,Z5954,Z1770,Z1770⟩,⟨(R u113 Z2515 113),(R Z6891 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3234,(R Z7595 u92 92),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,Z7771,(R u65 Z68 65)⟩,⟨(R u87 Z1190 87),(R Z5158 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1972,Z6332,Z1972,Z1972⟩,⟨Z2750,Z7069,Z2750,Z2750⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3708,(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨Z1360,(R Z5394 u84 84),Z1360,Z1360⟩,⟨Z2176,Z6572,Z2176,Z2176⟩,⟨Z2970,Z7273,Z2970,Z2970⟩⟩,⟨⟨(R u107 Z551 107),Z3877,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1527,(R (R Z5758 u32 32) u96 96),Z1527,Z1527⟩,⟨(R u109 Z2320 109),Z6790,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,Z7474,Z3105,Z3105⟩⟩,⟨⟨Z908,(R (R (R Z4942 u32 32) u84 84) u96 96),Z908,Z908⟩,⟨(R u107 Z1815 107),Z6008,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z6937,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3267,Z7619,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3559,Z7790,(R u65 Z130 65)⟩,⟨Z1292,(R (R Z5189 u78 78) u120 120),Z1292,Z1292⟩,⟨Z1994,Z6390,Z1994,Z1994⟩,⟨(R Z2809 u23 23),Z7138,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3759,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R Z1410 u92 92),(R (R (R Z5472 u32 32) u86 86) u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),Z6620,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2990,Z7407,Z2990,Z2990⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4214 u32 32) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1570 u78 78) u86 86),(R (R (R Z5775 u32 32) u96 96) u120 120),(R (R Z1570 u78 78) u86 86),(R (R Z1570 u78 78) u86 86)⟩,⟨(R u45 Z2336 45),Z6817,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3171,Z7492,Z3171,Z3171⟩⟩,⟨⟨Z982,(R (R Z5015 u32 32) u96 96),Z982,Z982⟩,⟨Z1858,Z6072,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6963,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3322,(R Z7695 u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z7728,(R u65 Z21 65)⟩,⟨(R u87 Z1082 87),(R Z5070 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1888,Z6182,Z1888,Z1888⟩,⟨Z2662,Z7001,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z213 1),Z3613,Z7833,(R u1 Z213 1)⟩,⟨Z1318,(R (R Z5276 u32 32) u96 96),Z1318,Z1318⟩,⟨Z2048,(R Z6493 u92 92),Z2048,Z2048⟩,⟨Z2852,Z7200,Z2852,Z2852⟩⟩,⟨⟨Z472,Z3821,Z472,Z472⟩,⟨Z1477,(R (R Z5665 u32 32) u96 96),Z1477,Z1477⟩,⟨(R u43 Z2246 43),(R Z6721 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3042 107),Z7441,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4568 u32 32) u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5828 u112 112) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),Z6869,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3202,Z7558,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R Z7752 u92 92),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z5138 u32 32) u78 78) u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1956,(R Z6310 u92 92),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z7024,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z267,Z3674,Z267,Z267⟩,⟨Z1342,(R Z5360 u84 84),Z1342,Z1342⟩,⟨(R u72 Z2079 72),(R Z6540 u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2942,(R Z7251 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z509,Z3858,Z509,Z509⟩,⟨Z1509,(R (R (R Z5713 u32 32) u96 96) u120 120),Z1509,Z1509⟩,⟨(R u45 Z2306 45),Z6762,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,Z7457,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4908 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,Z5972,Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z6902,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3238,Z7599,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z87,Z3517,Z7777,Z87⟩,⟨Z1255,(R Z5162 u78 78),Z1255,Z1255⟩,⟨Z1979,Z6340,Z1979,Z1979⟩,⟨Z2759,Z7076,Z2759,Z2759⟩⟩,⟨⟨(R u72 Z331 72),Z3715,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1368,(R Z5443 u86 86),Z1368,Z1368⟩,⟨Z2196,Z6582,Z2196,Z2196⟩,⟨Z2975,Z7285,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z558 107),Z3881,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1537,(R (R Z5762 u32 32) u96 96),Z1537,Z1537⟩,⟨(R u109 Z2324 109),Z6797,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3121 45),Z7478,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4955 u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u107 Z1828 107),Z6018,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z6941,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3275,Z7625,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3574,Z7795,(R Z162 u8 8)⟩,⟨Z1301,(R (R Z5204 u84 84) u120 120),Z1301,Z1301⟩,⟨Z2000,Z6414,Z2000,Z2000⟩,⟨(R Z2813 u23 23),Z7143,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u72 Z392 72),Z3763,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1416,(R (R Z5588 u32 32) u96 96),Z1416,Z1416⟩,⟨(R u107 Z2229 107),Z6646,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2994,(R Z7413 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4274 u32 32) u84 84) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1585,(R (R (R (R Z5779 u32 32) u96 96) u112 112) u120 120),Z1585,Z1585⟩,⟨(R u109 Z2360 109),(R Z6842 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3181,(R Z7522 u92 92),Z3181,Z3181⟩⟩,⟨⟨Z993,(R (R Z5019 u32 32) u96 96),Z993,Z993⟩,⟨Z1862,Z6086,Z1862,Z1862⟩,⟨(R u113 Z2612 113),Z6968,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,Z7700,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3403,(R Z7733 u92 92),(R u65 Z25 65)⟩,⟨Z1100,(R (R Z5080 u78 78) u84 84),Z1100,Z1100⟩,⟨(R u45 Z1899 45),Z6206,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7005,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3635,Z7841,(R u65 Z227 65)⟩,⟨Z1322,Z5290,Z1322,Z1322⟩,⟨Z2052,Z6498,Z2052,Z2052⟩,⟨(R Z2863 u24 24),(R Z7217 u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z480,Z3826,Z480,Z480⟩,⟨Z1494,(R (R Z5669 u32 32) u96 96),Z1494,Z1494⟩,⟨(R u43 Z2250 43),Z6726,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R Z7445 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4572 u32 32) u96 96) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5838 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),Z6873,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3206,(R Z7578 u92 92),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R Z7759 u92 92),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (R Z5150 u32 32) u78 78) u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1962,Z6315,Z1962,Z1962⟩,⟨(R u113 Z2725 113),Z7029,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z272,Z3682,Z272,Z272⟩,⟨Z1352,(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),Z1352,Z1352⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6550 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2956,Z7257,Z2956,Z2956⟩⟩,⟨⟨(R u43 Z522 43),Z3862,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1515,Z5723,Z1515,Z1515⟩,⟨(R u45 Z2312 45),Z6782,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3092,Z7462,Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4914 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1780,(R Z5990 u92 92),Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6910,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3258,Z7603,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3524,Z7782,(R u1 Z101 1)⟩,⟨Z1275,(R Z5170 u78 78),Z1275,Z1275⟩,⟨Z1986,Z6348,Z1986,Z1986⟩,⟨(R (R Z2782 u86 86) u120 120),Z7086,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u72 Z335 72),Z3721,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1385,(R (R (R Z5464 u32 32) u86 86) u96 96),Z1385,Z1385⟩,⟨Z2203,Z6594,Z2203,Z2203⟩,⟨Z2982,Z7292,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z577 16),Z3885,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1541 u32 32),(R (R Z5766 u32 32) u96 96),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u109 Z2328 109),Z6803,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3139 109),Z7482,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z945,(R (R Z4992 u32 32) u96 96),Z945,Z945⟩,⟨Z1840,Z6044,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z6945,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3291,Z7629,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3582,Z7799,(R u72 Z172 72)⟩,⟨Z1306,(R Z5242 u112 112),Z1306,Z1306⟩,⟨Z2018,Z6422,Z2018,Z2018⟩,⟨Z2830,Z7163,Z2830,Z2830⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨Z1423,(R (R Z5609 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u107 Z2234 107),Z6662,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2998,Z7418,Z2998,Z2998⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4430 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1594 u23 23) u32 32),(R (R (R Z5783 u32 32) u96 96) u120 120),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6847 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3186,(R Z7529 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z1003,(R Z5032 u120 120),Z1003,Z1003⟩,⟨Z1873,Z6098,Z1873,Z1873⟩,⟨Z2628,Z6987,Z2628,Z2628⟩,⟨Z3341,Z7704,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z7713,(R u1 Z5 1)⟩,⟨Z1042,(R Z5052 u120 120),Z1042,Z1042⟩,⟨Z1880,Z6120,Z1880,Z1880⟩,⟨Z2647,(R Z6994 u92 92),Z2647,Z2647⟩⟩,⟨⟨Z182,Z3596,Z7819,Z182⟩,⟨Z1311,(R (R Z5269 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2032,Z6436,Z2032,Z2032⟩,⟨Z2841,Z7191,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1434 u32 32),(R (R Z5614 u32 32) u96 96),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2239 107),Z6694,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3018 43),(R Z7434 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4516 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1613 87),(R (R Z5788 u32 32) u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6852,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3195,Z7535,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,(R Z7738 u92 92),(R u65 Z32 65)⟩,⟨Z1105,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1105,Z1105⟩,⟨(R u109 Z1925 109),Z6230,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),Z7012,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R (R Z5316 u84 84) u86 86),Z1327,Z1327⟩,⟨Z2061,Z6518,Z2061,Z2061⟩,⟨(R u49 Z2898 49),Z7239,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z499,Z3831,Z499,Z499⟩,⟨Z1499,Z5685,Z1499,Z1499⟩,⟨(R u107 Z2272 107),Z6743,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3070,(R Z7450 u92 92),Z3070,Z3070⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4582 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1756,(R Z5869 u120 120),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6883,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3211,(R Z7590 u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R Z7765 u92 92),(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1968,Z6326,Z1968,Z1968⟩,⟨Z2747,Z7035,Z2747,Z2747⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3691,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1357 u92 92),(R (R Z5385 u84 84) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6564 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2965,Z7263,Z2965,Z2965⟩⟩,⟨⟨(R u107 Z545 107),Z3874,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1524,(R (R Z5755 u32 32) u96 96),Z1524,Z1524⟩,⟨(R u109 Z2317 109),Z6787,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3102 u92 92),Z7469,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z905,(R (R Z4927 u32 32) u96 96),Z905,Z905⟩,⟨(R u43 Z1792 43),Z6005,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),Z6933,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3264,Z7613,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3553,Z7787,(R u65 Z125 65)⟩,⟨Z1284,(R Z5182 u78 78),Z1284,Z1284⟩,⟨Z1991,Z6378,Z1991,Z1991⟩,⟨Z2790,(R Z7128 u92 92),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z380 72),Z3739,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1407 u92 92),(R (R (R (R Z5469 u32 32) u86 86) u96 96) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2212 43),Z6612,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2987,Z7403,Z2987,Z2987⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4150 u32 32) u78 78) u96 96),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R Z1567 u86 86) u96 96),(R (R Z5771 u32 32) u96 96),(R (R Z1567 u86 86) u96 96),(R (R Z1567 u86 86) u96 96)⟩,⟨(R u45 Z2333 45),Z6812,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3150 109),Z7487,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z962 u23 23),(R (R Z5012 u32 32) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1852,(R Z6062 u92 92),Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6960,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3319,(R Z7690 u92 92),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7724,(R u1 Z18 1)⟩,⟨(R Z1065 u23 23),(R Z5066 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,Z6160,Z1885,Z1885⟩,⟨Z2652,(R Z6998 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z195 1),Z3602,Z7824,(R u1 Z195 1)⟩,⟨Z1315,(R (R (R Z5273 u32 32) u96 96) u120 120),Z1315,Z1315⟩,⟨Z2044,Z6444,Z2044,Z2044⟩,⟨Z2846,Z7196,Z2846,Z2846⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨Z1467,(R (R Z5653 u32 32) u96 96),Z1467,Z1467⟩,⟨(R u43 Z2243 43),Z6712,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3035 107),Z7438,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z688,(R (R Z4562 u32 32) u96 96),Z688,Z688⟩,⟨Z1617,(R Z5797 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2491 49),Z6857,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3199,Z7552,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R Z7746 u92 92),(R u1 Z37 1)⟩,⟨Z1115,(R Z5130 u78 78),Z1115,Z1115⟩,⟨Z1943,Z6300,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z7021,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z256,Z3665,Z256,Z256⟩,⟨Z1339,(R Z5345 u84 84),Z1339,Z1339⟩,⟨(R Z2073 u8 8),Z6530,(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨(R u113 Z2928 113),Z7247,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3847,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1504,(R (R Z5710 u32 32) u96 96),Z1504,Z1504⟩,⟨(R u45 Z2298 45),Z6755,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3076,Z7454,Z3076,Z3076⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4674 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1771,Z5956,Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6892,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3235,(R Z7596 u92 92),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7772,(R u65 Z69 65)⟩,⟨(R u87 Z1193 87),(R Z5159 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1973,Z6334,Z1973,Z1973⟩,⟨Z2754,Z7071,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z328 72),Z3710,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1361,(R Z5405 u84 84),Z1361,Z1361⟩,⟨Z2177,Z6574,Z2177,Z2177⟩,⟨Z2971,Z7281,Z2971,Z2971⟩⟩,⟨⟨(R u107 Z554 107),Z3878,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1528,(R (R Z5759 u32 32) u96 96),Z1528,Z1528⟩,⟨(R u109 Z2321 109),Z6791,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3108 45),Z7475,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z929,(R Z4943 u84 84),Z929,Z929⟩,⟨(R u107 Z1818 107),Z6012,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z6938,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3269,Z7622,Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z139,Z3564,Z7791,Z139⟩,⟨Z1293,(R Z5190 u78 78),Z1293,Z1293⟩,⟨Z1995,Z6406,Z1995,Z1995⟩,⟨(R Z2810 u23 23),Z7139,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u72 Z386 72),Z3760,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1411 u92 92),(R (R Z5483 u86 86) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2226 107),Z6630,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2991,Z7409,Z2991,Z2991⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4216 u32 32) u96 96),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R Z5776 u32 32) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2337 45),Z6833,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3176,(R Z7512 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5016 u32 32) u96 96) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1859,Z6074,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6965,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3324,(R Z7696 u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7729,(R u65 Z22 65)⟩,⟨(R u87 Z1083 87),(R (R Z5076 u78 78) u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1889,Z6190,Z1889,Z1889⟩,⟨Z2668,Z7002,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3620,Z7835,(R u65 Z221 65)⟩,⟨Z1319,(R Z5281 u120 120),Z1319,Z1319⟩,⟨Z2049,(R Z6494 u92 92),Z2049,Z2049⟩,⟨Z2854,Z7201,Z2854,Z2854⟩⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨Z1489,(R (R Z5666 u32 32) u96 96),Z1489,Z1489⟩,⟨(R u43 Z2247 43),Z6722,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),Z7442,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5830 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),Z6870,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3203,Z7559,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R Z7754 u92 92),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5145 u78 78),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1959,(R Z6312 u92 92),Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z7026,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3675,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1343,(R (R (R Z5363 u32 32) u84 84) u96 96),Z1343,Z1343⟩,⟨(R u72 Z2082 72),(R Z6542 u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2946,(R Z7253 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),Z3859,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1510,(R (R Z5714 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u45 Z2307 45),Z6763,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3083,Z7458,Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4909 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1776,Z5976,Z1776,Z1776⟩,⟨(R u113 Z2520 113),Z6906,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3241,Z7600,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3519,Z7778,(R u1 Z89 1)⟩,⟨Z1257,(R Z5165 u78 78),Z1257,Z1257⟩,⟨Z1981,Z6342,Z1981,Z1981⟩,⟨Z2768,Z7077,Z2768,Z2768⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3716,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1369,(R (R (R Z5444 u32 32) u86 86) u96 96),Z1369,Z1369⟩,⟨Z2199,Z6586,Z2199,Z2199⟩,⟨Z2976,Z7286,Z2976,Z2976⟩⟩,⟨⟨Z559,Z3882,Z559,Z559⟩,⟨Z1538,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1538,Z1538⟩,⟨(R u109 Z2325 109),Z6800,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3125 45),Z7479,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4956 u32 32) u86 86) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1830 107),Z6032,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z6942,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3276,Z7626,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3575,Z7796,(R Z163 u8 8)⟩,⟨Z1302,(R Z5205 u84 84),Z1302,Z1302⟩,⟨Z2006,Z6416,Z2006,Z2006⟩,⟨Z2827,Z7144,Z2827,Z2827⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3765,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1417,Z5590,Z1417,Z1417⟩,⟨(R u107 Z2230 107),Z6654,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2995,Z7414,Z2995,Z2995⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4276 u32 32) u84 84) u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1588,(R (R (R Z5780 u32 32) u96 96) u112 112),Z1588,Z1588⟩,⟨(R u109 Z2361 109),(R Z6843 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3182,(R Z7525 u92 92),Z3182,Z3182⟩⟩,⟨⟨Z997,(R (R Z5020 u32 32) u96 96),Z997,Z997⟩,⟨Z1863,Z6088,Z1863,Z1863⟩,⟨(R u113 Z2616 113),Z6969,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3328,Z7701,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R Z7734 u92 92),(R u65 Z26 65)⟩,⟨Z1101,(R (R (R Z5084 u78 78) u84 84) u120 120),Z1101,Z1101⟩,⟨(R u45 Z1904 45),Z6214,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2678 u84 84),Z7006,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z231 65),Z3637,Z7842,(R u65 Z231 65)⟩,⟨Z1323,(R Z5305 u112 112),Z1323,Z1323⟩,⟨Z2054,Z6499,Z2054,Z2054⟩,⟨(R Z2864 u24 24),Z7218,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z483,Z3827,Z483,Z483⟩,⟨Z1495,(R (R Z5670 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u43 Z2251 43),Z6727,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3053,(R Z7446 u92 92),Z3053,Z3053⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4574 u32 32) u96 96) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1731,(R (R Z5843 u112 112) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6874,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3207,Z7584,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R Z7761 u92 92),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R (R Z5151 u32 32) u78 78) u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1964,Z6316,Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z7030,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3683,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1353,(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6554 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2957,Z7258,Z2957,Z2957⟩⟩,⟨⟨(R u43 Z528 43),Z3863,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1516,Z5730,Z1516,Z1516⟩,⟨(R u109 Z2313 109),(R Z6783 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3095,Z7463,Z3095,Z3095⟩⟩,⟨⟨Z883,(R Z4915 u78 78),Z883,Z883⟩,⟨Z1781,(R Z5992 u92 92),Z1781,Z1781⟩,⟨(R u49 Z2524 49),Z6912,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3260,Z7604,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3525,Z7783,(R u65 Z115 65)⟩,⟨Z1276,(R Z5172 u78 78),Z1276,Z1276⟩,⟨Z1987,Z6350,Z1987,Z1987⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7097 u92 92),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3722,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1398,(R (R (R Z5465 u32 32) u86 86) u96 96),Z1398,Z1398⟩,⟨Z2204,Z6596,Z2204,Z2204⟩,⟨Z2983,Z7398,Z2983,Z2983⟩⟩,⟨⟨Z579,(R (R Z4081 u32 32) u96 96),Z579,Z579⟩,⟨(R Z1542 u32 32),(R (R Z5767 u32 32) u96 96),(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨Z2329,Z6805,Z2329,Z2329⟩,⟨(R u109 Z3141 109),Z7483,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z957 u23 23),Z4993,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1841,Z6046,Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R Z6949 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7631,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3585,Z7803,(R u72 Z174 72)⟩,⟨Z1307,(R Z5243 u120 120),Z1307,Z1307⟩,⟨Z2020,Z6426,Z2020,Z2020⟩,⟨(R u87 Z2831 87),Z7165,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,(R (R Z5610 u32 32) u96 96),Z1427,Z1427⟩,⟨(R u107 Z2235 107),Z6674,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,Z7419,Z2999,Z2999⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4432 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1609 87),(R (R (R Z5784 u32 32) u96 96) u120 120),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6848,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3188,(R Z7530 u92 92),Z3188,Z3188⟩⟩,⟨⟨Z1004,Z5034,Z1004,Z1004⟩,⟨Z1875,Z6100,Z1875,Z1875⟩,⟨Z2633,Z6988,Z2633,Z2633⟩,⟨Z3351,Z7707,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z7716,(R u1 Z7 1)⟩,⟨Z1051,(R Z5061 u78 78),Z1051,Z1051⟩,⟨Z1882,Z6136,Z1882,Z1882⟩,⟨Z2648,(R Z6995 u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u72 Z185 72),Z3598,Z7820,(R u72 Z185 72)⟩,⟨Z1312,(R (R Z5270 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2034,Z6438,Z2034,Z2034⟩,⟨Z2842,(R Z7192 u92 92),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z446 65),Z3810,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1436 u32 32),(R (R Z5615 u32 32) u96 96),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u107 Z2240 107),Z6696,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),Z7435,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4554 u32 32) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1614,(R Z5791 u112 112),Z1614,Z1614⟩,⟨(R u16 Z2455 16),Z6853,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3196,Z7536,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R Z7739 u92 92),(R u65 Z34 65)⟩,⟨Z1112,(R (R Z5123 u78 78) u120 120),Z1112,Z1112⟩,⟨(R u109 Z1930 109),Z6232,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),Z7015,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z244,Z3653,Z244,Z244⟩,⟨Z1328,(R (R (R (R Z5317 u32 32) u84 84) u86 86) u96 96),Z1328,Z1328⟩,⟨Z2063,Z6520,Z2063,Z2063⟩,⟨(R u49 Z2902 49),Z7243,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z500,Z3842,Z500,Z500⟩,⟨Z1500,Z5705,Z1500,Z1500⟩,⟨(R u107 Z2276 107),Z6749,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3073,(R Z7451 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4584 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1768,(R Z5870 u120 120),Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6886,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3220,(R Z7592 u92 92),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R Z7768 u92 92),(R u65 Z66 65)⟩,⟨(R u87 Z1187 87),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1969,Z6328,Z1969,Z1969⟩,⟨Z2748,Z7036,Z2748,Z2748⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3696,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1358,(R (R Z5386 u84 84) u120 120),Z1358,Z1358⟩,⟨Z2155,(R Z6566 u92 92),Z2155,Z2155⟩,⟨Z2966,Z7264,Z2966,Z2966⟩⟩,⟨⟨(R u107 Z547 107),Z3875,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1525,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1525,Z1525⟩,⟨(R u109 Z2318 109),Z6788,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3103 u92 92),Z7470,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z906,Z4929,Z906,Z906⟩,⟨(R u43 Z1802 43),Z6006,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2529 49),Z6935,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3265,Z7617,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,Z7788,(R u65 Z126 65)⟩,⟨Z1286,(R (R (R Z5183 u78 78) u112 112) u120 120),Z1286,Z1286⟩,⟨Z1992,Z6384,Z1992,Z1992⟩,⟨Z2795,(R Z7132 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3756,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R Z1408 u92 92),(R (R (R Z5470 u32 32) u86 86) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2213 43),Z6614,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2988,Z7405,Z2988,Z2988⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4152 u32 32) u78 78) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5773 u32 32) u96 96),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2334 45),Z6813,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3151 109),Z7488,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z5013 u32 32) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,Z6066,Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R Z6961 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3320,(R Z7692 u92 92),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7725,(R u65 Z19 65)⟩,⟨Z1067,(R Z5067 u78 78),Z1067,Z1067⟩,⟨Z1886,Z6174,Z1886,Z1886⟩,⟨Z2653,(R Z6999 u92 92),Z2653,Z2653⟩⟩,⟨⟨(R u1 Z200 1),Z3608,Z7826,(R u1 Z200 1)⟩,⟨Z1316,(R (R Z5274 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2046,Z6446,Z2046,Z2046⟩,⟨Z2848,Z7197,Z2848,Z2848⟩⟩,⟨⟨Z466,Z3818,Z466,Z466⟩,⟨Z1468,(R (R Z5663 u32 32) u96 96),Z1468,Z1468⟩,⟨(R u43 Z2244 43),Z6716,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),Z7439,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z696,(R (R Z4564 u32 32) u96 96),Z696,Z696⟩,⟨(R u87 Z1618 87),(R Z5810 u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2492 49),Z6858,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3200,Z7553,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R Z7747 u92 92),(R u1 Z38 1)⟩,⟨(R Z1117 u24 24),(R Z5132 u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1949,Z6306,Z1949,Z1949⟩,⟨(R u113 Z2712 113),Z7022,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z264,Z3671,Z264,Z264⟩,⟨Z1340,(R Z5351 u84 84),Z1340,Z1340⟩,⟨(R Z2074 u8 8),Z6532,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u113 Z2934 113),(R Z7248 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3848,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1506,(R (R Z5711 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u45 Z2299 45),Z6758,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3077,Z7455,Z3077,Z3077⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4694 u112 112) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1772,Z5962,Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6896,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3236,Z7597,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,Z7775,(R u65 Z70 65)⟩,⟨(R u87 Z1200 87),(R (R Z5160 u78 78) u112 112),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1975,Z6336,Z1975,Z1975⟩,⟨Z2755,(R Z7072 u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3712,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1362,(R (R (R Z5433 u32 32) u86 86) u96 96),Z1362,Z1362⟩,⟨Z2178,Z6578,Z2178,Z2178⟩,⟨Z2972,Z7282,Z2972,Z2972⟩⟩,⟨⟨(R u107 Z556 107),Z3879,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1529,(R (R Z5760 u32 32) u96 96),Z1529,Z1529⟩,⟨(R u109 Z2322 109),Z6792,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3115 45),Z7476,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z4944 u84 84),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u107 Z1819 107),Z6014,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z6939,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3270,Z7623,Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z7792,Z141⟩,⟨Z1296,(R (R (R Z5198 u32 32) u84 84) u96 96),Z1296,Z1296⟩,⟨Z1996,(R Z6410 u92 92),Z1996,Z1996⟩,⟨(R Z2811 u23 23),Z7140,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3761,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1412,(R (R Z5494 u86 86) u112 112),Z1412,Z1412⟩,⟨(R u107 Z2227 107),Z6634,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2992,Z7410,Z2992,Z2992⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4218,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1572,(R (R Z5777 u32 32) u96 96),Z1572,Z1572⟩,⟨(R u45 Z2338 45),Z6837,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3179,Z7517,Z3179,Z3179⟩⟩,⟨⟨Z991,(R (R (R Z5017 u32 32) u96 96) u120 120),Z991,Z991⟩,⟨Z1860,Z6078,Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6966,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3325,Z7697,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3388,Z7730,(R u65 Z23 65)⟩,⟨(R u87 Z1084 87),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1890,(R Z6194 u92 92),Z1890,Z1890⟩,⟨(R Z2675 u120 120),Z7003,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3632,Z7836,(R u65 Z225 65)⟩,⟨Z1320,Z5282,Z1320,Z1320⟩,⟨Z2050,(R Z6496 u92 92),Z2050,Z2050⟩,⟨Z2857,Z7206,Z2857,Z2857⟩⟩,⟨⟨Z477,Z3824,Z477,Z477⟩,⟨Z1490,(R (R (R Z5667 u32 32) u96 96) u112 112),Z1490,Z1490⟩,⟨(R u43 Z2248 43),Z6724,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),Z7443,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z750,(R (R (R Z4570 u32 32) u96 96) u112 112),Z750,Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5833 u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),Z6871,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3204,Z7560,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R Z7755 u92 92),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R (R Z5148 u32 32) u78 78) u96 96),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1960,Z6313,Z1960,Z1960⟩,⟨(R u113 Z2719 113),Z7027,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3677,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1350,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1350,Z1350⟩,⟨(R u72 Z2088 72),(R Z6546 u92 92),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2947,(R Z7255 u92 92),Z2947,Z2947⟩⟩,⟨⟨(R Z511 u78 78),Z3860,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1513,(R (R Z5715 u32 32) u96 96),Z1513,Z1513⟩,⟨(R u45 Z2309 45),Z6779,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3089,Z7459,Z3089,Z3089⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1778,Z5978,Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R Z6907 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3246,Z7601,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3521,Z7779,(R u1 Z91 1)⟩,⟨Z1267,(R Z5166 u78 78),Z1267,Z1267⟩,⟨Z1982,Z6344,Z1982,Z1982⟩,⟨Z2777,Z7078,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z333 72),Z3718,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1371,(R (R (R Z5454 u32 32) u86 86) u96 96),Z1371,Z1371⟩,⟨Z2201,Z6588,Z2201,Z2201⟩,⟨Z2978,Z7288,Z2978,Z2978⟩⟩,⟨⟨Z565,Z3883,Z565,Z565⟩,⟨Z1539,(R (R (R Z5764 u32 32) u96 96) u120 120),Z1539,Z1539⟩,⟨(R u109 Z2326 109),Z6801,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),Z7480,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z4981 u32 32) u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1833,Z6034,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z6943,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3278,Z7627,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3578,Z7797,(R Z164 u8 8)⟩,⟨Z1304,(R (R (R Z5212 u32 32) u86 86) u96 96),Z1304,Z1304⟩,⟨Z2012,Z6418,Z2012,Z2012⟩,⟨(R u87 Z2828 87),Z7153,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3767,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1421,(R (R Z5598 u32 32) u96 96),Z1421,Z1421⟩,⟨(R u107 Z2232 107),Z6658,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2996,Z7415,Z2996,Z2996⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4330 u32 32) u86 86) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1591,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1591,Z1591⟩,⟨(R u109 Z2363 109),(R Z6844 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3184,(R Z7526 u92 92),Z3184,Z3184⟩⟩,⟨⟨Z998,Z5021,Z998,Z998⟩,⟨Z1866,Z6090,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z6970,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3333,Z7702,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3415,(R Z7735 u92 92),(R u65 Z28 65)⟩,⟨Z1102,(R (R (R (R Z5092 u32 32) u78 78) u86 86) u96 96),Z1102,Z1102⟩,⟨Z1913,Z6218,Z1913,Z1913⟩,⟨(R (R Z2679 u84 84) u120 120),Z7007,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,Z7845,(R u65 Z232 65)⟩,⟨Z1324,(R Z5307 u120 120),Z1324,Z1324⟩,⟨Z2055,Z6500,Z2055,Z2055⟩,⟨(R Z2865 u24 24),Z7222,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z485,Z3828,Z485,Z485⟩,⟨Z1496,(R (R Z5671 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u43 Z2252 43),Z6730,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3063,(R Z7447 u92 92),Z3063,Z3063⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4576 u32 32) u96 96) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1742,(R Z5856 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2509 113),Z6875,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3208,Z7586,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3493,(R Z7762 u92 92),(R u65 Z62 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1965,Z6318,Z1965,Z1965⟩,⟨Z2731,Z7031,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z286 72),Z3684,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1354 u92 92),(R (R (R Z5379 u32 32) u84 84) u96 96),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6556 u92 92),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2958,Z7259,Z2958,Z2958⟩⟩,⟨⟨(R u43 Z531 43),Z3866,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1517,Z5741,Z1517,Z1517⟩,⟨(R u109 Z2314 109),Z6784,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3099,Z7464,Z3099,Z3099⟩⟩,⟨⟨Z894,(R (R Z4916 u78 78) u112 112),Z894,Z894⟩,⟨Z1782,Z5994,Z1782,Z1782⟩,⟨(R u49 Z2525 49),Z6915,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3261,Z7607,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,Z7784,(R u65 Z116 65)⟩,⟨Z1278,(R (R Z5173 u78 78) u112 112),Z1278,Z1278⟩,⟨Z1988,(R Z6364 u92 92),Z1988,Z1988⟩,⟨(R (R Z2784 u86 86) u120 120),Z7098,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z341,Z3733,Z341,Z341⟩,⟨Z1399,(R (R (R Z5466 u32 32) u86 86) u96 96),Z1399,Z1399⟩,⟨Z2205,Z6597,Z2205,Z2205⟩,⟨Z2984,Z7400,Z2984,Z2984⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4082 u32 32) u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1545 u32 32),(R (R Z5768 u32 32) u96 96),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u45 Z2330 45),(R Z6808 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),Z7484,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z958 u23 23),Z4994,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1849,Z6050,Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z6950,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7632,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z176,Z3589,Z7810,Z176⟩,⟨Z1308,(R (R Z5248 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2021,Z6428,Z2021,Z2021⟩,⟨(R u87 Z2832 87),Z7166,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z429,Z3793,Z429,Z429⟩,⟨Z1428,(R (R Z5611 u32 32) u96 96),Z1428,Z1428⟩,⟨(R u107 Z2236 107),Z6676,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),Z7420,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4474 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1610,(R (R (R Z5785 u32 32) u96 96) u120 120),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6849,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3189,Z7532,Z3189,Z3189⟩⟩,⟨⟨Z1005,Z5036,Z1005,Z1005⟩,⟨Z1876,Z6110,Z1876,Z1876⟩,⟨Z2639,Z6990,Z2639,Z2639⟩,⟨Z3352,Z7708,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7721,(R u1 Z8 1)⟩,⟨(R Z1063 u23 23),(R (R (R Z5063 u32 32) u78 78) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1883,Z6154,Z1883,Z1883⟩,⟨Z2650,(R Z6996 u92 92),Z2650,Z2650⟩⟩,⟨⟨(R Z191 u84 84),Z3599,Z7822,(R Z191 u84 84)⟩,⟨Z1313,(R (R Z5271 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2038,Z6440,Z2038,Z2038⟩,⟨Z2843,Z7193,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z449 65),Z3811,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1439 u32 32),(R (R Z5616 u32 32) u96 96),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u107 Z2241 107),Z6700,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),Z7436,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4556 u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u87 Z1615 87),(R Z5792 u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2456,Z6855,Z2456,Z2456⟩,⟨Z3197,Z7537,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z7740 u92 92),Z35⟩,⟨Z1113,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R u109 Z1931 109),Z6296,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z7016,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z247,Z3654,Z247,Z247⟩,⟨Z1333,(R (R Z5319 u84 84) u86 86),Z1333,Z1333⟩,⟨Z2066,Z6526,Z2066,Z2066⟩,⟨(R u113 Z2921 113),Z7244,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z501,Z3843,Z501,Z501⟩,⟨Z1501,(R (R Z5708 u32 32) u96 96),Z1501,Z1501⟩,⟨(R u107 Z2277 107),Z6751,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3074,(R Z7452 u92 92),Z3074,Z3074⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4586 u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1769,Z5872,Z1769,Z1769⟩,⟨(R u113 Z2514 113),Z6888,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3232,(R Z7593 u92 92),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,Z7770,(R u65 Z67 65)⟩,⟨(R u87 Z1189 87),(R Z5157 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1970,Z6330,Z1970,Z1970⟩,⟨Z2749,Z7044,Z2749,Z2749⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3707,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R Z1359 u92 92),(R Z5387 u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2175,(R Z6568 u92 92),Z2175,Z2175⟩,⟨Z2968,Z7267,Z2968,Z2968⟩⟩,⟨⟨(R u107 Z548 107),Z3876,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1526,(R (R (R Z5757 u32 32) u96 96) u120 120),Z1526,Z1526⟩,⟨(R u109 Z2319 109),Z6789,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3104 u92 92),Z7473,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z907,(R Z4939 u84 84),Z907,Z907⟩,⟨Z1807,Z6007,Z1807,Z1807⟩,⟨(R u49 Z2530 49),(R Z6936 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3266,Z7618,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3557,Z7789,(R u65 Z128 65)⟩,⟨Z1287,(R (R Z5188 u78 78) u120 120),Z1287,Z1287⟩,⟨Z1993,Z6386,Z1993,Z1993⟩,⟨Z2801,(R Z7133 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z383 72),Z3758,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1409 u92 92),(R (R (R Z5471 u32 32) u86 86) u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2222 43),Z6616,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2989,Z7406,Z2989,Z2989⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4154 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z5774 u32 32) u96 96) u112 112),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2335 45),Z6814,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,(R Z7491 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z5014 u32 32) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1856,Z6068,Z1856,Z1856⟩,⟨(R u49 Z2588 49),Z6962,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3321,(R Z7693 u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7726,(R u65 Z20 65)⟩,⟨(R Z1068 u23 23),(R (R Z5069 u78 78) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,Z6178,Z1887,Z1887⟩,⟨Z2654,(R Z7000 u92 92),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z206 1),Z3609,Z7832,(R u1 Z206 1)⟩,⟨Z1317,(R (R Z5275 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2047,Z6448,Z2047,Z2047⟩,⟨Z2851,Z7198,Z2851,Z2851⟩⟩,⟨⟨Z471,Z3820,Z471,Z471⟩,⟨Z1471,(R (R Z5664 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u43 Z2245 43),Z6718,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3041 107),Z7440,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,(R (R Z4566 u32 32) u96 96),Z724,Z724⟩,⟨(R Z1621 u96 96),(R Z5818 u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2495 49),Z6863,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3201,Z7557,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R Z7750 u92 92),(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),(R (R Z5133 u78 78) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1955,Z6308,Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z7023,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z265,Z3672,Z265,Z265⟩,⟨Z1341,(R (R (R Z5353 u32 32) u84 84) u96 96),Z1341,Z1341⟩,⟨Z2076,(R Z6534 u92 92),Z2076,Z2076⟩,⟨(R u113 Z2937 113),(R Z7250 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3854,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1507,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1507,Z1507⟩,⟨(R u45 Z2300 45),Z6760,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3078,Z7456,Z3078,Z3078⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4906 u78 78) u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,Z5970,Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6897,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3237,Z7598,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7776,(R u65 Z71 65)⟩,⟨Z1254,(R (R Z5161 u78 78) u120 120),Z1254,Z1254⟩,⟨Z1976,Z6338,Z1976,Z1976⟩,⟨Z2757,Z7073,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z330 72),Z3713,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1365,(R Z5435 u86 86),Z1365,Z1365⟩,⟨Z2180,Z6580,Z2180,Z2180⟩,⟨Z2973,Z7284,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z557 107),Z3880,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1536,(R (R Z5761 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u109 Z2323 109),(R Z6796 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3119 45),Z7477,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4946 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u107 Z1827 107),Z6016,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z6940,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3272,Z7624,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z161,Z3572,Z7793,Z161⟩,⟨Z1299,(R Z5199 u84 84),Z1299,Z1299⟩,⟨Z1997,(R Z6412 u92 92),Z1997,Z1997⟩,⟨(R Z2812 u23 23),Z7141,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3762,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1415,(R (R (R Z5499 u86 86) u112 112) u120 120),Z1415,Z1415⟩,⟨(R u107 Z2228 107),Z6638,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2993,Z7412,Z2993,Z2993⟩⟩,⟨⟨Z618,(R Z4263 u84 84),Z618,Z618⟩,⟨Z1584,(R (R Z5778 u32 32) u96 96),Z1584,Z1584⟩,⟨(R u45 Z2339 45),(R Z6839 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3180,Z7520,Z3180,Z3180⟩⟩,⟨⟨Z992,(R (R Z5018 u32 32) u96 96),Z992,Z992⟩,⟨Z1861,Z6082,Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6967,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3326,Z7699,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3390,Z7732,(R u65 Z24 65)⟩,⟨(R Z1093 u86 86),(R (R Z5079 u78 78) u84 84),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u45 Z1892 45),Z6198,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2676 u84 84) u120 120),Z7004,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3633,Z7839,(R u65 Z226 65)⟩,⟨Z1321,(R Z5288 u120 120),Z1321,Z1321⟩,⟨Z2051,Z6497,Z2051,Z2051⟩,⟨Z2861,Z7210,Z2861,Z2861⟩⟩,⟨⟨Z478,Z3825,Z478,Z478⟩,⟨Z1493,(R (R (R Z5668 u32 32) u96 96) u120 120),Z1493,Z1493⟩,⟨(R u43 Z2249 43),Z6725,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3047,(R Z7444 u92 92),Z3047,Z3047⟩⟩,⟨⟨Z762,(R (R (R Z4571 u32 32) u96 96) u112 112),Z762,Z762⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5834 u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),Z6872,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3205,Z7563,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z7757 u92 92),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R (R Z5149 u32 32) u78 78) u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1961,Z6314,Z1961,Z1961⟩,⟨(R u113 Z2720 113),Z7028,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3680,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1351,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1351,Z1351⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z6549 u92 92),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2950,(R Z7256 u92 92),Z2950,Z2950⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨Z1514,(R (R Z5716 u32 32) u96 96),Z1514,Z1514⟩,⟨(R u45 Z2310 45),Z6780,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3090,Z7460,Z3090,Z3090⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1779,Z5986,Z1779,Z1779⟩,⟨Z2522,Z6908,Z2522,Z2522⟩,⟨Z3252,Z7602,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3522,Z7781,(R u1 Z100 1)⟩,⟨Z1270,(R (R Z5168 u78 78) u120 120),Z1270,Z1270⟩,⟨Z1985,Z6346,Z1985,Z1985⟩,⟨(R Z2781 u120 120),Z7081,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3719,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1383,(R Z5461 u86 86),Z1383,Z1383⟩,⟨Z2202,Z6592,Z2202,Z2202⟩,⟨Z2979,Z7289,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z576 16),Z3884,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1540 u32 32),(R (R Z5765 u32 32) u96 96),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2327 109),Z6802,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),Z7481,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z936,(R Z4986 u112 112),Z936,Z936⟩,⟨Z1837,Z6042,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z6944,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3281,Z7628,Z3281,Z3281⟩⟩⟩,⟨⟨⟨Z165,Z3581,Z7798,Z165⟩,⟨Z1305,(R (R Z5237 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2017,Z6420,Z2017,Z2017⟩,⟨(R u87 Z2829 87),Z7158,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3769,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1422,(R (R Z5608 u32 32) u96 96),Z1422,Z1422⟩,⟨(R u107 Z2233 107),Z6660,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,Z7417,Z2997,Z2997⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4332 u32 32) u86 86) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1593 u23 23) u32 32),(R (R (R Z5782 u32 32) u96 96) u112 112),(R (R Z1593 u23 23) u32 32),(R (R Z1593 u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6846 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3185,(R Z7527 u92 92),Z3185,Z3185⟩⟩,⟨⟨Z999,(R Z5031 u112 112),Z999,Z999⟩,⟨Z1869,Z6094,Z1869,Z1869⟩,⟨Z2626,(R Z6982 u92 92),Z2626,Z2626⟩,⟨Z3337,Z7703,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3417,(R Z7736 u92 92),(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5094 u78 78) u86 86),Z1103,Z1103⟩,⟨(R u109 Z1918 109),Z6222,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2680 u84 84) u120 120),Z7008,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,Z7851,(R u65 Z233 65)⟩,⟨Z1325,(R Z5308 u120 120),Z1325,Z1325⟩,⟨Z2057,Z6506,Z2057,Z2057⟩,⟨(R Z2866 u24 24),Z7226,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z488,Z3829,Z488,Z488⟩,⟨Z1497,Z5672,Z1497,Z1497⟩,⟨(R u107 Z2270 107),Z6739,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3065,(R Z7448 u92 92),Z3065,Z3065⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4578 u32 32) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1754,(R (R Z5864 u112 112) u120 120),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6877,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3209,Z7587,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3495,(R Z7763 u92 92),(R u65 Z63 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1966,Z6320,Z1966,Z1966⟩,⟨Z2734,Z7032,Z2734,Z2734⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3686,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1355 u92 92),(R (R (R Z5380 u32 32) u84 84) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6560 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2959,Z7260,Z2959,Z2959⟩⟩,⟨⟨(R u43 Z532 43),Z3868,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1518,(R (R Z5753 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u109 Z2315 109),Z6785,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3100 u92 92),Z7466,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z898,(R (R Z4917 u78 78) u120 120),Z898,Z898⟩,⟨Z1784,Z6000,Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z6916,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3262,Z7608,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,Z7785,(R u65 Z117 65)⟩,⟨Z1281,(R (R Z5174 u78 78) u120 120),Z1281,Z1281⟩,⟨Z1989,Z6366,Z1989,Z1989⟩,⟨(R (R Z2786 u86 86) u120 120),Z7103,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z344,Z3735,Z344,Z344⟩,⟨Z1400,(R (R (R Z5467 u32 32) u86 86) u96 96),Z1400,Z1400⟩,⟨Z2206,Z6598,Z2206,Z2206⟩,⟨Z2985,(R Z7401 u92 92),Z2985,Z2985⟩⟩,⟨⟨Z593,(R (R Z4083 u32 32) u96 96),Z593,Z593⟩,⟨Z1552,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1552,Z1552⟩,⟨(R u45 Z2331 45),Z6809,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),Z7485,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z5002 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,Z6052,Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z6953,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7688 u92 92),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3591,Z7814,(R u72 Z178 72)⟩,⟨Z1309,(R (R Z5258 u32 32) u96 96),Z1309,Z1309⟩,⟨Z2023,Z6430,Z2023,Z2023⟩,⟨(R u87 Z2833 87),Z7188,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1429,(R (R (R Z5612 u32 32) u96 96) u112 112),Z1429,Z1429⟩,⟨(R u107 Z2237 107),Z6682,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3009 43),Z7421,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4476 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1611,(R (R Z5786 u32 32) u96 96),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6850,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3191,Z7533,Z3191,Z3191⟩⟩,⟨⟨Z1009,(R Z5043 u120 120),Z1009,Z1009⟩,⟨Z1877,Z6112,Z1877,Z1877⟩,⟨Z2645,Z6991,Z2645,Z2645⟩,⟨Z3353,Z7710,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36399 ok36399)
