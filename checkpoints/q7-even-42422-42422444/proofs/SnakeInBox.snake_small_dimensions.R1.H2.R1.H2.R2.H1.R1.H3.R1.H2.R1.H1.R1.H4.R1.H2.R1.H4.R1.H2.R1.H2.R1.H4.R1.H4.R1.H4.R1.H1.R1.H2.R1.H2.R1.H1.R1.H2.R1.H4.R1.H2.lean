import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s27327 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886979388424203) (lf 90117) (lf 90117)) (node (lf 12550758563) (lf 8265096207105371308084) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461298487312) (lf 9372026973210245202010) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 8781505944386189901844) (lf 2023635) (lf 2023635))) (node (node (lf 112160656171140) (lf 112160655638556) (lf 112160656171140) (lf 112160656171140)) (node (lf 3557072917) (lf 125356808634426) (lf 3557072917) (lf 3557072917)) (node (lf 48934106603593) (lf 5682227753418909384712) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7453277323980437848090) (lf 3178765) (lf 3178765))) (node (node (lf 10805747849) (lf 14631108698) (lf 10805747849) (lf 10805747849)) (node (lf 4765294659) (lf 131956025983066) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 8191237149027105013768) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506491) (lf 8191327236412815376420) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 954857684640268332) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 8486457149184428113996) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 8191102043237306908684) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424613) (lf 8781532989073698357310) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 16107044871) (lf 1597603) (lf 1597603)) (node (lf 11611234469) (lf 8412724202890844700724) (lf 11611234469) (lf 11611234469)) (node (lf 6107586627) (lf 9371999958209550696550) (lf 6107586627) (lf 6107586627)) (node (lf 2089207) (lf 7453223278585886048278) (lf 2089207) (lf 2089207))) (node (node (lf 5435957257) (lf 9371909845535072895004) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 7896161328929044070458) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 7305586267904576503816) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 8191291202118238208026) (lf 3277079) (lf 3277079))) (node (node (lf 85232590831888008332066826) (lf 1008918477992099916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 5903624713299868942348) (lf 15369789635) (lf 15369789635)) (node (lf 3293511) (lf 7674755353052736733222) (lf 3293511) (lf 3293511))) (node (node (lf 125905424130211) (lf 8412679162496524402732) (lf 125905424130211) (lf 125905424130211)) (node (lf 129207314768067) (lf 8855491109851092566092) (lf 129207314768067) (lf 129207314768067)) (node (lf 7584194605) (lf 7969849200743446724620) (lf 7584194605) (lf 7584194605)) (node (lf 3285391) (lf 7674737355146901635140) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 1080992560946429963) (lf 13221568645) (lf 13221568645)) (node (lf 1958055) (lf 117659958689846) (lf 1958055) (lf 1958055)) (node (lf 12544308434414017740820) (lf 882793496149786656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007725) (lf 7453376400973216923670) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 1008900885806055468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 13690830920) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 7453205256490795139080) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 7674728328156437577760) (lf 3178789) (lf 3178789))) (node (node (lf 88521223397517) (lf 1080983768611553370) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311429) (lf 1080980466318344264) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 8781325796003048243212) (lf 15369543845) (lf 15369543845)) (node (lf 3342673) (lf 7453376411968333201450) (lf 3342673) (lf 3342673))) (node (node (lf 56628540137507) (lf 8855491092258906521644) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713566560397) (lf 8855464092651374805076) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 8781623033578455236620) (lf 140203907735787) (lf 140203907735787)) (node (lf 3449251) (lf 8191327257303536304202) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989884648439812) (lf 8043555121041219354652) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3959873587) (lf 8486457137089800208438) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 882809988421550142) (lf 52232641372183) (lf 52232641372183)) (node (lf 1148553160883421374) (lf 7674566195271317061658) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1237015) (lf 1035927981128466486) (lf 1237015) (lf 1237015)) (node (lf 1417373) (lf 123159530176596) (lf 1417373) (lf 1417373)) (node (lf 123710025195735) (lf 7453250292487068925960) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522861) (lf 7231979450987862016036) (lf 3522861) (lf 3522861))) (node (node (lf 4228112407) (lf 8855247897879028072492) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1035951066443415624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 6493974566855176880140) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 7453376415266868084784) (lf 3391835) (lf 3391835))) (node (node (lf 11879653543) (lf 954862082686779444) (lf 11879653543) (lf 11879653543)) (node (lf 7449862223) (lf 9371954913417183887446) (lf 7449862223) (lf 7449862223)) (node (lf 1657386792527724592) (lf 7453205263087864905748) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 13690830859) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 8855392017465150701620) (lf 1417261) (lf 1417261)) (node (lf 15034097868) (lf 9371972933313251541088) (lf 15034097868) (lf 15034097868)) (node (lf 1728691) (lf 7969885233938512265236) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 123155772080156) (lf 139275) (lf 139275)) (node (lf 99517816152213) (lf 918836583665827898) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549287205854937160) (lf 6493884492663606050824) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3162383) (lf 7453340374375221149722) (lf 3162383) (lf 3162383))) (node (node (lf 87970997764232) (lf 15704850538) (lf 87970997764232) (lf 87970997764232)) (node (lf 6644359235) (lf 128657893703776) (lf 6644359235) (lf 6644359235)) (node (lf 123709958062288) (lf 7969885227341442498568) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244351) (lf 7305766428382346068006) (lf 3244351) (lf 3244351))) (node (node (lf 12013887651) (lf 1035922479140896812) (lf 12013887651) (lf 12013887651)) (node (lf 12101460469257547055112) (lf 8855401037858544992332) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 129207851638955) (lf 7453250294686092181516) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359079) (lf 8191246185913173721150) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409359877) (lf 116553870278663) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 9371954894725486215220) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 909801899371872264) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 8191102048734865047574) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 8486511165991677591580) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 8412679170193105797178) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696389844702937114) (lf 8191029983444245594120) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195163) (lf 7453232291282698944544) (lf 3195163) (lf 3195163))) (node (node (lf 120409073868947) (lf 963886879764824148) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 1008918473160097864) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 7969930279830390702118) (lf 3457353) (lf 3457353))) (node (node (lf 99517145063557) (lf 8486484153190006341676) (lf 99517145063557) (lf 99517145063557)) (node (lf 1053962173263995074) (lf 8412679184486756958292) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1957999) (lf 7453376395475658784780) (lf 1957999) (lf 1957999)) (node (lf 3408241) (lf 7969930296323065118788) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074183301) (lf 810740302372831260) (lf 11074183301) (lf 11074183301)) (node (lf 167129056116752) (lf 126456051843126) (lf 167129056116752) (lf 167129056116752)) (node (lf 119311307415701) (lf 891802894427799588) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 8781541974282720559126) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182981046450943836164) (lf 12080971828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819325099) (lf 15033172040) (lf 12819325099) (lf 12819325099)) (node (lf 69825498701911) (lf 7231862342004387381256) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 7969903254934091546656) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 1080987067146436704) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 1026938369496236104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473749) (lf 7969903260431649685546) (lf 3473749) (lf 3473749))) (node (node (lf 10847144912192639614982) (lf 8043618184630142189620) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362968260748) (lf 9371981933915436531796) (lf 114362968260748) (lf 114362968260748)) (node (lf 140203773485287) (lf 6125012668180596998164) (lf 140203773485287) (lf 140203773485287)) (lf 3391869))) (node (node (node (lf 106507) (lf 9371720694350722990108) (lf 106507) (lf 106507)) (node (lf 12148170915) (lf 8412724203990356328502) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 972881980969123902) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 7010510430214329516058) (lf 3227907) (lf 3227907))) (node (node (lf 10256777044239291965446) (lf 102265856262202) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823216705591) (lf 131955623329876) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144037465621479638) (lf 7453277314084833198088) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3309873) (lf 8781505953182282924068) (lf 3309873) (lf 3309873))) (node (node (lf 1297054836638056464) (lf 8043618180232095678508) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14362927298) (lf 1035953265466703944) (lf 14362927298) (lf 14362927298)) (node (lf 9076870067985174806694) (lf 7453205258689818394636) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162463) (lf 7674755358550294872112) (lf 3162463) (lf 3162463))) (node (node (lf 11342749833) (lf 1035926877187407924) (lf 11342749833) (lf 11342749833)) (node (lf 62127843434573) (lf 9371972927815693402198) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124760752) (lf 7453223277486374420500) (lf 132507124760752) (lf 132507124760752)) (lf 139649252048907)))) (node (node (node (node (lf 548883) (lf 14630469643) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 8412679166894570913844) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8855491120846208843872) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 7969930269934786052116) (lf 958517) (lf 958517))) (node (node (lf 647199) (lf 131951865233436) (lf 647199) (lf 647199)) (node (lf 3691405351) (lf 1035930175722291258) (lf 3691405351) (lf 3691405351)) (node (lf 14564384981) (lf 7674476113383164837896) (lf 14564384981) (lf 14564384981)) (node (lf 3293455) (lf 7453367395972985421850) (lf 3293455) (lf 3293455))) (node (node (lf 118757994430600) (lf 116559507521608) (lf 118757994430600) (lf 118757994430600)) (node (lf 14161584323) (lf 128658162139236) (lf 14161584323) (lf 14161584323)) (node (lf 123709555343520) (lf 7969903241739952013320) (lf 123709555343520) (lf 123709555343520)) (node (lf 3547567) (lf 7305793449980110340134) (lf 3547567) (lf 3547567))) (node (node (lf 55528894275619) (lf 7822338316140471222316) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979623499) (lf 8855446073854818779212) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207784521898) (lf 7305703363693911605260) (lf 129207784521898) (lf 129207784521898)) (node (lf 3506535) (lf 8191264200311683235902) (lf 3506535) (lf 3506535)))) (node (node (node (lf 2483134469) (lf 1080976068271767563) (lf 2483134469) (lf 2483134469)) (node (lf 1450155) (lf 9371972909123995729972) (lf 1450155) (lf 1450155)) (node (lf 14698569923) (lf 855760903269236748) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 8191147084731138834454) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 9371972895929856196636) (lf 5570256915) (lf 5570256915)) (node (lf 1107989974220062870) (lf 9371927876426256826426) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066907) (lf 7231817306008113594376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 7674638256163890004000) (lf 3375389) (lf 3375389))) (node (node (lf 119859250946194) (lf 1080980470076670036) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042021381) (lf 1080976068271767624) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 7969786166841337839658) (lf 3244363) (lf 3244363))) (node (node (lf 125906229436549) (lf 8634085127377715462188) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 8265123246295321624660) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856897103) (lf 8781541968785162420236) (lf 62129856897103) (lf 62129856897103)) (node (lf 3506545) (lf 7969903275824812474438) (lf 3506545) (lf 3506545)))) (node (node (node (lf 73735) (lf 92369446305820) (lf 73735) (lf 73735)) (node (lf 11879686313) (lf 954863182198407222) (lf 11879686313) (lf 11879686313)) (node (lf 117112082825364) (lf 909818392448942118) (lf 117112082825364) (lf 117112082825364)) (node (lf 14093884496544365527102) (lf 8191327228716233981974) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117110136283283) (lf 1008905283852566580) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550758555) (lf 16107044936) (lf 12550758555) (lf 12550758555)) (node (lf 69825364451415) (lf 7231871349203642138632) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309863) (lf 7305676355290286866468) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 1053968767917047910) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 1144031961552699464) (lf 1630279) (lf 1630279)) (node (lf 13208400242012120989734) (lf 7453178237092054122508) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408215) (lf 7305766433879904206896) (lf 3408215) (lf 3408215))) (node (node (lf 15503532199) (lf 117659824472116) (lf 15503532199) (lf 15503532199)) (node (lf 5436465223) (lf 8412697199984778100822) (lf 5436465223) (lf 5436465223)) (node (lf 1144046262788374758) (lf 7305604288900155785236) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3506557))) (node (node (node (lf 1155085) (lf 9371756723147742019612) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 8855464076158700388406) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631447) (lf 936857582399258694) (lf 122609976631447) (lf 122609976631447)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 1008908582387449914) (lf 118209782145171) (lf 118209782145171)) (node (lf 1432213954964668446) (lf 125358687682646) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 1843297) (lf 7453340364479616499720) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7453376408669798318116) (lf 3522869) (lf 3522869))) (node (node (lf 15033704604) (lf 117659287601196) (lf 15033704604) (lf 15033704604)) (node (lf 126458200121538) (lf 1053968763756265544) (lf 126458200121538) (lf 126458200121538)) (node (lf 1892521) (lf 6272631652368769122316) (lf 1892521) (lf 1892521)) (node (lf 3375457) (lf 7969930285327948841008) (lf 3375457) (lf 3375457))) (node (node (lf 58827831877675) (lf 7822338320538517733428) (lf 58827831877675) (lf 58827831877675)) (node (lf 53331750395977) (lf 9372026971011221946454) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 6494019607249497178132) (lf 974931) (lf 974931)) (lf 981883680853491723)))) (node (node (node (node (lf 1335429) (lf 15301640203) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 8265123228703135580212) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 9371981942711529554020) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 7453178242589612261398) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 8265096193911231774748) (lf 3288473613) (lf 3288473613)) (node (lf 7986470967) (lf 7822338323837052616762) (lf 7986470967) (lf 7986470967)) (node (lf 15101272277) (lf 7453151213295266594824) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 8191246166121964421146) (lf 3227925) (lf 3227925))) (node (node (lf 50031738724379) (lf 128654135607368) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235342531) (lf 131956831289446) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 8191291192222633558024) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 7453376409769309945894) (lf 3162439) (lf 3162439))) (node (node (lf 10773348923200854310916) (lf 9371864818334892130348) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385788735498) (lf 8855464088253328293964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 7231979437793722482700) (lf 7315742797) (lf 7315742797)) (node (lf 3457387) (lf 8781587032269226901566) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 1053962166686400523) (lf 4630814725) (lf 4630814725)) (node (lf 1400999) (lf 9372026952319524274228) (lf 1400999) (lf 1400999)) (node (lf 46734814781461) (lf 882786899080019988) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 8191210135125922136086) (lf 1040507) (lf 1040507))) (node (node (lf 12013723795) (lf 11544100908) (lf 12013723795) (lf 12013723795)) (node (lf 2555956) (lf 8634103149472806371386) (lf 2555956) (lf 2555956)) (node (lf 122060489244826) (lf 7969687068957837836296) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211553) (lf 7674701306558673305632) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 1035945573314510934) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 1008922871206674504) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604253569890156580) (lf 8781316788803793485836) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408207) (lf 8781505956480817807402) (lf 3408207) (lf 3408207))) (node (node (lf 8412526037914533249156) (lf 8855464070661142249516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124496039062568972) (lf 8486511196778003169364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13503521126143666995278) (lf 8781559983183671934988) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3473779) (lf 8191291226307494019142) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1122313) (lf 1008898685977493532) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 8855355989767643299894) (lf 3691421747) (lf 3691421747)) (node (lf 48934106587159) (lf 909820591069544490) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204243271902) (lf 7010483408616565243930) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14295408773) (lf 1144013272673927220) (lf 14295408773) (lf 14295408773)) (node (lf 1532077) (lf 126457528238156) (lf 1532077) (lf 1532077)) (node (lf 69825364418591) (lf 7969741112153366380552) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244331) (lf 7305703376888051138596) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 1144046258022760560) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 1053962166686400584) (lf 56630687899719) (lf 56630687899719)) (node (lf 16577847527) (lf 8781343810401557757964) (lf 16577847527) (lf 16577847527)) (node (lf 3211609) (lf 7305793455477668479024) (lf 3211609) (lf 3211609))) (node (node (lf 127005875298467) (lf 128654940913716) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 6125039689778361270292) (lf 62129856716849) (lf 62129856716849)) (lf 3408255))) (node (node (node (lf 81000834017446539126980612) (lf 102265050841116) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 12482838586) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 972891876573773904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 7674611231267590848538) (lf 3227913) (lf 3227913))) (node (node (lf 14563860629) (lf 1376328) (lf 14563860629) (lf 14563860629)) (node (lf 17114325179) (lf 139652339056726) (lf 17114325179) (lf 17114325179)) (node (lf 53332287299617) (lf 7305793433487435923464) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359035) (lf 7969903257133114802212) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 128654404042796) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 1144042956669141064) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974441) (lf 7969732107153134878732) (lf 1974441) (lf 1974441)) (node (lf 3490145) (lf 7453367415764194721854) (lf 3490145) (lf 3490145))) (node (node (lf 90068884532266470469812234) (lf 8855355988668131672116) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750363153) (lf 8855464095949909688410) (lf 53331750363153) (lf 53331750363153)) (node (lf 811059) (lf 7453277320681902964756) (lf 811059) (lf 811059)) (lf 12482723851))))) (node (node (node (node (node (lf 155653) (lf 1026922976333217803) (lf 155653) (lf 155653)) (node (lf 15772115115) (lf 8412670159695316156468) (lf 15772115115) (lf 15772115115)) (node (lf 101553901350691461298454544) (lf 8486529217773582450784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 7453367392674450538516) (lf 2023603) (lf 2023603))) (node (node (lf 112161729912964) (lf 116558702215196) (lf 112161729912964) (lf 112161729912964)) (node (lf 11363716796102272647188) (lf 126456320278586) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287348809) (lf 5903588682303826657288) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 8191147086930162090010) (lf 3195149) (lf 3195149))) (node (node (lf 14563942549) (lf 15033761888) (lf 14563942549) (lf 14563942549)) (node (lf 5033730115) (lf 139652607492186) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 8781532959386884407304) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522875) (lf 8781623046772594769956) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 963864884029227052) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 8634031101774372962380) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261609002) (lf 7010528436916257636364) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3457381) (lf 7453376422963449479230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 106663500726404) (lf 16107044875) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119232770189) (lf 8486511179185817124916) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 855758703843328008) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 7305658333195195957270) (lf 2023655) (lf 2023655))) (node (node (lf 3288604689) (lf 8412697168098940895260) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 8265096210403906191418) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 7453160220494521352200) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 8191327230915257237530) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897477251082) (lf 1026932876501614668) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530236715075) (lf 954875276826345544) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 7969903258232626429990) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565667) (lf 8634040091381441675308) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860459299010) (lf 9372026965513663807564) (lf 119860459299010) (lf 119860459299010)) (node (lf 7315693645) (lf 8781505939988143390732) (lf 7315693645) (lf 7315693645)) (node (lf 3309935) (lf 7969885260326791331908) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 1144042956669141003) (lf 10000375941) (lf 10000375941)) (node (lf 1958079) (lf 119858981978166) (lf 1958079) (lf 1958079)) (node (lf 12544308436063486509076) (lf 909815093511405600) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 208915397509228) (lf 7674737329858134196246) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1220629) (lf 1035922483570327596) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 14227767368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 7674566185375712411656) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 7969876233336327274528) (lf 3195173) (lf 3195173))) (node (node (lf 10805813403) (lf 1144034163394855002) (lf 10805813403) (lf 10805813403)) (node (lf 125908377182341) (lf 1144030862041055304) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909249589412) (lf 5903651734897633214476) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375445) (lf 7674737340853250474026) (lf 3375445) (lf 3375445))) (node (node (lf 1324087979878400006) (lf 9371999926323713490988) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 114912724033677) (lf 9371972926716181774420) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194347) (lf 8781650055176219508748) (lf 16175194347) (lf 16175194347)) (node (lf 3187075) (lf 8191327260602071187536) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989885118226438) (lf 8412490002516081475612) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3959840787) (lf 8265105215404137693238) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 909831586185822270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 7453223280784909303834) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 1053942379637981238) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102266662387868) (lf 125358553464916) (lf 102266662387868) (lf 102266662387868)) (node (lf 140202833862875) (lf 7674611221371986198536) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 7305766427282834440228) (lf 3178801) (lf 3178801))) (node (node (lf 6375596055) (lf 100067101294636) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1053965465221333064) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15503777959) (lf 7010483400919983849484) (lf 15503777959) (lf 15503777959)) (node (lf 3440987) (lf 7674737344151785357360) (lf 3440987) (lf 3440987))) (node (node (lf 11342766217) (lf 963869282075738164) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465414) (lf 8486529212276024311894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194321) (lf 7674566191972782178324) (lf 16175194321) (lf 16175194321)) (lf 10469212171)))) (node (node (node (node (lf 286731) (lf 14227767307) (lf 286731) (lf 286731)) (node (lf 26941055131685) (lf 9371900851529957670964) (lf 26941055131685) (lf 26941055131685)) (node (lf 16107839692) (lf 8634112177562782056544) (lf 16107839692) (lf 16107839692)) (node (lf 135255098540210) (lf 7674755343157132083220) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 253969) (lf 125354795368476) (lf 253969) (lf 253969)) (node (lf 12148056213) (lf 954865381221662778) (lf 12148056213) (lf 12148056213)) (node (lf 1549291054346977352) (lf 7231754255613330292744) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3211535) (lf 7674701303260138422298) (lf 3211535) (lf 3211535))) (node (node (lf 118757994446996) (lf 16107503728) (lf 118757994446996) (lf 118757994446996)) (node (lf 97322144410151951708749891) (lf 131956428636256) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709958062240) (lf 8191246156226359771144) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277119) (lf 7453340380972290916390) (lf 3277119) (lf 3277119))) (node (node (lf 15235113123) (lf 1053936877918814252) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039095304) (lf 9371909871923351961676) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 130857656139978) (lf 7674611223571009454092) (lf 130857656139978) (lf 130857656139978)) (node (lf 3408231) (lf 8781541996272953114686) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483101701) (lf 116553870278667) (lf 2483101701) (lf 2483101701)) (node (lf 11879686285) (lf 8486529193584326639668) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 909801899774525448) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 7453250300183650320406) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 8634085118581622439964) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 8855401027962940342330) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696388194831515674) (lf 8781325793804024987656) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244315) (lf 7010528447911373914144) (lf 3244315) (lf 3244315))) (node (node (lf 102265051635858) (lf 981901278274338900) (lf 102265051635858) (lf 102265051635858)) (node (lf 55530505183301) (lf 1026932871938015304) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 7010429357724455305228) (lf 15772442819) (lf 15772442819)) (node (lf 3490121) (lf 8191327237512327004198) (lf 3490121) (lf 3490121))) (node (node (lf 125906229469349) (lf 8634058105779951190060) (lf 125906229469349) (lf 125906229469349)) (node (lf 128657491845314) (lf 8486466160781729382484) (lf 128657491845314) (lf 128657491845314)) (node (lf 62129856929895) (lf 7674737324360576057356) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441009) (lf 8191291225207982391364) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221666949) (lf 819747501627588636) (lf 13221666949) (lf 13221666949)) (node (lf 167133284016172) (lf 128655075131446) (lf 167133284016172) (lf 167133284016172)) (node (lf 118761551708356) (lf 909817292534661156) (lf 118761551708356) (lf 118761551708356)) (node (lf 14093884496544902529118) (lf 7969903249436533407766) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182981059645083369476) (lf 98967321378868) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819325083) (lf 15301640264) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001951) (lf 7305649318299359805448) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 8191264183819008819232) (lf 3211559) (lf 3211559))) (node (node (lf 10805813397) (lf 1144037461929738336) (lf 10805813397) (lf 10805813397)) (node (lf 1026937276495052932) (lf 1035945568885194824) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13208400242012121219142) (lf 7010456379322219577356) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490133) (lf 8191264189316566958122) (lf 3490133) (lf 3490133))) (node (node (lf 11342766243) (lf 8855274923874838855732) (lf 11342766243) (lf 11342766243)) (node (lf 112713499443340) (lf 8855491114249139077204) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943847) (lf 6272586620770541846548) (lf 16040943847) (lf 16040943847)) (lf 3416479))) (node (node (node (lf 221195) (lf 8043591149838238384156) (lf 221195) (lf 221195)) (node (lf 12148170899) (lf 8855446061760190873654) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 891820486613844036) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 7453232287984164061210) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 918836589839876154) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216672799) (lf 139652204838996) (lf 69823216672799) (lf 69823216672799)) (node (lf 139653010940122) (lf 7674638242969750470664) (lf 139653010940122) (lf 139653010940122)) (node (lf 3391797) (lf 7305793448880598712356) (lf 3391797) (lf 3391797))) (node (node (lf 10625756950164884652048) (lf 9371783753541599313964) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15436669122) (lf 1053967664244621384) (lf 15436669122) (lf 15436669122)) (node (lf 1892581) (lf 7674566187574735667212) (lf 1892581) (lf 1892581)) (node (lf 3211615) (lf 7969903263730184568880) (lf 3211615) (lf 3211615))) (node (node (lf 11879653513) (lf 1053941275965325364) (lf 11879653513) (lf 11879653513)) (node (lf 53331750412361) (lf 8634112172065223917654) (lf 53331750412361) (lf 53331750412361)) (node (lf 958547) (lf 7674584206371291693076) (lf 958547) (lf 958547)) (lf 11543085067)))) (node (node (node (node (lf 548899) (lf 15033171975) (lf 548899) (lf 548899)) (node (lf 59926403964965) (lf 8634040095779488186420) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839167571) (lf 9372026976508780085344) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8781587009179482718228) (lf 2023543) (lf 2023543))) (node (node (lf 9961593097067841011718) (lf 139648446742556) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 3691405335) (lf 1053944574500208698) (lf 3691405335) (lf 3691405335)) (node (lf 15101272279) (lf 7969624018563054534664) (lf 15101272279) (lf 15101272279)) (node (lf 3326223) (lf 7453376403172240179226) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 117659019165768) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 131956697071716) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 8191264170624869285896) (lf 1859683) (lf 1859683)) (node (lf 3457347) (lf 7453367402570055188518) (lf 3457347) (lf 3457347))) (node (node (lf 55528894341157) (lf 8412634126500250615852) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 9371954907919625748556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 7453277316283856453644) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3359083) (lf 8781560010671462629438) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 963886874261880843) (lf 4630618117) (lf 4630618117)) (node (lf 1450151) (lf 8855473082258443518004) (lf 1450151) (lf 1450151)) (node (lf 14698569875) (lf 882782501033508876) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7305766419586253045782) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 8634112140179386712092) (lf 10134659219) (lf 10134659219)) (node (lf 20938407988) (lf 8412724206189379584058) (lf 20938407988) (lf 20938407988)) (node (lf 122610245001371) (lf 7305604282303086018568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473693) (lf 7231979448788838760480) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 1144030864859971668) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 1144026463994478664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930162520133) (lf 7674512144379207122956) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342667) (lf 7453340383171314171946) (lf 3342667) (lf 3342667))) (node (node (lf 6641602578041397330052) (lf 8855446056262632734764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 8412697198885266473044) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 7674755338759085572108) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359091) (lf 8191264204709729747014) (lf 3359091) (lf 3359091)))) (node (node (node (lf 188423) (lf 918826693429919772) (lf 188423) (lf 188423)) (node (lf 16174686381) (lf 1080963973643829302) (lf 16174686381) (lf 16174686381)) (node (lf 118761551593620) (lf 936839990213214246) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204310388959) (lf 6051252716781923729434) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12147990677) (lf 1026919682362081332) (lf 12147990677) (lf 12147990677)) (node (lf 105015911276699) (lf 17046683720) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938719) (lf 7305658325498614562824) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326247) (lf 7453250307880231714852) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 1080990365681320038) (lf 2214846491) (lf 2214846491)) (node (lf 47833655337027) (lf 1008926169741606984) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040911075) (lf 7674539165976971395084) (lf 16040911075) (lf 16040911075)) (node (lf 3424599) (lf 7453340386469849055280) (lf 3424599) (lf 3424599))) (node (node (lf 127005875314855) (lf 123157382692916) (lf 127005875314855) (lf 127005875314855)) (node (lf 6376005711) (lf 8486484176279750525014) (lf 6376005711) (lf 6376005711)) (node (lf 1974385) (lf 7453178241490100633620) (lf 1974385) (lf 1974385)) (lf 3539325))) (node (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824099) (lf 9371972910223507357750) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 972886379418288198) (lf 118211661586583) (lf 118211661586583)) (node (lf 3482023) (lf 7231889373497756303386) (lf 3482023) (lf 3482023))) (node (node (lf 117659959222418) (lf 1035930180151722042) (lf 117659959222418) (lf 117659959222418)) (node (lf 11732696719070832541726) (lf 126458199326806) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332690018385) (lf 7674701293364533772296) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178809) (lf 7969885242734605287460) (lf 3178809) (lf 3178809))) (node (node (lf 1335331) (lf 123156845821996) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 1080990361923141704) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974501) (lf 7305649320498383061004) (lf 1974501) (lf 1974501)) (node (lf 3408225) (lf 8781623053369664536624) (lf 3408225) (lf 3408225))) (node (node (lf 10994520700901422022666) (lf 8412634130898297126964) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 62127843418185) (lf 8412724223781565628506) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007715) (lf 7453250299084138692628) (lf 1007715) (lf 1007715)) (lf 1053941275965161483)))) (node (node (node (node (lf 1597573) (lf 15435874311) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786292772) (lf 8412697181293080428596) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 8855491123045232099428) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 7969687076654419230742) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 8412670146501176623132) (lf 5435957261) (lf 5435957261)) (node (lf 3691307031) (lf 8412634134196832010298) (lf 3691307031) (lf 3691307031)) (node (lf 15101272277) (lf 5682272789415183171592) (lf 15101272277) (lf 15101272277)) (node (lf 3162391) (lf 7969903251635556663322) (lf 3162391) (lf 3162391))) (node (node (lf 32437673615379) (lf 131952670539848) (lf 32437673615379) (lf 32437673615379)) (node (lf 14161633475) (lf 139653412798566) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 8191327221019652587528) (lf 6913024067) (lf 6913024067)) (node (lf 3211591) (lf 7674737338654227218470) (lf 3211591) (lf 3211591))) (node (node (lf 10773348927598900822020) (lf 8412670155297269645356) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410282221763) (lf 9371972922318135263308) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 7305766414088694906892) (lf 7315742765) (lf 7315742765)) (node (lf 3162479) (lf 8191327250706466537534) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9463472261) (lf 1144034160575987723) (lf 9463472261) (lf 9463472261)) (node (lf 1564843) (lf 8855274924974350483510) (lf 1564843) (lf 1564843)) (node (lf 48933972254741) (lf 765696606900404250) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 7305793441184017317910) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 94569274867756) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8855464078357723643962) (lf 1531963) (lf 1531963)) (node (lf 122060489179290) (lf 8191047997842755108872) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244321) (lf 7969849211738563002400) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 1080981569588297814) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 1026937269984591944) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 6272568601973985820684) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 7305793452179133595690) (lf 3178833) (lf 3178833))) (node (node (lf 8412526040113556504708) (lf 9371972904725949218860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124497688531337228) (lf 8634085149367948017748) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13503584177088541540430) (lf 7969930265536739541004) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3506547) (lf 8191327255104513048646) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1188959098322862084) (lf 1026913084487008284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3959857203) (lf 9371864823832450269238) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 909820591472197674) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204243271870) (lf 7231844337501482516506) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14295670933) (lf 837769597523804214) (lf 14295670933) (lf 14295670933)) (node (lf 1532061) (lf 139651667968076) (lf 1532061) (lf 1532061)) (node (lf 105784551419033653416149022) (lf 8781397851398063046664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 7453277329477995986980) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 7527082324569524437036) (lf 2080595991) (lf 2080595991)) (node (lf 56630151012419) (lf 1080983764853276744) (lf 56630151012419) (lf 56630151012419)) (node (lf 16040911047) (lf 6051252709085342334988) (lf 16040911047) (lf 16040911047)) (node (lf 3277145) (lf 7453367408067613327408) (lf 3277145) (lf 3277145))) (node (node (lf 15503646887) (lf 131953475846196) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 8486511197877514797142) (lf 7449731147) (lf 7449731147)) (node (lf 62129722499121) (lf 7010483405318030360596) (lf 62129722499121) (lf 62129722499121)) (lf 3441023))) (node (node (node (lf 112710479093893) (lf 8855274910680699322396) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557187621) (lf 116560715481146) (lf 3557187621) (lf 3557187621)) (node (lf 9076770979996205891734) (lf 972891876976427088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260681) (lf 7969759136447480545306) (lf 3260681) (lf 3260681))) (node (node (lf 10805764233) (lf 13691584588) (lf 10805764233) (lf 10805764233)) (node (lf 17114325175) (lf 125358956118106) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457315920) (lf 7453367386077380771848) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 8191264186018032074788) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 131952938975276) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453641) (lf 1144046255204073544) (lf 44535120453641) (lf 44535120453641)) (node (lf 131956832239784) (lf 7010510422517748121612) (lf 131956832239784) (lf 131956832239784)) (node (lf 3514795) (lf 7674728344649111994430) (lf 3514795) (lf 3514795))) (node (node (lf 10994736881380117200906) (lf 9371864822732938641460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843385361) (lf 9371972930014716657754) (lf 62127843385361) (lf 62127843385361)) (node (lf 679987) (lf 7674638249566820237332) (lf 679987) (lf 679987)) (lf 102259413696523))))) (node (node (node (node (node (lf 286725) (lf 1080966172666970123) (lf 286725) (lf 286725)) (node (lf 129205167022243) (lf 8486457135990288580660) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353741) (lf 8634103170363527299168) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 7969876226739257507860) (lf 1859795) (lf 1859795))) (node (node (lf 112161730035853) (lf 117658213859356) (lf 112161730035853) (lf 112161730035853)) (node (lf 12148170917) (lf 128655343566906) (lf 12148170917) (lf 12148170917)) (node (lf 53332287332425) (lf 6051162634893771505672) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 7231979445490303877146) (lf 3244301) (lf 3244301))) (node (node (lf 14563844233) (lf 15302197348) (lf 14563844233) (lf 14563844233)) (node (lf 5033746499) (lf 125359358771296) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 7453376393276635529224) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162431) (lf 7453250308979743342630) (lf 3162431) (lf 3162431))) (node (node (lf 12013854883) (lf 1008900880974020652) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 8855392030659290234956) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288167125515646877738) (lf 7231889365801174908940) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 7674737351848366751806) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1089541) (lf 17046683659) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 8634085131775761973300) (lf 11611234445) (lf 11611234445)) (node (lf 14698586323) (lf 882780302010253320) (lf 14698586323) (lf 14698586323)) (node (lf 2023639) (lf 7453232285785140805654) (lf 2023639) (lf 2023639))) (node (node (lf 5436088337) (lf 8634058096983858167836) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 8412670162993851039802) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 7674521149379438624776) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326231) (lf 8781650062872800903194) (lf 3326231) (lf 3326231))) (node (node (lf 85232590957989897410068490) (lf 1053954474265886796) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412128323) (lf 963882476215304264) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772475619) (lf 6124985642184786214924) (lf 15772475619) (lf 15772475619)) (node (lf 3408201) (lf 8191264187117543702566) (lf 3408201) (lf 3408201))) (node (node (lf 125906229436579) (lf 8855401020266358947884) (lf 125906229436579) (lf 125906229436579)) (node (lf 128656552321218) (lf 8043744303011894837332) (lf 128656552321218) (lf 128656552321218)) (node (lf 7315693613) (lf 7453367388276404027404) (lf 7315693613) (lf 7315693613)) (node (lf 3342703) (lf 8191246189211708604484) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074117765) (lf 1144046255204073483) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176731369638) (lf 123157516910646) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 119311307530437) (lf 909815093914058784) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 7969885235038023893014) (lf 2089087) (lf 2089087))) (node (node (lf 46732801187861) (lf 1053936882079842348) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 14362001480) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690034767) (lf 6272631650169745866760) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 7453376406470775062560) (lf 3227941) (lf 3227941))) (node (node (lf 10537361557) (lf 1035951070872649824) (lf 10537361557) (lf 10537361557)) (node (lf 1026937276964839618) (lf 981902372551442504) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892455) (lf 6051225687487578062860) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 7969885246033140170794) (lf 3391829) (lf 3391829))) (node (node (lf 1324114368157466630) (lf 8412535051706494795828) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114362968260804) (lf 8634112170965712289876) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735783) (lf 7453160227091591118868) (lf 140203907735783) (lf 140203907735783)) (node (lf 3219847) (lf 8781623070961850581072) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11342520453) (lf 8486276978811053899804) (lf 11342520453) (lf 11342520453)) (node (lf 12282405043) (lf 8412679167994082541622) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 909831586588475454) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 6272640667264605274138) (lf 3187075) (lf 3187075))) (node (node (lf 10256777031044682629126) (lf 1080963977402253366) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 126458065109076) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 7231916385199915925512) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211569) (lf 7453340379872779288612) (lf 3211569) (lf 3211569))) (node (node (lf 6375858207) (lf 7822239236948668891180) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 1080987063388209224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 7231844329804901122060) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473755) (lf 7969885249331675054128) (lf 3473755) (lf 3473755))) (node (node (lf 97318121808009) (lf 1008905279020531764) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 8634103164865969160278) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 7231862348601457147924) (lf 16175194289) (lf 16175194289)) (lf 1053928081825431563)))) (node (node (node (node (lf 548875) (lf 14362001415) (lf 548875) (lf 548875)) (node (lf 26941055131661) (lf 8043744285419708792884) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429430988) (lf 8855473106447699329120) (lf 131956429430988) (lf 131956429430988)) (node (lf 958565) (lf 7969903248337021779988) (lf 958565) (lf 958565))) (node (node (lf 647185) (lf 126454307012636) (lf 647185) (lf 647185)) (node (lf 99517749035156) (lf 981886979388538938) (lf 99517749035156) (lf 99517749035156)) (node (lf 123709622509781) (lf 7305541231908302716936) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244303) (lf 7969849208440028119066) (lf 3244303) (lf 3244303))) (node (node (lf 118757323341960) (lf 17047027838) (lf 118757323341960) (lf 118757323341960)) (node (lf 13356277955) (lf 139653010145376) (lf 13356277955) (lf 13356277955)) (node (lf 123709957996704) (lf 8781541966586139164680) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309887) (lf 7969849215037097885734) (lf 3309887) (lf 3309887))) (node (node (lf 8338730055520019054755) (lf 1080958476085690412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039078920) (lf 8412724216084984234060) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 130857656139946) (lf 7969759128750899150860) (lf 130857656139946) (lf 130857656139946)) (node (lf 3424615) (lf 7674755366246876266558) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630585349) (lf 139646433034251) (lf 4630585349) (lf 4630585349)) (node (lf 11611185293) (lf 8634103146174271488052) (lf 11611185293) (lf 11611185293)) (node (lf 14430134467) (lf 666609718516678668) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 7305703369191469744150) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111379) (lf 8486529180390187106332) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161174) (lf 9371909862027747311674) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825607806998102042) (lf 5903651732698609958920) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277083) (lf 7453250305681208459296) (lf 3277083) (lf 3277083))) (node (node (lf 119857237680274) (lf 1008922876038611028) (lf 119857237680274) (lf 119857237680274)) (node (lf 55531042054213) (lf 1035940071326974024) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 7231790286609372577804) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 7305703380186586021930) (lf 3162443) (lf 3162443))) (node (node (lf 125905424130181) (lf 8412724198492798189612) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679437) (lf 8634040113371674230868) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 7969885229540465754124) (lf 69826572574827) (lf 69826572574827)) (node (lf 3457393) (lf 8191327254005001420868) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221798021) (lf 837761900137103388) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862660481040) (lf 131953610063926) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 118761551708308) (lf 909817292937314340) (lf 118761551708308) (lf 118761551708308)) (node (lf 14093884496544902529086) (lf 8781559988681230073878) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12147925139) (lf 954862088324022324) (lf 12147925139) (lf 12147925139)) (node (lf 12550824107) (lf 15435874376) (lf 12550824107) (lf 12550824107)) (node (lf 69825498701903) (lf 7453223270889304653832) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 8781559994178788212768) (lf 3227943) (lf 3227943))) (node (node (lf 10805813389) (lf 1053967668405420132) (lf 10805813389) (lf 10805813389)) (node (lf 8412670172895966150788) (lf 1053959967663112264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219110) (lf 7231817308207136849932) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539285) (lf 8781559999676346351658) (lf 3539285) (lf 3539285))) (node (node (lf 100616656707747) (lf 12080185396) (lf 100616656707747) (lf 100616656707747)) (node (lf 114362968211596) (lf 9371999948313946046548) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114718443) (lf 7010456383720266088468) (lf 17114718443) (lf 17114718443)) (lf 3441021))) (node (node (node (lf 352267) (lf 8264952078723155656732) (lf 352267) (lf 352267)) (node (lf 12550856883) (lf 8486529194683838267446) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 936856482887630916) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 7674593216869081333786) (lf 3260675) (lf 3260675))) (node (node (lf 12282159251) (lf 954865386858905658) (lf 12282159251) (lf 12282159251)) (node (lf 1432179320012849182) (lf 119861129461846) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 139653010940118) (lf 7231979435594699227144) (lf 139653010940118) (lf 139653010940118)) (node (lf 3424565) (lf 7453367401470543560740) (lf 3424565) (lf 3424565))) (node (node (lf 1297089471455674384) (lf 11543314476) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 126458200121538) (lf 1080989262411497544) (lf 126458200121538) (lf 126458200121538)) (node (lf 1974503) (lf 8781370831999322030092) (lf 1974503) (lf 1974503)) (node (lf 3277151) (lf 8191264192615101841456) (lf 3277151) (lf 3277151))) (node (node (lf 792726454291169416) (lf 1080962874132201524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62127843434569) (lf 8855473100950141190230) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007735) (lf 8191093040436098662420) (lf 1007735) (lf 1007735)) (lf 1080958476085461003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033171979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 8855401024664405458996) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107603027) (lf 8634112179761805312100) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 8191327227616722354196) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 1026906483658915868) (lf 1140957193) (lf 1140957193)) (node (lf 4228309031) (lf 1080966172667084858) (lf 4228309031) (lf 4228309031)) (node (lf 15101272279) (lf 5682263782215928414216) (lf 15101272279) (lf 15101272279)) (node (lf 3178773) (lf 7674737332057157451802) (lf 3178773) (lf 3178773))) (node (node (lf 32437673631771) (lf 123156577386568) (lf 32437673631771) (lf 32437673631771)) (node (lf 13624729795) (lf 139653278580836) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 8781559980984648679432) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 7674728331454972461094) (lf 3178821) (lf 3178821))) (node (node (lf 55528894275589) (lf 8633995055385167888428) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 8486529206778466173004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194667) (lf 7969786150348663422988) (lf 7584194667) (lf 7584194667)) (node (lf 3391851) (lf 7969930293024530235454) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 1053958868151468043) (lf 2483200005) (lf 2483200005)) (node (lf 1564849) (lf 9371981916323250487348) (lf 1564849) (lf 1564849)) (node (lf 8043744303020015894674) (lf 909804098395127820) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023641) (lf 7453340372176197894166) (lf 2023641) (lf 2023641))) (node (node (lf 10403094675) (lf 9371981903129110954012) (lf 10403094675) (lf 10403094675)) (node (lf 20938407988) (lf 8855446063959214129210) (lf 20938407988) (lf 20938407988)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 7305766425083811184672) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 981902377785966678) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681079912863791333380) (lf 963886874261880904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604257418382426180) (lf 7969660049559096819724) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3457357) (lf 7674701312056231444522) (lf 3457357) (lf 3457357))) (node (node (lf 8412526040113757855906) (lf 8486529189186280128556) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535388872717) (lf 9371927890719907987540) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 7969903243938975268876) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391859) (lf 8781560015069509140550) (lf 3391859) (lf 3391859)))) (node (node (node (lf 319495) (lf 954855490448949276) (lf 319495) (lf 319495)) (node (lf 131953275011240) (lf 8412634131997808754742) (lf 131953275011240) (lf 131953275011240)) (node (lf 1761367) (lf 855777395541000234) (lf 1761367) (lf 1761367)) (node (lf 140204310257855) (lf 6125039693076896153626) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14295474325) (lf 1035926881616838708) (lf 14295474325) (lf 14295474325)) (node (lf 855786745484361882) (lf 116561923440716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 69825364451407) (lf 7453232278088559411208) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162411) (lf 7674611236765148987428) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 1144040760464621670) (lf 2214846487) (lf 2214846487)) (node (lf 56629748359235) (lf 1026940568519524424) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007367) (lf 7969687071156861091852) (lf 15504007367) (lf 15504007367)) (node (lf 3490135) (lf 7969849220534656024624) (lf 3490135) (lf 3490135))) (node (node (lf 12282290339) (lf 125356405981236) (lf 12282290339) (lf 12282290339)) (node (lf 7449747535) (lf 8855419057754612645974) (lf 7449747535) (lf 7449747535)) (node (lf 62129856946257) (lf 7674539170375017906196) (lf 62129856946257) (lf 62129856946257)) (lf 3359103))) (node (node (node (lf 80999653353768227677749252) (lf 8412535038512355262492) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824083) (lf 8855473083357955145782) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 936859781019861066) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 7305676349792728727578) (lf 3178761) (lf 3178761))) (node (node (lf 10805764245) (lf 1053944578661236794) (lf 10805764245) (lf 10805764245)) (node (lf 12819325111) (lf 128657222615126) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 7969849198544423469064) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277113) (lf 8191246171619522560036) (lf 3277113) (lf 3277113))) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 1144040757645852744) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175112361) (lf 7453223273088327909388) (lf 16175112361) (lf 16175112361)) (node (lf 3440993) (lf 8781650074967428808752) (lf 3440993) (lf 3440993))) (node (node (lf 10994736873683535806474) (lf 8486421107193269551156) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62128917192781) (lf 8855446081551400173658) (lf 62128917192781) (lf 62128917192781)) (node (lf 1007699) (lf 7674611227969055965204) (lf 1007699) (lf 1007699)) (lf 1080962874132037643)))) (node (node (node (node (lf 1335443) (lf 15435874315) (lf 1335443) (lf 1335443)) (node (lf 11068532857727317475340) (lf 8634058110177997701172) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151171) (lf 9371999957110039068772) (lf 5839151171) (lf 5839151171)) (node (lf 7986798647) (lf 8191048005539336503318) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 8634040082585348653084) (lf 2214731785) (lf 2214731785)) (node (lf 7986405415) (lf 8855355991966666555450) (lf 7986405415) (lf 7986405415)) (node (lf 1777877) (lf 6272568599774962565128) (lf 1777877) (lf 1777877)) (node (lf 3211543) (lf 8781559990880253329434) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 139649252048968) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 131957099724906) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 5534689831825006821388) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 7969885243834116915238) (lf 3227975) (lf 3227975))) (node (node (lf 95119098552483) (lf 8486457131592242069548) (lf 95119098552483) (lf 95119098552483)) (node (lf 129206375243971) (lf 8634112166567665778764) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584194661) (lf 7453340366678639755276) (lf 7584194661) (lf 7584194661)) (node (lf 3244399) (lf 8781623061066245931070) (lf 3244399) (lf 3244399)))) (node (node (node (lf 10000343173) (lf 1144037459110920203) (lf 10000343173) (lf 10000343173)) (node (lf 1958059) (lf 12214403126) (lf 1958059) (lf 1958059)) (node (lf 12544308436063486623812) (lf 909811794976522266) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007707) (lf 7674728322658879438870) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 954857690277511212) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 9371999934020294885434) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 7231844327605877866504) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 8191210140623480274976) (lf 3277089) (lf 3277089))) (node (node (lf 1279038238836817932) (lf 1144031964371599446) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377247941) (lf 1035944469373550664) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382180388) (lf 7305586270103599759372) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211601) (lf 7453367404769078444074) (lf 3211601) (lf 3211601))) (node (node (lf 8412526040113757855876) (lf 8634112148975479734316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912724082885) (lf 8855446078252865290324) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538450182222) (lf 8191291194421656813580) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3539315) (lf 8781623065464292442182) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9740205138888510980100) (lf 1080956280015552540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187619) (lf 7896161326730020814902) (lf 3557187619) (lf 3557187619)) (node (lf 52232775720983) (lf 909823889604427824) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243140798) (lf 7305631313796454940698) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 117110136283269) (lf 12215189558) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482925) (lf 117661971955796) (lf 1482925) (lf 1482925)) (node (lf 105785658228184424395685918) (lf 6494019600652427411464) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 7674638258362913259556) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 8412526040109193527340) (lf 4228112411) (lf 4228112411)) (node (lf 56630687948871) (lf 1144034160575987784) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911015) (lf 6125039685380314759180) (lf 16040911015) (lf 16040911015)) (node (lf 3342681) (lf 7674728336952530599984) (lf 3342681) (lf 3342681))) (node (node (lf 1035927981128999074) (lf 139650057355316) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 6375989319) (lf 8634085150467459645526) (lf 6375989319) (lf 6375989319)) (node (lf 1657386792662171728) (lf 7231844334202947633172) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3473791))) (node (node (node (lf 112711552835717) (lf 9371783744745506291740) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187605) (lf 117660227125306) (lf 3557187605) (lf 3557187605)) (node (lf 1777753) (lf 1071978764957499486) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 8191120065332397817882) (lf 3293449) (lf 3293449))) (node (node (lf 14563942551) (lf 14228455508) (lf 14563942551) (lf 14563942551)) (node (lf 139650796044470) (lf 126458467762266) (lf 139650796044470) (lf 139650796044470)) (node (lf 1585320401457315872) (lf 7674728314962298044424) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440955) (lf 8781559996377811468324) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 139649520484396) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 8265096220299510841420) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 7453232280287582666764) (lf 1925227) (lf 1925227)) (node (lf 3375461) (lf 7969876249829001691198) (lf 3375461) (lf 3375461))) (node (node (lf 15772000427) (lf 7896161325630509187124) (lf 15772000427) (lf 15772000427)) (node (lf 101553310987325458780586000) (lf 9371981937213971415130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 8781442893991406600212) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 954865381221548043))))) (node (node (node (node (node (lf 548869) (lf 589835) (lf 548869) (lf 548869)) (node (lf 1053944578930204834) (lf 8634031088580233429044) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 131956429430988) (lf 8855464099248444571744) (lf 131956429430988) (lf 131956429430988)) (node (lf 1859763) (lf 7453376399873705295892) (lf 1859763) (lf 1859763))) (node (node (lf 918828892453707908) (lf 119857237147676) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170901) (lf 131953878499386) (lf 12148170901) (lf 12148170901)) (node (lf 1549291054346977364) (lf 6272523563778688778248) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3293453) (lf 7305766421785276301338) (lf 3293453) (lf 3293453))) (node (node (lf 14563942537) (lf 15436415078) (lf 14563942537) (lf 14563942537)) (node (lf 5570617411) (lf 126458870415456) (lf 5570617411) (lf 5570617411)) (node (lf 123709622460577) (lf 7674737322161552801800) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211583) (lf 7453277330577507614758) (lf 3211583) (lf 3211583))) (node (node (lf 15235080355) (lf 1026915279751938092) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039095364) (lf 9371900864724097204300) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411962059) (lf 7305676342096147333132) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539301) (lf 7969885257028256448574) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 112155286896647) (lf 872488965) (lf 872488965)) (node (lf 11879686309) (lf 8855446060660679245876) (lf 11879686309) (lf 11879686309)) (node (lf 14295916739) (lf 891787501265010696) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 7969741119849947774998) (lf 2023607) (lf 2023607))) (node (node (lf 5436219409) (lf 8412724189696705167388) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 8265105217603160948794) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765696389844703002650) (lf 7969669054559328321544) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162395) (lf 7453223284083444187168) (lf 3162395) (lf 3162395))) (node (node (lf 120407060603027) (lf 1080976072030158924) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 981896874993221704) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (node (lf 3424585) (lf 8781559997477323096102) (lf 3424585) (lf 3424585))) (node (node (lf 95119098552453) (lf 8412697176895033917484) (lf 95119098552453) (lf 95119098552453)) (node (lf 128657491853515) (lf 8265105231896812109908) (lf 128657491853515) (lf 128657491853515)) (node (lf 7315497005) (lf 8781532961585907662860) (lf 7315497005) (lf 7315497005)) (node (lf 3375473) (lf 8781541999571487998020) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221601413) (lf 774711505353801756) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 125356540198966) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 882795695173042212) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975227999) (lf 8191246163922941165590) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10182836931262867980292) (lf 1080958479844114476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819325107) (lf 14630469704) (lf 12819325107) (lf 12819325107)) (node (lf 69825498701915) (lf 6493992579054663139336) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 7674737335355692335136) (lf 3309861) (lf 3309861))) (node (node (lf 10537361549) (lf 1053965469382164576) (lf 10537361549) (lf 10537361549)) (node (lf 954875284410613892) (lf 1008923970718318664) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 56631493189671) (lf 6125012663782550487052) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424597) (lf 7674755355251759988778) (lf 3424597) (lf 3424597))) (node (node (lf 1324114369164140550) (lf 8855256909476329340980) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 936861435992506508) (lf 8855473099850629562452) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114734831) (lf 6051225691885624573972) (lf 17114734831) (lf 17114734831)) (lf 3375485))) (node (node (node (lf 11275411588) (lf 8633850931400998748188) (lf 11275411588) (lf 11275411588)) (node (lf 12550840499) (lf 8855401025763917086774) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 936853183950094398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 6494001596149522546714) (lf 3195139) (lf 3195139))) (node (node (lf 10256777044238822162438) (lf 12483625018) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576148511) (lf 128657088397396) (lf 34638576148511) (lf 34638576148511)) (node (lf 123160269373654) (lf 7305703361494888349704) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244337) (lf 7969849213937586257956) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 1144037459110920264) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 7305631306099873546252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 8191246178216592326704) (lf 3490139) (lf 3490139))) (node (node (lf 11879653541) (lf 1026919677798449204) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 8855464093750886432854) (lf 53331750412365) (lf 53331750412365)) (node (lf 16174948529) (lf 7305649324896429572116) (lf 16174948529) (lf 16174948529)) (lf 1376267)))) (node (node (node (node (lf 286739) (lf 14362001419) (lf 286739) (lf 286739)) (node (lf 59926672416811) (lf 8265105214304626065460) (lf 59926672416811) (lf 59926672416811)) (node (lf 16107962577) (lf 9371981940512506298464) (lf 16107962577) (lf 16107962577)) (node (lf 958549) (lf 8781559987581718446100) (lf 958549) (lf 958549))) (node (node (lf 253963) (lf 128653330300956) (lf 253963) (lf 253963)) (node (lf 1499191) (lf 1026922976333332538) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 7453115184498247565320) (lf 14564384981) (lf 14564384981)) (node (lf 3260687) (lf 8191210137324945391642) (lf 3260687) (lf 3260687))) (node (node (lf 118757994446984) (lf 112161460944968) (lf 118757994446984) (lf 118757994446984)) (node (lf 13624713411) (lf 126459138850916) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976446263456) (lf 7674755336560062316552) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 8781505954281794551846) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 1144008871808401452) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 130857655943338) (lf 8191120057635816423436) (lf 130857655943338) (lf 130857655943338)) (node (lf 3457383) (lf 7969903271426765963326) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 1080976068271767559) (lf 1409392645) (lf 1409392645)) (node (lf 792728653582860428) (lf 8855464075059188760628) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 666609718919331852) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 7453277321781414592534) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 8634103132980131954716) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 8634058113476532584506) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245066955) (lf 6272586614173472079880) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 7453277327278972731424) (lf 3293467) (lf 3293467))) (node (node (lf 119859250954395) (lf 1026937274548125780) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042086981) (lf 1053954470104891464) (lf 55531042086981) (lf 55531042086981)) (node (lf 8634112179769926238370) (lf 7305577262904345001996) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195211) (lf 7453277332776530870314) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565637) (lf 8486511174787770613804) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 9371909876321398472788) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574823) (lf 8191246158425383026700) (lf 69826572574823) (lf 69826572574823)) (node (lf 3482023) (lf 8781623064364780814404) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 11275567132) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 167133284016144) (lf 139650191573046) (lf 167133284016144) (lf 167133284016144)) (node (lf 972894631594852500) (lf 909818392046288934) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14093884496544902398014) (lf 7969930271034297679894) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14295408787) (lf 963869287578779700) (lf 14295408787) (lf 14295408787)) (node (lf 12550824091) (lf 15704342600) (lf 12550824091) (lf 12550824091)) (node (lf 52232909938767) (lf 6272640657369000624136) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260711) (lf 7453232293481722200100) (lf 3260711) (lf 3260711))) (node (node (lf 10537312397) (lf 1080989266169692260) (lf 10537312397) (lf 10537312397)) (node (lf 1026937276964839556) (lf 1080981565829988424) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400238163494748198) (lf 7305604284502109274124) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359063) (lf 7969930282029413957674) (lf 3359063) (lf 3359063))) (node (node (lf 12282306727) (lf 116560312827956) (lf 12282306727) (lf 12282306727)) (node (lf 5436465227) (lf 9372026969911710318676) (lf 5436465227) (lf 5436465227)) (node (lf 17114718439) (lf 7231817312605183361044) (lf 17114718439) (lf 17114718439)) (lf 3473789))) (node (node (node (lf 614411) (lf 8486313007608072929308) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 8634103147273783115830) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 936857581996605510) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 8191102050933888303130) (lf 3293443) (lf 3293443))) (node (node (lf 14429905047) (lf 963872586113663034) (lf 14429905047) (lf 14429905047)) (node (lf 1432213954964701214) (lf 123159664394326) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 139652943790294) (lf 7305766411889671651336) (lf 139652943790294) (lf 139652943790294)) (node (lf 3506485) (lf 7969876235535350530084) (lf 3506485) (lf 3506485))) (node (node (lf 15100813469) (lf 116559775957036) (lf 15100813469) (lf 15100813469)) (node (lf 15436792007) (lf 1144039658134208584) (lf 15436792007) (lf 15436792007)) (node (lf 16175128745) (lf 6125057699778824273932) (lf 16175128745) (lf 16175128745)) (node (lf 3318163) (lf 8781560002974881234992) (lf 3318163) (lf 3318163))) (node (node (lf 1400875) (lf 1144013269854912564) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 9371981935014948159574) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 7453232284685629177876) (lf 974947) (lf 974947)) (lf 12080021515)))) (node (node (node (node (lf 1204357) (lf 15301640199) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 9371909858729212428340) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933443) (lf 8855473108646722584676) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 7010456384819777716246) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731789) (lf 1144000075715379228) (lf 2214731789) (lf 2214731789)) (node (lf 4228309015) (lf 1144016568389795898) (lf 4228309015) (lf 4228309015)) (node (lf 1777879) (lf 5903624711100845686792) (lf 1777879) (lf 1777879)) (node (lf 3195157) (lf 7969885237237047148570) (lf 3195157) (lf 3195157))) (node (node (lf 32437539397651) (lf 125355600674888) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161600707) (lf 128658296356966) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 7969930263337716285448) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 7969876236634862157862) (lf 3227973) (lf 3227973))) (node (node (lf 10773132750418740527108) (lf 8855355984270085161004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385855918090) (lf 8634103159368411021388) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742821) (lf 8191147079233580695564) (lf 7315742821) (lf 7315742821)) (node (lf 3441003) (lf 8191291221909447508030) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 1144031961552699403) (lf 4630683653) (lf 4630683653)) (node (lf 1958065) (lf 9371999930721760002100) (lf 1958065) (lf 1958065)) (node (lf 1744981) (lf 909804098797781004) (lf 1744981) (lf 1744981)) (node (lf 2015448) (lf 7969849206241004863510) (lf 2015448) (lf 2015448))) (node (node (lf 10403111059) (lf 9371999917527620468764) (lf 10403111059) (lf 10403111059)) (node (lf 2555958) (lf 8486529196882861523002) (lf 2555958) (lf 2555958)) (node (lf 122060489244874) (lf 7674539163777948139528) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178785) (lf 7453340377673756033056) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 1008923975550238806) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 981901273039798344) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426148) (lf 8191020978444014092300) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490125) (lf 7969849217236121141290) (lf 3490125) (lf 3490125))) (node (node (lf 8412490009117514285188) (lf 8634103141776224976940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124497688531386436) (lf 8412724220483030745172) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826438291535) (lf 8191264172823892541452) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424627) (lf 7969930297422576746566) (lf 3424627) (lf 3424627)))) (node (node (node (lf 581639) (lf 963862689703706652) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 8486421108292781178934) (lf 1466419) (lf 1466419)) (node (lf 52232775721043) (lf 882798993707925546) (lf 52232775721043) (lf 52232775721043)) (node (lf 140203773386943) (lf 6272613645666841002010) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12147925125) (lf 1080962877890625588) (lf 12147925125) (lf 12147925125)) (node (lf 1532085) (lf 125358016593996) (lf 1532085) (lf 1532085)) (node (lf 69825364418639) (lf 7674593206973476683784) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195179) (lf 7969759141945038684196) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 1080992564704575594) (lf 4228128799) (lf 4228128799)) (node (lf 56630151028807) (lf 1035947767908483144) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007335) (lf 8191048000041778364428) (lf 15504007335) (lf 15504007335)) (node (lf 3178841) (lf 8781505959779352690736) (lf 3178841) (lf 3178841))) (node (node (lf 15503515811) (lf 126455917625396) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 9371927891819419615318) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946225) (lf 6051252713483388846100) (lf 62129856946225) (lf 62129856946225)) (lf 3383707))) (node (node (node (lf 81000833945388945089052676) (lf 8855256896282189807644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6863008549520194945170) (lf 9372026953419035902006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116066455) (lf 936859781422514250) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 7453250302382673575962) (lf 3211529) (lf 3211529))) (node (node (lf 10134659209) (lf 1080966176425508922) (lf 10134659209) (lf 10134659209)) (node (lf 140200551866551) (lf 131955757547606) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 8781505937789120135176) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309881) (lf 7674755351953225105444) (lf 3309881) (lf 3309881))) (node (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 1080992560946430024) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876137) (lf 7674584201973245181964) (lf 1876137) (lf 1876137)) (node (lf 3473761) (lf 7305793463174249873470) (lf 3473761) (lf 3473761))) (node (node (lf 10994736881380184383498) (lf 8633995059783214399540) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 62128917192777) (lf 8486529214475047567450) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 8781415872393642328084) (lf 811091) (lf 811091)) (lf 12214255627)))) (node (node (node (node (lf 1597587) (lf 15704342539) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 9371927873127721943092) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151123) (lf 9372026978707803340900) (lf 5839151123) (lf 5839151123)) (node (lf 7986667575) (lf 7453205264187376533526) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 8855401011470265925660) (lf 3288473609) (lf 3288473609)) (node (lf 7986405399) (lf 9371864826031473524794) (lf 7986405399) (lf 7986405399)) (node (lf 1843417) (lf 7231799291609604079624) (lf 1843417) (lf 1843417)) (node (lf 3227927) (lf 7969930273233320935450) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 954875282463555660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 139653681234026) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772459235) (lf 5682263784414951669772) (lf 15772459235) (lf 15772459235)) (node (lf 3260743) (lf 8191246172719034187814) (lf 3260743) (lf 3260743))) (node (node (lf 99517145063587) (lf 9371900847131911159852) (lf 99517145063587) (lf 99517145063587)) (node (lf 129207314784459) (lf 8855473095452583051340) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194637) (lf 7674701295563557027852) (lf 7584194637) (lf 7584194637)) (node (lf 3260783) (lf 8781650082664010203198) (lf 3260783) (lf 3260783)))) (node (node (node (lf 11074084997) (lf 1144039658134208523) (lf 11074084997) (lf 11074084997)) (node (lf 1564839) (lf 116560447045686) (lf 1564839) (lf 1564839)) (node (lf 12544308436063486623764) (lf 909811795379175450) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007675) (lf 7969876227838769135638) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 963864889532268588) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 9372026955618059157562) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 7305631303900850290696) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293473) (lf 7305793446681575456800) (lf 3293473) (lf 3293473))) (node (node (lf 88521223397525) (lf 1008926174573494362) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111747289221) (lf 1053958868151468104) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789605) (lf 7453160222693544607756) (lf 15369789605) (lf 15369789605)) (node (lf 3244369) (lf 7674728333653995716650) (lf 3244369) (lf 3244369))) (node (node (lf 1368103) (lf 8855473077860397006892) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 8634103163766457532500) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090855) (lf 8191327223218675843084) (lf 132507192090855) (lf 132507192090855)) (node (lf 3252619) (lf 8781650087062056714310) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205138888510980100) (lf 1144006674798854172) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557187603) (lf 8265096208204882935862) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 909823890007081008) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203706269886) (lf 7453205266386399789082) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 7822230220957683957892) (lf 963870387090407478) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482909) (lf 119860995244116) (lf 1482909) (lf 1482909)) (node (lf 105785658223678075989245982) (lf 7231889363602151653384) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 7969786163542802956324) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 8633886968994110799916) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1026943867054456904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781959) (lf 6272613637970259607564) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 7969876242132420296752) (lf 3359067) (lf 3359067))) (node (node (lf 11342766245) (lf 918833285130944564) (lf 11342766245) (lf 11342766245)) (node (lf 7449731143) (lf 8855446079352376918102) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792662171696) (lf 7305631310497920057364) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 3506559))) (node (node (node (lf 94568470126724) (lf 10469572636) (lf 94568470126724) (lf 94568470126724)) (node (lf 29140480991253) (lf 123157785346106) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348821) (lf 5460866824533992112136) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 8781415875692177211418) (lf 3326217) (lf 3326217))) (node (node (lf 14563860617) (lf 14362673238) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 128657491050586) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 7969876220142187741192) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473723) (lf 7969930278730879074340) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 918828887084433452) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 8412670172889455689804) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 7969741114352389636108) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 8191237178713918963774) (lf 3391845) (lf 3391845))) (node (node (lf 129204227498147) (lf 8043735278220454035508) (lf 129204227498147) (lf 129204227498147)) (node (lf 101553901283135817486237712) (lf 9371999951612480929882) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 7453340371076686266388) (lf 2023651) (lf 2023651)) (lf 963872580610506763))))))
set_option maxRecDepth 524288 in
private def p27327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x444481850c382ba015415090c28d3f39ac712805302ba3c1415e90d9026641c434f86d8a1b33894057805302ba0af4036811f0d561a7e3df869f2222430a267c4cf22363a22822c09f00b600b47bc80630412020c1e18f8d208a0dec1c28f911f063e3c23490d8a0fb015486c83710cea15143e1907ca1b3016c01690d51ef1411688284f72089434600f836aa10701ac89144cfa1b23c1c7828cd51cd6389488884cea0e301b40fd81f702ee08248418ece899f057483842f389a2133c86882f2a1b3444486c8cb51d02386404f910ea1b301ac0ae9125057a05e40fd86d70f8a1c1c86c51259e5e0574715911d19c1448e09291218d5a07ea88fc4eb09da42de21584bc8d5b42dc3565071813e4364838870d8ede1c3288ec09f2081445602a815d21b24454818511b9e163d4c6788e35013e44660ad91178536410288ac6cd0f7e1c22889d1110976290a888c295052e3892887c16120811cce3878732a21b1f0c353510b85362372884c0ab01c50d3600f834ca20f007c00b834a9fcb00fc7f2504da09a07ea882c0a707a6024a347c68f0125433602a90cca20707ac033510180a2416287fc5d907fd43f60369092a1f71c6433a50f9a17205b287bc30521bd43d6028805b000a070a82ed05d012543ce38d872f8f8a1cba26fc64909bd4196049906501c943c64a989570b6a256284bc063212e05b2876c15d00d643b2877c295206143b605790eb8542424a874c1fb001e047a873c5ab16f1439627884dca1c30f3c028830521c1438e02890e186f60d8202fc05f01251a3639d83fe80bf1a3484a805ea15701440158177215607ea349c6930125437e2bf8398a1bb1a2404941bd837a0712868d0d101251ed63e587b50bf9436e028802b00b5436615e82eca1af425437350d5861a0da2869c09d20830144838876f0da2070c0078005208141c6028867d0d4641c282ed05d038d4346347870b8f421c2a867c093208b41140b650cd815e056c03682bd0542047c86190670d55432e3b786dca193057403590c88e2f1efc38b47238e1e1c8a864c2ed023e1c343b786aea18f1a2c04950c5a12e05a2861c0af01c507ce15e81f2a183106c26184a6a17f01b40f950bd8fb21bee3e586faa177014404e815502d2038c85cd0670d7542de3d086daa16b07d4859c07521631b743b78686a15f158c1b750ad8452420a855c6dd002a1dbc33750a98fb21d863e587608d231a4404950a78eaa1dec3ef47458f961d127fec6d51ffa0922852c1cf0555193e30b84c90c9d428e13082e90585428602a868f0d9e024c2db81c8a09b024c82686d6a13f1f0c36a509d8a0211ea84dc1790a92072284cc7bf0d99425e35d90958f7e19e2846c0552119424e029809320ca03aa848c6e3049d1be63eb86f8a11f1b5c835824ca11b00a402d508b8f8a1a0a815d02b04993f5e2fe86431fae1eca844c64f0fab190c7eb87d4a10f3f4c3be50858a6e40de2fe90370ef9420e022807ea10301b402a817920f207d436590638f8a1b5a82ed0630d9922b602a90788d03054c09b809300ee1a243e1868090cb00ec03f467190ca21bc0c988ac8ccb1b2436886650ce219d4390905ca0ff1a34049505da0ba017a38ec7bf0e3941f63649078a0f71b443b78720a0f305e40e2507780a641d6013809520b141ce05790608cd7014c04f80930d121a34332866b0cea1a7c838c05b0006038a837c03f1fc541b603a82490d0641ae3e286e4a0d341940495061a0c2024a833c7bf0d3d419634f90638f7e1a32830c68f20bf3fd407146e98ce21ba282ec00706c1416e0a487ac8d371f0c34d505980b640a604990290ce9415e3d086aca07b40f4364505582b6038a829c7c30d9141463e286a88e331f0c38c504f81261aa4826c7c50d15412e03680a3208d412602a81c302d21b243e186b6a08f05a40499045a0521ada821c6a10f421b3a820c0e300b640fe34d903d8f8619d281dc6b920731f1434b50378fae1eca81ac6710da140ce3ec87958f961e520dec6d1012619c434841b5836a00640de503182f2070a817c0b7026140b6124902b81261b8c814c7c30d111eb6021807e8ce719cc3d650278082019a812c3e50789123e2e2865a830f123c31b4185830a061c30546eb8f961baa811c61b06b2118a810c6270c6d407e30c864ea03b13ec80dc7450f961dca80cc0d50899405e31c864e8f6f1edc2fe47478f821d1a3afc75f0fae1ac280ac6210cb5404e3a190118fae1d7a807c4630e861d3e3eb874ea01b1c5430546ed8f821bb238ac01d003e14ba199c333002a1c543e18662a0170e7c1e250098c72192c2ee87d50fae1e9a803c60f0902104c21e5005802e007c1a35003862a0e8a800c31507553ffe3648ffd8f861b8a7fdc47509cd3fe63e187049fef0dac31783689feb1e843504ff386d63fc62aa855f0c153fbe273862b09d53fb6306853d0307190c3c087c10f9906060c081830c151da63e187689fd7188431b4fe98a0a103a7f3c6230c6d3f960f280669fc707a40334fdd861e3f727f0c30d06d53f7e28284ea9fbb0ef41d14fdb8c7a0e442cc84a51fb3190c3af8fd78fae1f1a3bfc7cb0efd086e31e85a70436190c36f87af0f9d3f5631e839109553f4e3eb87d49fa3127c31b4fcf817e04b27e6c4270852008a7e5c63d0986106c2524fc989060fc47e3c359070d) (q (ReplayFast.packedGroup 6 0x1efc36246998f7e1a623bdc7c321b9198e3e186628e5b1f0c3cd47118f861cb2381c7110e051bc638886f08dc31c4437047798ef61de23b3c77b0ecd1d563bd87548e971dec3a547378ef61cda395c77b0e551ad63bd86b486171ebc18547998f5e1e623c7c7af0f1d1cd63d787348e531ebc39447838f5e1e0a337c7d70cdd1e4e3eb87928f131f5c3c4470f8e1e1e923aec70f0eb91d0638787408edf1dbc3d146f78ede1bda363c76f0d8d1db63d0876c8eb71e843ad46f58f421bd235ec7a10d79199e3e286668d871f1436146438fa6190a3e3c7d10c851ef63e486428f771f1c32147b98f9e190a3d9c7cd0c8517f63de85fc8e731eec2fe47138f7217f2337c7b30bf90f8e39c83e286171c4c18540158cde0052336c66d002919a633480148ccf199c00a46638cc60052344c09d00a21a22818c2bd02ba0bb27fec05102a6027c01481350d11319602a90308dab02bc02990548533054c14c46c98c7a4302327c6390c9d061e31281868d4f01347f14697862a0da233cc209029a2192049c4cf01263c2c7a98e891e6601ac0bc86971d6e028c33c8ffd1b3919e67a986971d6e028c74481531e6605e4035805518ca318c8358cf1033a37fc02186df0412411403f867902661efc35d8168833b028c0a9817900d6015405681350052423433a87c30cc61a9c36486d5002a067414c506b9ea61a5c75b80a31d12054c799817900d600ec07b8dff026a05a435e87a10db607d4104820b10ca3b94356c2df03d206d40d989090a46164234bcf3302f23a240358f5301ea37fc34b8d9d01320834017813921691a5e74480f51bfe02b4799817900d63d4c02a8c6518c603ec678809f0052423433a86770f861f1433186c90daa1a5c00a9079206207d428d861d05220824105820f1dca011434fc07f02661a0e06484171fad06760909079206207d428d8421057e18741078fd68127133c835819d2276024c3418e6b1aa239dc72f8069041a05e489c468382ba1a0c02a913519c23624756809f004e04dc344d0c500b51a0e0358f0519aa3aa46be82bd013e04dc013820d0d3d024e3568e771b1203d46f981391e0a338404f805502ba01ac014908d0cea19dc33c87c30f8a1efc34486830dce024c03b824f075a174c1f4840b1e8d1ab603686ad1cd632d46a88179013e3ff610686df9ffa07d2356c06d01ea057415e86ad02f244cc0fd46d7993204e464746ad80da35f46f7820d015a04e40fb86ad023d06760ce913a853301ac0568135023d067683584cf053239dc7828ce102ba027c36b8ead0dbe37cc02180b3052a237452581ed033a452284bc4f9070a425a8a4c07f026641242c88173225d06760ce91438b2244be29580228e0b0f0c20546df813e04d4862908c8daf3c1404f805501ea37cc14a908d0cea19e43e187bf0d921b9c0e1824902ea082476980450d17053403f45b38f5e1b7a14cd06b099e44bc14c829522420bbe36487c30de60ada14cccd51cd63aa404f815d057a450c6f780f91e46027c0ae82bd00a201b414c81fb001e001402d86750cf21f0c3df86890d4e1c1435d8093024a0bbc0b684a10c8a135427884eb1e490a6604f805100da1b6436b87bf0f8a19e434586e50e0e45240318093220a093c17682ef070a083c14c85b320114526028868b0d721c1c04982ef099a05b28a1c135216544be036906b099e450c0bc80f5225e1efc36c81fb057a32d46e99145228f40f48905145813e42328a1c06d20d6133c66a8e6b00a2027c0ae82bd01ea37bc01480ad00b619d43e186a70daa047c8a0c13320e144fe116807ea0d741ac89dce811e0e44a689a8f2ea0d7133c835912901f644ea89ec0f702a144ee75680a31cee057414a88dd01ee37cc09a904902ea07a4769512980da05e407d9129226a354472f820d227307d436b87c50dca441289bd137026e04d469851379ad204e46f046dd80da0af40fd86dd0ede1a1c874800300e944a60bc8055226a397c0ab80a3052a44a2366c6cd0f7e449289ac17921df01b402a82bd03f61b643df86cd21dd44ce36c91318f7e44be366912180aa43ba882c0a3049143a6036815d057a448408f506b9e0a39ac036815d057a03ec75480a320d635f4106813703ee1b743b786870d5e44d2835c0a3057a0574835820910ca04cc859c1690d5301b435e86b90f421f1436d86a921d141ae15e80a302ba01b40fb86d70f8a1ae407b8169026a37ba82fd06b0dad1a7e85981f6899f133c34f8f0b1e6638d474486a1815e056c02a829b2062417c367469f8d3e3a047838f2f226638ba34fc69f225e441435050b982ba430c85c8168a20b01b40bc9131220a386289ac0750006047a898c17900da0154150913122670a84893c17900da015415e912703f544c66a8820d03ea449e89386d8a25f3c147358e251afa01b40ae82bd015e08340fb86dd0ede1abc08f813702723aa4368c1011bdd1a7e34f86d10d4339dc71582a121861a843d086cf225b01540e1912b82ea41bc769510f849208240f481b28da3443c70c816105421b4489580a31cbd44ae150816102f201543688e5f22534494893c7bf0d9a40c2892c06d0d761b640b481f5224704cc10488648da305e4036805520621b44366876f0f7e1a8c36c80e303ea02ac104911ba0b6374a887c17900da441615e81fb0db21efc36690d980aa) (ReplayFast.packedGroup 6 0x35a4647868781f6437a1aec29306ba3304343906f1d4d1a1e35082b11c3e03dc6f0435d85260d743668687218a3262343c2b119990d7608082930d9a03ec019c6a11c420ac46e24015852605e485580151ad2330410681f521961a1c8608d69226e434c6f0401582f2015403690dd191e083484081f50a8a1b6486590670d0e43dc07a8ca302b602bc072869108aa0d74682837105fe0c3400a803319f543de64786d721a6326286ec10121b943d636790e38dea0aca86ec0fb21be083486e50df8d4234fa86ec17903ea432c34386a11b8a34fc017813900e935d6036829f0dbe08346ba50d3805e01d2855c2932156434c66090c181ee4302869c101218b03d43508ca2a15742ac8628cc0a11f423c0fa50c5807637841588ea7218a1ab443250c59bc20ac41168ea69d9b16c41218ecca1831a8470f427f82f2082c840827f03e942ae8558c9905621b34666427f82f21b6484c81c30c3a418c372824d0d8a1a64865805500da09fa855c679215542d663290430da942ae14990a382f2426e03686de84ff00d400a81970332032428d827f0b3a0c9c29a8417206d425e3aa8738a113404425247d18d361b52382c075000a07d226ad011098a1292149c2931d52028c26a8cd50fa2028c0a9829f1d9e011483d8def2112082484b802d1e26423405181690d761afc374824f0ba61c1478cd09500c51c160228f190e09425e344908d826601fa844c06d04921b7c373800520a941ee0a9813500521a22791c54103693c661c2837b1e463c6422490798a823f8e186834a8e0b1c147904c5182ee00ac83544d585263aa405184d50fa335f409b820d00da1f4400286de989f00c40bb8075216207d226acea9014600ec14f8fe31d9d0a7e036820b20f10a4e26a8d7d013208341498def027200bc3e842939afa02641068c51189e040466a802701ea040c02d8e251e4619d433b867d02b602bc81f869b213e422c3748293053e03940fa8079049a11640bd859f1fad41e60bb86dea0ef0c4c188860aa07f016c81f86d489ab135466a906d0d9a3b3a836c09f0056082c0bb906b83ea1b6482ad09500b513560808def056241bc76742b1841600d40fbc177050207d40cb86c50db1024e04981f705623a0426a8f2e9ea71f5432544d59ea605e415e828f20aa07ea267c139203d0ac6158809309aa133c73b8f331b123ab40ae8137055241ac67080270d1141ae6c48ead1cee04dc7fc8ed301ee05440f4884ea0bb1f1c814c77909f53fe604c8031042e1f4226ac09303ee133c73b82b11b120aa404c80fb19c2009c26a85b7a06a19f402d44d59e6636241548ce1051e070c0e3800f1ff216dc04c815d00d6015426a902922893fe609c85b781ea37ca26ac02701321f4410c815d00b619d433b867d221a3fe484586e902420bc403b824f0c2a16dc26a83e92011133e0fb82b101260a3c0bc84cf1aa2083482a81f4899f05e426790558db2412684c81c2a08b426463244cf83f607d415e820d1b390ac60fb82b11ea644a474042b1856207dc049828f099e39dc7998ce102ba027c8228ead1ffa37cc0219049000a1a2402d81330cfa415403f504983861f5c82981330dc6412403f50558dd241261049104a08b027c799815d00d6015414782a901da03d46f991450cea19f48298ff90ef61ba40e181c705e2093c0b981750a8a19142db85d31da63d3402291430ba11c1e76986cd808a053489f44cf83ee024c14782ef18c90ac60fb8093051e0ac47a98e81224e3cba158c2b103ee024c14784cf0d9a3ab40518e7702a600ec07b8df3026a02b43eb816902e600140ba86bb0d7e3b4c34c86e9018e09e488746cd82f21c1c7448e5f02ae028c3668c64a03f02b4874470782f23194365906303f607d415e82091d6e21940a981330fad0ac604980fb05530aa430182b085db41ec1b041f781260a3c7358f0b1e0a3c1c15e82ed1afa08340fb86db0e1640c2176ce6b1e16057478282bd01260a3c176870720c607ec007914121910bce0b282f28faf028c82447d380a2425a3e8c06920d906f602a81bc8f9f015482e47cd8c724222340c0970d011f2e04e90f48f9301b4855466580ae19923e2c06920ed07ce03681f28f8701bc86f47c180de43da26fc3e109bd1efe02b909a8f7b055488447b782aa434a3d7c3d121c51e9631f90a28f4718e480f405b80a2016a030c05100c10176028805c80c7014403145858c7616122c1c63b0b05160631d8580895b18f425644a98c7a12a2252c63d094914e630685388a77183429d411f80d6047a0e1c055038501e6034807883f301b40fc41f580da07d2090c06b02410496035812486c3015c1b0407580d201d21cac06f07290d7e02b835e86cb015c1b2436380ae0d8a091c06b0245072602a81c8838b01540e241c780aa071a075c05301d5039602980e481cf014c07340e980a603a2071c05301c50e4e0378392872f01bc1cb407780d201da141c6110505110e30784428883183c220443f8c1e10fa0fdc06d03f50e6603783988c9718e432542c18c7e0b02255c63d0955129e31e84a6858b18fc16242c38c7e0b0a21ec60f0879193631c864c8ca318e432841f780da07da29ec60d0a7914d630685348a6f183429b47a18f821eda3c6c7c10f191d4e3e087528e4f1f0439347818f821e023cdc7cb0f7919a63df86688d8b))) (q (q (ReplayFast.packedGroup 6 0x431403b80c90dfe0fa421d8735076d083e77c82c08197070486e8e2b02a6032c07b8df3026a44ac3eb40cb838243747158153014601ac62c8c5b05ca0a4407b8df3015a04d40b486bb0d721afc84c90510dd20a64124824f0582168437f82430b663d3410e8035019507060a980a30d461a6c37486b7049205a41048133026e21946c4419d8526005473b81c1013e067467041c181260a4c00a8e7700d6083c67091191c560c9c6c4802700b619d433b871920a6422c81c855f0122057c7a580fd01ea3d246f980ad0272031c064807504f20a0421d82091da63cf402681c1038605cc2a081ba838333847038f4106fa07040e2801306c107060e085fc8abf3384013805b0cee40e48458675221a4464715806b00aa0b943bd80fd01ea3d246f980ad0272048408f80c7019201dc03a841504fa10ec2d382c10dfe1c0439a8767076e0f4c2524327802a0a4c73b820f19c2446471580930abe057c7a582431e9a03d46f98029228a19d433b9053064e071c2a285491e8211d41b8801f06320c5c07986df854e0a8c30543279cee02b40358c5918b6032c38341c180aa15140e085490cce3d0417f8c4a81970a4414e86c3207201540ba82810336071433380cb0a2a0c9c2a484170d5b0c2c389469f8a3e16422d8c06b00aa00940218045008e016c6f98ed31e7a19dc0568175050240e4361866701960c9c0cd455fa23238ac035805501ea37cc05691450cea44343bd8e0d1e8e090c7a683e107be3d2c7a0850508ea1a7c27343e385361b54158d043038d083e14980151cee06760ce820f02b6045a107c1011be602b489686cf1fea038c08b419d8536045e07d8e2a802b0a4c0bc8015041a026484d4015852600546a8817900da024c08b80a3053e1b7c7318209008a067465a8c4502f2028c03686df041e0b946e991450cea414c84f8c6503f60a4416186f9187e30f43dd419d80da1b7c1048865053e398c02286ac822f00546a88e5f033a32d48368116833b04046e982b1022f1b34731403388ea0dba00ac293012600540198179014601b436f82091aea30dc61a815300aa437c7078c8f033a34c46f480f91b6a045c0168da507c6018c33a867d20a633343bd43e380920df46d485411fc23f8c2af844701b631d208bc0a302a61f4c0bc806d0dbe083c02a805b0cea19dc33d867d20a6427c3bd86bd0dd222b40fd816d049e045c27a85b10cce1e6c1ad83e29c1f437c0a981671bd203dc89b4de98146015482581690d761afc84c8ccd8dd222b412785b1048636e2019c0150526024c0198ccd014605e40368de90dbe08247014e07861a428a701c043188937a68368153014605e403680551ffa1b7c6f48209008a01fc041813320961a24703802d0786380a666c0a3053e3334022817900da1b7c1048153211a383a726d0f518c9383e0518055209605a435d86bf21321ba4456824f0b62090c68a4033802a0a4c0498e0f006643dc0a980a302f2015407b904b224a05a484c86bf115a1ba412785b10486393287bc6a10525383e00a8293026621941048e0ea1bb0a6c36a4c4f8422313a869c53f0c1543160568299018e430612d82c0a157174c2bd42939cd60a4c78250a388ea0da2847c17900aa00940168f5b0786020c10481f521021b648318545212a431c7f0806306ae3d82835c4f902d53bee014815300d63bea77ecff50cd93bee050805500b619d4764877a8d3f1a7c0b84ef98df21eea77bc38500c53b360c081b69d9711840754ec987aa3a9e1218f6e8d1b1dec3464e0d87aa17f61218f4c84ff1c0c2fe4033802a0a4c049827f1c1e082c01d820900fe04cc04183c320de028c0a981791bd23bb401980ad006e449407f86991df21a9e21d80c884ff05e401d815300aa3834104807f010604cc16d83c520961a9c13f4c43814605a213fc1791c1a082c051815304fe1f5c1e983d5051e310a707c0a321453836051909a9c0f382c1ea82431c1d31de2c8851f0a5a06ea621cefd1df6195c17e4683861a0dc2244c209010500561498179002a027c2448683188635a2341c489002a027c14981790d0603d486f8c43841a009c83546838912005404f829302f2015403686a11886083c1068c35186e34c40568029228a19d433b909520a6427c3319039038622b40fd851b053a0a44341854505fe0d6c1b58da88d0741fc08a8682989711d41b84c4382f242040fa85450db24254625469f894204cc09044898912005414980930d3e1a8470f80b320da3a9c02280f91d92310c1048c45829e01fa621c09f02f20154036908103ea423c36c90cb1d9a425484c869100c6070c0af837d051e3b2c762847501e51a7e244801520da3a9c0228c4518860a4c0bc805500da37840569145005219d433b9053213e198c81c81c3115a07d40fd851b0c3a082410782bf0d3d122600a8489052531d60c081ba989b425402e44898d9a1222625d145189603f46e24c4b813e45140318c771c1a0df47f08e06891341b40bc805500da1a8471080fd01ea3be463a8de90412083c0569145005219d433b867b0cc6414c81c875b038622b4147861d0522146c6258017008e03cc776845508760e0c2444c4b989a312c34f4c77813e451402d802d1c0531d604f817918a207d46f486d9212a451213fcc7518ee382c77b80ad04fd0d7682286d8802b0a4c00a809906ba) (ReplayFast.packedGroup 6 0x1aaa244c48901f6236a244c179099e4334244469980e205e409c84c519e21b5c15e81fb0db2419c86180f51945131626281011bfd13160bc82bd03f61b6483390c3091303ec0808dc48383047c0bc806d00aa00540e08699064e12246788cc1057a433435481fb194605ac36d906309e2415c8638123094213146898ffb1a0a08dc1ef8d14891330d46ce84891ad130d600a803b2205236e3508e348fa712246f047c98912387a34cc1c1023e05e434c8cf121d2433405686ab994603d464c46998382047c34c8d9d219a1aaa34cc14d0d311c2e83380fb0b791b460bc90e9219a02b407d8dc48d7321941048179226607d234cc11f02f21a646ce82bd03f61b6483390c30d5703ec69f469982f2219410481f50db2419c84c80fb21b216f686e8e34838304cc08f8015038216f4647822b05e516f60bc85bd1b3a44dc15e81fb0db2419c86180f71a7d16f60998698864f05740a98eb685e704cc432807f1982010c09a8c988383005411b817900da01540b881c10a0a0bcc6788d151a260af40ae83e120990bce00a823702e21414036805501f60aa434c8d9d1b7236dc69f82bd2222444c1f082f321d9070600a823700da07042de869919e20c9c68a469990ca00ec1288066838300546d9822b038116f60368d9d1b720c9e15e815d07aa41320e0cd0f10ca36ca08fc015046a047a0cdc095004e016a08fc1c119aa047c6be80951e0a39ac78580031cd63c140e08cd5023e35f404a8027002a016c09b8ea91e16057415e809500a201ac33a910d213e1dec0fd800f024a12840cd43238a0a05c20cdc2371e4e0f541f08f211e4a14147ef8fef0cb5047e00a81c119aa39ac782819b1d52027419186b90007047c33a805b00060014874411f857a443484f811f001e07ea191c133026a37bc021822b00fd066e00a81c11e0a39ac19186b919aa066c0a48def015a00a4874811f02e605dc3558ecf0d32011411480c704f2079c0d9411f857a057408f4323802a07047828e6b02661ae40cdccd5215a3b3c01582bd20e21b6484a8061064e41c436c86c5005605dc056828103ee1f240cd8209064601fc0238f1289130af42de41c1802a39ac78284891d52070435cc2351e150a4e0a7886483830af40e08d7d026e025c2de41c1857a1ae40e08def01ee389488880af2191070601d82bd015a0a6414990e90d563b3c0b980050d3207940e046b9857a04cc09a90711bde191e36d80f70e16444481845bd82a642ca244c015046a3c1473580151e160af42448d7d0b7a3b3c0f2810101f637bc15491110272236c16d884a8b7b05dc26786d0891339ac785815d1e0a0af400a80fb020238948888def015e038c149869d1d9e41448568133023d0c9e6f783078456416a149c177015a00d4874912303ed0706063822904f206ca049c70f0da5005600a8e8100d63cbc78380550126070467486a11c5e0c1c7578153013a0a4c6c98027026e016c33a86770cf61dec84586bd00ee05ac1d684f107ce10247b44293813a054c0358055064e3d84149877b0cea016c031908f06f63da2193c09d02a601ac02a84891ed2423c121805b1ede19d4193877a891302740a9806b00aa3bec7648df90d221dec05990350cea3194031828f070a03cc2368f6a861302cc07943079e5e1a84717817900d6015462f8c5d0912023405080951ed2364c1218f6f0d723d842a49081115a082436586d320b6418c3878df903f616e42de80ad00520afc2e985a10cce3fa418483071eda178432386730e251ae61218f6f1e5e05e403580550d72151484088ad04121b2c369905b20c61c3c6fc81fb0b7a02b401482bb0c8a199c17f836901de0bf235ccfe106d60dbc7ad8319062e11b42c98f6b070603d46fc844f0bfb10ec59f448982f201ac02a84891b26009c02d86750cee427c845903903ea084407a8edb1bf202b409c8663019201dc17f8437075a0c947ad855f809a0d1a244c17900aa12242a2855f1eda090c0198f6f0a923d822afc06b02be157c1f08ea68abf431c3bd90630cea07d402d82090052416c6fc4489a10222b4104903520b619f46fc802900b50c9e04883e1211e3db402d80330cea151482988ac838300540e08eaf1e0e3cbc0bc8e8100d6015404986a11c5e0c9c04b80a51b263da401d80f71bf202b409a84891ec2157c01a81f7033a082434a80830cc60f0c1808f5a89133a047578df9026a02b4797806b0912157e8378eda891305e402a8035033a1a548298663115a0bfc1f4c54506d50c9e7838e810d4238bc757815300d603dc07f8df91ed602b409a817900aa0c9c7b083e90ef606f435b854502d600cc27a8f6c87d305e402a82431ede0f847b6803308ea15141b488ad05fe0c343658667006e3d6a193c179052606f42a48ea685270f7c7534219807e019a0e0c0151e5e3c1c74086a101f638ba0cec0350502031a065d0770695005614980151cee024c0ce8ead02a6032c67081c11b12009c09b86888383028c0a991191c563ff46f982191e8e16c40e042198fa603e47a441c18146070409981690d121afc01686e91e7a09241e18488838301fc04082090786092479e86e7005a4152065cead1cee0b940658e771d5a028c0e090dd1c56054c09b81690d761a6435c908b20a2015403586b70ef61afc374824f0492086409b80f701fe37cc7a480ad005e)) (q (ReplayFast.packedGroup 6 0x1c40e190530d29052611b8148822b03ec85688651c563b4c10490c302ea00d414081970d8e1a8a03bc0030116047c00a8077013a025408a8e5f1aa205a41838dd282d308d4744802902f205a470c829518ca1b2c81a90630cfa07d40308209029a01fc07e80471d360e0c7484169854202ac632904301c504560018077012a047c00a811502d105ae3b684dc82d344d411a8d9c822b005411a8115000601dc04e811f02f205a48778eb682d305e482d820903ea1b64833909918ca03d488885bc822b005411a8114824741dc1a34115800601dc04e811f02f2022402a81151d6e378415e80ad005207ec36c9095213219a417f8061115a0d542a2836b1d89045600180770112047c00a8115024600a489a816b008e05a20b5c14d215a01fc10a8ee482d33de407e82371f1e114c2c783830bf9048e0bc90ef1bfd045608a80ad0052236c0bc8055057a07ec36c909520ce42643348061218622b417f83550a8a0dac72041159bfe04546e240778006047c00a8077196a048c11a8e888247048c0b48d51012e040472f41698192048e6e98fe51cc60a541408e4c80ef005411a8076819308ac149407780ee047c0bc816901921a8407b8e34819305e415e864703f501de08f81790006022400a8077024603240b591351bfe3adc05680a51f1a3f94772803b02f2015401a81f7033a082434a808320a6198c1e188ad05fe3de42a2836b06023e0a0b5c16b015a43a46ce80971d6d05ae6f080971a61032608f8179002a01dc091816b01f6032446d416b82f21b4438586d90cf207d2091ccf1203e3262064c179219a032203bc1330436048c34c8077215a1a1a091c17921de05aa03bc21b02661a6403b80fb0245086e0bc8169a1de33c2091c12302d2437c01a8865042b08240fb416b9bfe04d475b416999e2328c08ac2a1216901de2628c988007005411a8115000639dc62c811f002a091c799815d052a446408d8e2b1da6079c0b4829502363b4c0ae8c59048e02b4014805b0cea19dc88690532116070c0b9816b1b1204e403b416b8052016c33b9039015a16c411490ad036604cc13c80c682d337cc0b48d89004e016c33a8677221a414c84581c3001e05ac03bc0750242086c03b416b826e03d47564169852a046c7698229215a416c0998ead0d1205a400290490d75046e0ba90db207a070a08ac015046a000c00a8ce1023e04540018d891e66047c00a82951cee08dc7a6811b1da607940a48ead026e42e4427913d1c5505260f280fb0552163c471411b82ba01ac02a81750062070c36586cf206a3fd434890c307c20f7c7158f4b1e8211d41b480f705fe37cc0568666822b3ccc73b8ce1022a3f94769411599c200ec14a817503861b2c36790391fea430c715806701f603dc1288df305e601c6056819c8007005411a80710006005408f81151d123544013914700b50456744811502ae397c08d867521b6016c7318029215a05246e9411b82f2414c84f8c6505ce07ea08ace89022a397c0bc829518ca1b2c367903520c61af433e81f502d2016c1048133004a01fa08ace8902f20a5463286cb206a418c33e81f500b60824014911a819334fc2678dc4800701c408f817900da015400a830b00060574193816b1b3a009c02d86750cee427c845903903f607d408a811b042203d403b86631dca37fc1d682ff019210dc192855f1ef105ae0ae832702f2085482d8dff015a00a402d86750cee427c81c81fb022a06743668ee48007005408f8071061605e4036805500060d5c0fd863f057a0afc6318d9d004e016c33a86770cf6414c3bd908b20721af463288ad0c3a0d6c6ff80f51d6e04dc03b816b075a13c41f38f8d0bce10321add10d09110d5e03680550db2418c84a9099218e016c03188ad005a009c1ab85451b4a3f846d44003802a047c038830b000608541ad8eb720f6380c6ff435b82f201b402a905b1bfe02b4014805b0cea414c3bd8663115a0bfc1ad8f83046e41f47c9847507c23e42001c17900da015415e800303f604cc36c9063215a425484c90c721b6016c03188ad005a0d5c2a28eed1fc23bc2244c0ad0272198c09080770192146c1ad8421064a1ab2185c179223238d415e800303f604cc36c909521b6016c7108027215a34fa10ac209045231447724071802a08d403841c185363192091c6a11c4102c62e0858e80e3047c0bc806d002a01c47448cb50162397c0ab81231aa2070470c8215052a05a435f86bd0e1a0bc485082371d39085609d80f71ba507060918d510162397c0ab8c3f187a05e40368055054207046e9802f02761ef4055869d0d463fd4336908b2072418c81a868f0e0a01dc06481c9042a0c9420b851b06b60c2c3dc41c1807a440a091c0b11cbe055c0bc9131224902c60e080b102460a540a48dd30266058405580e30d3a40e40ce906f1cc5070635c80b19aa202c4091c0fb1c3102c61508161016204046e940b182f201b402a802f0156038c34e86a31fea199c81a868f05fe07241ad854506d63a4a038c11f02f201b402a80150382122419380710d5630a46158cf119820af487486dd0d5207ec058821502d61b6c8319057218e1eec26a81228d57313c3558fe51dc91aae0bc84cf219a1f2407b87d280e301c40bc8137226e330475b82bd03f61b6483390c301ee387a244c1790d32122467884cf219a) (ReplayFast.packedGroup 6 0x439c5ba4f6b8b5e16b45b84f69865e0cb44874f61973a0cac5b84f5b88de13ba717c0bf1c5d3d3604881c31e97410c0744f4982ea070a7a3c17f036d3d0618183af07253cf62ad836a9e670a543e74f2f817e12d40984f2b813a016a793c4b309d52126295839d0b15211e423885b0326212236dc51518b216bc36d4f25808e01fa790c5a30a691b162a481c48d0b1a1436281989e270dcc68c4f0b882a10f2783c4151dd93c160ba81bc9df7140425084e69de312cc0964eed8e8a10f2661c4350c1532fe19684811f4532f665e8cc306e632fa772c37319491ede15087b680f3085c03c4edb8b5e152a769c17903791b9636186e49d9f00441b24ec9a13207122f7c5ef0a953afe75f837b1d813b1638f871d1fea41fc00480e48d030f7c03580310d013ade30285ff08f5397639786ca9acf145429a4cad9a42055468e4ca39946397409c8d66994704ec09a8d4e992f0e7c2c54c9582b6328a641cc83192e31fc09b8c9499073adc641813919593ade09d813519013abe0c985a50a793ab614085388293004c00281489b6b09642cd8db49d53104c8114ea7882610f20b4c30102d138a6795845f1c513a760e4904301d51bde37b80609d37405c749d0290fbd3a4630d909720453a3e2098e89a04613ec3a787708ccb19940e24e818c0a18240c64e6b86020dd41af4e6382ea0712626cc4d0e7d1c5e38b87309cbf0f0472cc30f074539060ab90469c6b18b432d4e2f896204c2715c2db00fd389625181249c43056c05780ea9c3f0c743054e1d80960d2270cc16101d505160a286aa9c1f1ee43cc85808ecb1e643b245c58b8a18a432c4e0d8c66182a389c5a30e25380e1968dff8a2e14d2389c32b0a6917c62ca84c70e2617dc2f885812066192a389c4c70b2a1c4c6ed44398bee10e429d4df98a3e1a7c6f9c23d0b1537be1cf83ca9bd31cdc3c24de18a3e07f42c643bb8f721cd41dd4ddb898e12926e9c5ab0a3216021a6c01706993736298857a9b8b1e043d54db9893a18da6dbc79b0bea10fa6dac61d0a323f5a247c629091d36ce307826105d2083a6d4c3f30bb9369628a860d1fad36761fa905c8927124c3314d9385d21c2a6bec7391aeb1d2c21e455f86921142246c48d0abd1d366eb81371a451246378874c8847108c248844c8aa7154c3054d698f7219cc2ee4d638f72354e3c1853485e70bcc2c1464d8faa1932107c63f041d343e6878cf199e2376c09c8d629a1f343c72c46f78dee19f26a8ce8d1d7604dc6d04d4b827604d46a947a18f421f6a69fc4c5087934562e085e89a271dfc3cd85f30a6d343e6e6813b1a9533c609a81371a5533a631284970c6d33860238082923f24bc48f832b122117be2f785f708c5083e2cd81f1041d06260c4818b0c15333603686909983020c170808087330f5c182836521e60e6265ac50309d932ae1ed83050a920d92651c0af186d326635683aa991f01bc1ec877a98c705d40cb4c5f89e6137262ec6150c99316e2f3840a98b316743824c5187620ebc69646a7a152129a01bc0370d4d313e2c69000988b02ac0578d1e987f02f40984c3d995615fc6514c3780a6419261ac20d02f242fa615c04d004530a60bb8211217d149e29386310c15236e124905f217d1f4e0bb820b03e91f262ec824e8f7b02dc079476388d20dba3aec15520d203a2389c7670fbe1d943cc85ad0b0217bc325470b83e216b479c4707852e389a382c5150a6d1b76209847f087d1b6e2a686d98f121df2366c4130d991b5e28a90848da31de43ef46cd88fe193c21f87470fb51ae624f850a8d5b10ac25c46ab816a04aa354c42508951a9630687b88d3312643234695862a0daa343c44b0cf3180431b434f8f021e5a1a2c34500360d3a336c3bf080d17863dc86730bc119a602383c1061e0d1a331c6250c6d191e212844c8bfb1d143bf85350bee10f2256c4d1095916f621284508b6306ac146444f8846113a2c2c7b90f3216122afc4230899146e132828c89ab0cf42a144cf887e13163a587c68953147c2c54489873e12da210c745099210363b984fa87cf0c84225435b898e12a21abc22907990c9e20a87630e8e10fa192c5230a42008a185c0c502790c1e19083c485e71e643dc42bf8f76096c37c82c48533096c1624293882a12aa13fc0550e421c7481a907f00160712128c78f0e2508ae023808084370e9c1d5830f0799085610a81f782b607da10ac2151c2e058c747421582c205740b28e1c83ef057c0ae8e3880eb04ec03a41e58a4a162a0b4c02d06ee05261b090fb00b904fe21584b6824302dc095411f852e038a08bc041220504562a08348819303cc2358110818f02d409f812a811304ac09780bf096d01de3ae86a480e314b48974035854240c200ac319062e182a001c015023e000c03b803519c2027404a8ead1b120c1c383823502ea37cc7998281052a43d40e1403580ee000c044808b023e00540638ead006a025c0648d88806b3ab473b8c5918b601546f98fe5015a04d47698175006a01c434a910d20a6198c14c8121084205d40e181c50a36098414a829d04fe0b02063c101002a08d403b8e77022a36246f98139005e047c00a81171e6602b415090c30d3a1a8c81c9035018e070c13c817302ea3b4c0f2803f044e06ca08ac101002a047c03b8e77046a3ccc14a8df3022a04cc0a48ed302ea)))) (q (q (ReplayFast.packedGroup 6 0x2c4419385a503261eec6f29011065a427c5b1425d87560c3c17f8639018a40041c7821b16220c9c30785a503261ecc6f58de71bca37b4376874707a6015c19882830bf6097c12e843f0cce116c38d8e6a864f03144d589b1064e262a10dc21b074d14363078bff183a270c31e81930b4a1ecc3768747217e443a24ac60f071e287476d8a37145a257c3cb85a50f7640446ed895d14490ea616c85c50aea259416c83a90b8a263c4ae89a6843714341d584950435269e062860f071e269c3f285b5225a0e3c2b68989135e0c9c4d449a78c76183c1c789a70b361eec3c9912b0ada2fdc601832716d1269e4d389ad064e261a4f5c59b2151263e4b282d9075203142e2898f12ba27aa4c7c60f0c76165c3d98781106a318c0c9898e93d718ec3079001071e2fec4dd8c09082a166c80983ab0f662fa418d87470c4a42e421f49e78b3625d24b2c5c5074d25761d5821b080a143424ac01b0d150ea631d860f0752165c89a43a98c76183c2e2838f07520b644ae87bb202215d450d8a31082a376c2528a2109a2101450884950a1125764ae85758aea0eaa1d4c63b0c1e0e3c1d4896505b215d44f3496585b244a23cbcedb13ed1bbe264864a8b8b0b644f591410b521bbc6da8ae705ee17141c7896512de2b945618add0b36146430e879692cb0e3c4b28a6114ba29442cd85190c361e5e1ac85810f2e1e342a54e0f8c021972377c5730ddd36d63158f6f14270b2c32e46ef93d60b6c377888f228216a416d838f0c1e1f9444546ef93d60b6489f838f1b6a031430785c5162218844bc8b170b4a064c28a8a131c1e1bba6dac60f228216a417b85c5208e0b2c25c84110c761f944ba8b0f1b6a291a337c2590c3a19ba8a0c65f0cb2180416584b8a27f276489ec60f0b8a0e3c31086590b522574515c7e5145525762cb859b12b927ae2b989eaa2771e4c8958ae493d727ac16c89cf15ce2b8c4b791378c2244b2897c99b221a2672845c7790eaa1d2c30b84130992422a4f5c57313d521be895856d10dd34fe3078d3e9153145c2cb856d0a6e22a43be8793225527ae4f585791211284e14185fb0c6e11f421f90c70a6d27ae16c89eb0c76183c509863b0c1e0e3c4ba859b0f721e642cd8b15225615b45874a138b2e1ecc3c08c63225e25b24f5c60f1db644dc4af8a2d0b4a1ecc3c0874713d60cb48038a130856189435682cf0c16144c29a51379db644dc4ea5139880a1422888d11113b944de2cb860f226b1ecc3c08c63139937a62bc88fc87730ee46f4853aa267188432c4a2b8c7628ac28c87b90c421e6432c85a90b0144c60228086933f267c8968bc29c3f0c6c70f512f8c1e44b60c98834a247165c89145758042006c2ba512b8a3216d42c051298b3616644ad5127865e3c824f3c9f312ba01cc3e3873707720ca44f351258f661e047904995a24a16942d18994a24b26dc2d38b96a247166c2cc899293ef183c4af8a2d13ee169c197807322371f1c39b83b88aeb0c7418785430aea06ca889c0450101443e8878282a22316d44eb510f8bf61102886c5b50fc91bc618e852e8ddf1bbc378874b0c8617d422042f785ee18b432e44c5898a110a884c32f1d4d43ee13685269f973e547c383731ef9383e1968ace90732c0c7e58af8906b18ec28b85970fe7060c29b47e58c76145c2cb8e0e8ebf01ac03488390fe61f9441a875f052543de034806b1ab2353c2b5806b00d2207411c85491a8d43d61de844b084e10941d550f38c56182a877c6230ad143b626884a4a1d313245e850e7861e437e24e844aa1bb031480950d9803e0eaa206c761081943363b387df0c95432628483e50bb9431e3a58784a18b18a42b445f193fe17c450350c3892a11e2809cfcb20261b7285fc32d16f142e623e84788be317c450550b58e961102859c5150b3a358a193c485064e376a854cfd91bb51d963b28ddaa137134484d50a18c2a16bc32545f1941217c4500509f9bb62d62709ce131795426e1ac8fbe9c2716bc5e245d78bb6175c70950978b5a16d45b9508f8b5a16d4606508d8b5a16d45e34ba5898e13245d24ddb882a376a845c43d08c60dcc27d5085885e182a10dc40504351d7e3af830aa0fb1994087507b8b562f22838c3590a9541b619690069ed73dac5bb506986d215a2832c47d0c6d417e242847f1699415e1a081af0a8531762d78c5c8ebb014c3ae45858c1a1612826cba909062cea5d6c4831759412e242847f15894126242847f13c5411e310865ca06702d406f4f438b2a165c60345858c76165c28b8584857f18fc15f4edb8c7218ec51b4115809a0452712c6151db51f2605387c898bf0f4c62f4079806201e22f8c5ad0be1380e0af8e2498c7165c70146b982de1ae203ac02b18c500be0178074823f058408f44ad883612b23e1c3db0f851f061eb87c089bf059426f4f41879e3d026e9c5951ba53cfe01d806699c73d0c79f837719c515be2b7836aa0630e9c1d28425061e1142814c54902910a66035806d0531407e1fa84fa9ffb064c10e4ffb84da0aaa7f7c7a90bbd3f8e00e801703713e4e0be81dc9f230a6c7a44f8f8b3a14d27c6c67520a6071a2dbc5b7038d3e0e30482ae8ccb0c240884149829219927bcc17903913dbe27286ac9edb012406f4ba19eda2e842cf859d172d2e867b68c1b0b462e827b6c5950b32165c5cc4b759ed6) (q (ReplayFast.packedGroup 6 0x25481fc027207d450e1ef817505d945061c7858aa27f096c161513d8826118a784c2971e1144ee0628442a26b181c2ff82aea23b1d1475346db8c2a1b6a6ffc29b223916062cb8580812f165c6ff4079813201e2017c097005d2ac631c8ab0957b18e455e512f8c4e3f42830c05320c13b160298ec4a25b0a547a442ed8a920bb436250a782aa429a895c381005a0172894c6cf0cf6016c00281c4992b01ac64a4d138c1a344a891c621222319641219046868f012c1a3510f8c423f42886c49b089943b62c682390ad143a6078836b08f542168399084a1cf03b415750df8c02180c0604f318982142a216c63308593b7e264905c9daf03540b7849b0a160544717844c8a4f09942934d8d8b8643742f446ad89c21ab255ec63f0c762af2558c63d0c7e2ac22dfc5bf0b1935e66bc8f311b2a084476f4d799af2082c10b8d8c9af335e41068ed6a16f42dc27684ba9c1b10ac70650dd846208dc2c650bf82fe081a85cc30f004542a607280090ef5429e05580e483eb15fc0fa4f6386360e8a7aec20b12d933ae6758f5d06ee3d8a84fd0890c1541c683888dca11f3d54773820b1e6d131630784c4a10b18cc842508984d209ac011507384de09c4011507185d2239a5d3cba5174d292e52585b514914126319842f04e2182a57fd04915fe27f2812c0ef0551407630482aa857f184415f501387e63f1a5d3cba709a22ec25decbbd17be12045b24fd994f60ba451f4fd587e22e8a50bc60f142d3ee626085089c7b16b48044e3b9c7a327c1bd8e3a8cf319e42264fab82de14422c0c5170b013e5e20a841317a924d620989349edf10542098aec9db716ac83844a7894e1eea353c61709a2106c353864a964f0cbc5934ebd85f2171c32d4b27865a2c9a75cc5ab0f0d262e31d898a8a5314a40114e1d866e11426f6c021036d37ae8538464941b13045064835833e06a401147878b4a18343cd87bb106a1ea43c985df04161e1a6f3c32f065a2cc2594c32f16513796844877c96530cb45944ddb89ce411a50dd08f1436304a6dbc72b0f0936d61968b8690d321a42ca859b0b2e26e26bac4c709922f5268cc5ad0ca1257624e844c90db131c4ae47878a2e160a370c63b10d908760c98eaf043a1b843c34c639c3e0eaa5ffc9e30326260a4cad12313292fee306883497ef431c29e43b787e60eda57fc48313c1298630f8464892b18ec24a4a5d8b5213048994a07871e4092216c42d0c1527fe1c783068be327c44ff8a07072217c2253d011094d28de2428421200d28b619483f1090a40747854a2b899242823d8c7790f6128961fa83f115a1287e1948d3e943b1e243d34a1b8b56303a50bc4fb0ee61d146db4a138652401a508c3e5098213ea506c5a90cb127de00c8021068d27ae100818c8d930fd41fb89de881b1b24261840c93cf14642d58582936f26dc50f84c3142d26de26484c7141926ae4d58f9709f23af24d5c4f509e63ae24d4cebb1f2a13dc7cd49a784e609d4011499f8a4606324c7c3ab0795262e3dd90111fa9259618783a492bf014c839495d89922bb2457c20b0bbd22a620d90ec87cf12741f343a98c7a0ea2437c1931fd921a643485a10b3a26da434cc1b0b4a2702376cfab1f720ddc68c421b843621ba1f3c0d508a5086e43489d9043621a42b9842509720b2c82382d907ce199c58843e78c222c7c31c87b30dda1e042128b11114a25e40c983e6914b030c24e864687cf0a0c2fc853b093a0f9a433c8af0b4a219a451c41b094921a6434886f90de086a438c4c721d121be1d5831b21cd21a610d8425097221a43108a1290d30b642b988470ada21a2436c1831bfd21a64348573071e275430691110fc921a62b6821b0c2218ec3dc87990f661e04212857310d121ae2648af290d30e3c86f83211bfe2c548958b0e8a5318c4294860a90c713445ec48618b2e166c43148478b2e279a3cbc30f1c39171624d850888f30c840618450864f013402484508437086c573857308f20b6410d856d071e0c9c2d486110fca2b8a193c3270c2218ec1c785c5225e166c89d87ba8b8b18444cf44798ada086c50185970c1a0e3c5028479064e16a451544798c1a0e3c8868a0a84bf09b4313860a84bb09b416a421b84be09742e29001071e188410d83ab08f20b6c4ec8b0915fe2bd486e888e84bf097c10dc5c504351d962868dfe8ebf0cb4631850d9aea1e1212fc25f0b8a143212fc25d0b8a40041c782d90c420b6c32c83ab0b5211e412f913c8cbf064c45c425f8c1e1f9444580c504bd11e618d8478864f0be432f425f960a2bc48098afa84bb171412e821b84be0b6410d425d8ae61714193825d071e0b643af82db0c72183c45588a510ce22bc6ed85a51fb11d7e16d88b688f3125c23c471b865e0cb459746678b4a25e22fdc5a3065e34fa2bac485065a10f2193c25d0b8a0b642b9832704be086a193c2db071e199c2cb871b0aea145c2cb860f0af2211c45485370efa0c9c2fd45758c1e15d238dc86d10e221ac3b2886e8ccf18ec30788a71162228c4f588628bf7218489688a28aeb22c489688688a1b0b642ba44958b361f1a1d4c4151a7d09f613e8fd684bb171416c857504b90cc614185f90a6d0c9e8088dda84bf10141d3425d82660ea41c785c50ebe0b643078495018a143431c83ab074e008400f801b061e06ec06f825d080a) (ReplayFast.packedGroup 6 0x47161ef91bca38700541b447d78fae044288ac08d06fa0f7c69c823d1a4e05e481ec1c3207a018a3ebcd2101de03b41478091185634bc1eb83dd07be34c469b8d39048208f411b8d251a4e34a40bc87d7222a04cc7788d1e98570da41b7801b0ae2019a371d0771855045602b83cf00de029408a837306f234b469a81171a5246fc3bd86b70dc605b41fb824ea37f055407f8d1c822b029402b83cf00de46fc69481150e7e41fc0ab81551a5634748e08dc7236947062ec91bca37f0f941c78117078e31440f5890ea36f46dc69b51bd848634e208ad1ad213223e40f181151a4a34e489691bb848634aa8dcc6b702d946de230845b1a3a46d607f8d34a36703f469a40938126100a8d8c0f31a3946be7358d2d03c6409a7a6d1ab1a4a041c8138d351a5a3d348d6d06f1a453d3614d81751e923d3436987231cd546ae3468ecf848234e2346cc5f01f634747678d2503c6317c07d8d1d1d9e34940838d3507be409c6968e6b0e3e3fd48d582970d1946ae07481610d193b3e1ef85490536071c36786d31fea1c8c76780e6a1c308cc8bd4ed383d634a262fcc5f1c1703ec68e4c5f88be317a6ebc0a100b9317e0838d34822b375c7058c7e81270dec1ef87af21c20d8c08a8d310996024c69b465580da3b4a258c04d02b2055c0aa81531a6e34ac68e8d1f0a0211ac05b84ed09ce1ef432a84b10546060462f51a980da466611d8d269fff071c3e79053000246621b0cfff00261b9c3e440138a920f7c38e909906c2004c3624fffa2aa31fc2a483791a6a03fc68e829b0f923ffc0e35155814e0dec814511b877a2592840c20b210143fe1de8d2ca1cb12cc80050d782ca057469b84b31a3d37fe6ff8d1c9e4f05540a98f268f3b1e7468f4f279a3e34743cec4b322aa02dc396c2db0261024e1e88f270f3a1cb438e873b06c243fc17f801306020eb40498d2c9e4f176405383d10b7216ec2be864521ca0d8438e873f080613c479390d6a1cb0bfc1d584b321af347c0ae868d847e34aa049c5d907a239641d284b30afa347c0ae8d2b047e34942a485b90126071208ac3011a5a003417f85d9014e0f4402b86930d221a3438790cb075a435c2dc85491a4a045469187d321c708e469350d7860a0c046168c2f0b32446a729cd291c17029c1bd90291a4a17640ef8d230056435c02e4dd78bb2029c0f181e91a4a348c2a48e6321321b9c1274c5fa0ee008a3cfc3d506d20dac22a847508da151469b8d350c9205942dd8c5f0eda1e7a2b7c54906020f7c1b2455988aa11d42b78d37081e0f84324816521c9154e2ac855299ff375c67f837b1f51375e1b983771a2d0ed631d83b4989b01fc1e64967948e0ba4540496392c6259c174897c955f29141748a7e88ef11dc30543b58c7a18fc55743b3876a382c1d98d32876b0ed41d78d3087ff028462683fe9ba3117c0744dc787a213e41bc84029abb006c1b54d5b875e0ffc2bf873d0e5e0e5266ec04b01bd0ffe1d783fe802330dc762801106bd336e05e812a8cbf232432f8904999f127c24b84e8998f0064010834a931716644c547e58c1a1f9204ac095004e016c871867a8e9b1d346e34ca39ab6394c09c8dd6991304e46ae4c8799463742642cc87198e32141058c88998f08341088cc6987b30f464e4cc5999e15fc66d444988920d2a643cc87198a085c66e42778042007c13b51a7803e10c48d2c12b0979468e448889318ba22328d0c523034613528cfc47d1fd515a62b486970b15278e50a83f713c5467625984e6a1af435c127519b877e102a81bd0370a69466633a805aa32f0f0c11551958a2a358a370c5970dc1464e292858ca32314942e4858ca31f11a434b518d863612bc1d5518b8d5612f28c4c043010d0cf619e844aa10b421401151878b9244ca8c2c38722963c2a372c09f02ee00ac10582490dca065a758c0a1013a3ac286dd17321b5405e11a90149bd7185c6f590168e2f104c30b864f099211fc6f5433586060e5438b83349e4300ec0414de5882a145c1978f21072237928c1c04b0895403e7538413201d46061748261058116fe29285bea2ff16bc30a9008a2fb04ec09a8d46a03b180480e4a8396362a0c1748a48a0530f7c8144e5b83e22a241c88a8c9acb183c3cd4d4d9a9a04e409a8d649a9b353409d8e5a9ba337446974dc99b9234926eccdcf026e37726e8cddf026e3742342c3df0d0937266e481371bb145ee6968d251a5e0f7c0ba868586020dd41764079803e03ca018c031042e1a1403c517980560172072c0af01c945de250812ca2eb1ba41245173a1ae09228b8c6bd02d945be2d0859d130d43e605d80f2a163005c87c4d4980da01ac6a448db82ee082c46d41f99a52348c14f8d26805f05dc10881f9216200ba87cc01f069141ae0aa90f901c53c2614d8f089357029483549a9935626a210fd0ad043e06328b6c31506e106f60068013037945ae27184b887ff0f3c1ff51698c0a12f418e83a48f431e8480b51678db60a548ad425184a2152a8b2c40f0799458e17281bf055545863c787dca2bf0e8425b515d82ca45628adcc5d210e31628acc0a707a640b2492c59f124943fe05390fe80bf014402f4185830a07728abc5631fc1455605b8ef09d97058c76551538a0210228a8c51f0b19453e2e0858ca29b12747f5514b8e8a1c928a4ca1d0a95451e04f805ca28b))) (q (q (ReplayFast.packedGroup 6 0x3de2769c8db0d960fa469482331a4a08d469582311a4e434469782950f7d236e05b8d1f07d234a411a8d2b0462349c15e82331a4a05e40ae80a9003e418c82881fb024a15f42bf86c589420eac69843e987d2349405b8d1f047e34ac11c8d27057a1b1466688db1eb91b1605b8d1f07d2349411f8d2b0472349c15e80b905aa239a1f4cccd02ba02dc68f806b003e3b4c69b83e10d8a31fc7828d2f07d23cce66686551a4e08ec7998d2a9e0b33342a48f0523591b160ae8055016e347c0358691206a3e4469786c5000a41627c8c0bb0172007c7f94ed3803e3b4c1ef90a31a5d3b4e02a8ccd02ba02dc68f806b017602e400f8691206a3b4c695815d016e347c035801f21463e42769c23b1a4e05e43628ed31a5d057605b8d1f017602e400f808b02be054c0ae8d371a4234ac121824b047e34e463f8d251da634bc814837d23653b4e23a8ff106e111de1b88ed308ed4006329860a9f2334bc2a48f329ebb077c6914ef784720b52769c5871931388623085491c411a3602a80a5052a319484c82f102ae05846908d1d01fa1a1677b8d3486c734940ba8d2f0d8a1b4c84c90350e460d8c8db8d251a5e05d436286cf1fea42641ef80550496348439e8d33014a1a1469a80ff237e347483f829b0d191a160528d251a5e05d436286d30e82092c690917b1b8e176408b8d2886c70f7c2a48055049634842b7836506c634b400680410d0a34dc39e8d33014a0de434891bf1a691a161258d2102b241fc0518ed300cd05ae1258d2103d61cf469b8159046e34e41f080670036045c696906f1a46179c2a282331a4a05d43428d2f081e0da411a84f108aa071469586cf0c9205aa342c73d1a6e1a143628d350da603fc3918d1d08c215ba7a6c2331a493d0611b8d389d3b34740b09116904f08dc2a48d388e7b1cec697824b1a421cf469a91bf0a02103c1258d210bce34a405185e31a720f7c8378d230ba6015c4138d250472349c036820b2055209e2f38d290bc634e483788271a451cf639d8d2f20de348c39e8d29022e34b4119830106ea08dc69291431a711cf68378d230e7634bc1258d2101461cf481381e31a4a209c69c82430bc634ac2078157225a13c474e4827849634840ba80a30d8a1b3c84c86bd0dce317c1278d271f2208ec2788d2b02ae05b239ed06f1a461cec6978d2d06ea1cf469c917b03c623e239ec2471a4608f4693822f1eb91cee1258f4d061a0c541e390012102042a1e3c01b220634a41258d2101460c54698806f061a34b418b801f1a660f1c1d983cf212234d427c837f07fa209c39e873b0e5e1dec7a0815502a6128468e8d1f006611d407990fb026142461258d2101461d8c8df855b0ac634e469285d900aa1dec848508188ea30aa800c3cb22a53d361b58f4d1f1b158c6924f4d86d211d43844c95a06a3de2384c24b1a4234740aa8708814b02840528c949d3b45c43674e0b87ba34bc1f083d91a7234c418a8f3c999b028c04f8c959a42092c63f4c5f841644123aec75d00da438a45dd0d51a591dbe14b817503861b3c84c8ff520fe1a3600480e285630a5c68e424b856234bc346824b1a550d9e11b8d2885630ac469281e30b6e006c03342b1a0de348c1b38d2b225a1b3c37a8295056d092e8d58d2504960ac2346c23f06ce3492158cc5f1e9a382a074c2b101d1172e34a8d308acb3cf469c424ba0de348c89690990dce1b2c83181eb1a521a3469c824b089f08f4693424b8d1a41bc6918c2d185e082c3e9824b049216540538d6886cf0d9c697868d23790d9e11d8d2720de348c22781eb1a5205d40df836703861b2c83187d3048634e42bf8d310ae21a52227c23b1a4e41bc6918175037e041c813806701f634d4696801b004a347411a829b048634a411781c31a72082c365917b11761b0c1b48199089e0cb445e43679a4a0a6c70541c99a7217641ea80a70a8a11541b38d1d00a605840078d25047215946938ccd0ede16e42dd857f0c9234c469b85cb189d003e0b080530542325483f90932132003c0e44c958012002c74e479f847e0d861b08d2486cf0d9c3cf45cb83de18bc22a847509c234742a284b31a3e3d2c6948c950b9634ca7a5c233046a349469581790542388264ac0a7192938860e490431c4118be69c83d507be0f841ed8d331a5e34dc6989193200213842e5c56d081d11ee68e81631a6e056c68f854508aa05e47a58d2b046a34a41218d390c5e11ec1b385cb21ca34c42bf90811a46060401180bd1fe53d2e0b082a11e9607222e5c1ef0b96464a731c5451a6a01040268c7f1a4602841c291790cea414c7c68d270472398c6924f8d9a4615140f78f8d1a4a08cc0e88d29045e082c45d4f918ba617642078d329f1b05dc0e247d788aa11848d847cb88ea34da384c4550e1241bc7c88d228e131b3c7fa829b01d118c639f873b20ce42a22dbc56306d5159e1bd837d1a66140469a42f180da41fa046c2a718fe0234077828f05e234cc1e883cf07aa34bc6988d3921aa45b469685450ace44ac7c68d2485e30a9c63f808d01de16dc69783dd07be34dc69c82f1048234922dbc28f21aa0dbc1b48d2d0a8a18c400a802d054a16dc69242a781fe0a9a178c059012203bc14791c51a561f5c69081110a0213b432282f10e12425484c87ca8faf03f488a8d34854f03bc07d87d71a560a8c15391c31a5e) (ReplayFast.packedGroup 6 0x8ec695439982d63574881436784963484009800d1a661cf469b84f5017234e41f084551a5e0d7c0208d2d1cd60dd438f875b09150d86666816c86bf02e469c906f1a46019c0f18362854f092c69081590e7a34da006c0130496348400681591a6e11d469781151e4e34c2009c0131a66092c6158d2f1a420454698800d1a4205640a9879d1a6d004e6158d2f006a03cc15380ff1a6a092c690906f0172348c69c873d1a6e056427a845b002634a4666816d06c61aec38e91ae802702e469c906f1a46045c870400d86be092c05283e5001a34bc07f873b1a6e143c1e9824b1a4205b435b881510261dea006c00d06f246d2006c24b1a420f4402b835f014a004c00690ce86bf092c69084f92369004e1258d21022a34c401a80131a5a010485c817307a20f941b3871d21320d7c22a80f3051e03fc1b081c31a490d9e05286bb02d9004e07f8373049634841e88057014a34d427c836702da349435d86b700261dec15ec2bd1a710d9e1258d211a6a13e41b983e506c3092c0f1851112290bc61a882331a520ac66978361049634841e88057014a078c3e486e901fe34740aa87e70d210a860ac8d2084ff333478c4249861a333420185d90ac903ae696802d070a47041ff85ca81d31a541b583190b1502fe3848d248177147c2a140b9846e34a405c8d35199a090c11e82411a56349c692829518ca426482986e70cea09241058d2320de31fc031838306fa34b4697830d1e7902e62f1840f1a52333428085071a6e348470581590482349402a8243047a34ac6938295208a0bc205bcdff18fd02a61188d26811704c468f4035803e02dc68e80e91a5e00d468f80bd017e022c1ef83dd07ae0f4469c8d371a6234cc25983ab0b0e182c3298fdf1a4209041218d251a561cf43db8c7e81170d9c05d8d2501d234bc05b8d1d0172022c13f8d390a92003c6958235047634a4693879f115a34cc3698723195615bc6988fdd1a59022e1b380bb1a4a03a469780b71a3a02a40458ccd1a520ac411b823101d634e469386a30a92325213fc3670176349405b8d1d0152090c11e8d2b1a4e058415090fc81730d9c05d8d25017234dc01a8d1f016e347405484b31a6201bc13f83991a72090c695816121d50e6613f80351a3e02e469b84b31a6212841b380bb1a4a03a469780b71a3a152400783991a5615fc8cc427f86ce02e469b80b71a3a02a40458ccd1a520ac411b823101d634e4693869d0e5e09fa1b3c0bb1a4a02e469b80e91a5e02dc68e845508be34d41b380a5199a34cc6948501056208dc11884e71a72349c2a48f791cba09fa1b3c0e91a5e02dc68e845f1a6a115405c8d37006a347c1b381551a42140c273812702e10d9e05b8d1d0176349414d84550176349405c8d37006a347c0748d2f003e0d9c036806f1a4e34c411e84b3075634e427785890a92431440e4367816e0fa468e40bb817234dc11c8d27048234e403682331a52333405b8d1d00a608fc69581610d261ccc13f877b0d6e02a405d8d21186e058422a84e709e205b213fc0351a3e03a469784a109661f0469840bb8472349c03682331a52333405b8d1d00a608fc69581610d261ccc1208d39017234dc01a8d1f01d234bc05d845508be34d4281919d09ce34c425087c0817708cc6948ccd016e347411f8d2b02c208e4693806d04fd02e605d8d25047e02e213fc0a9186d02e605d8d250d8a34ac0748d2f015202dc68e80b91d96419c05d8d2502c6014c17890e2817709fc69480e91a5e0d9c69c854901d234bc05b8d1d015208c411a8d271a560a8405d8eca86cf0d9c13fc0b71a3a058c0748d2f08c202a4666827f1a7230dc15ec06d089d09fe66680b71a3a058c0748d2f08c206f62a4812584fe06f41b24035824a00d4694412588ee3d0201acccd08ee34e43868d25016e044c86f8d1d02b603a469780a9003e090c11e8d2b1a4e0a8415e80350aa604941ee83d707a2128469b8d311a660eac2e684ef09d610bc84e44778e1a349405b8d1d02b603a4697854907be1efc6948ccd0d5e0a8423b8d2a8f7f03a4697870d1a4a152405b8d1d02b602a411882351a4e34ac0bc8f4b057a0a84710845508be1efc3578d371a6a1b2c05290511a663bec092470d8d8a1c3405b8d1d047e34ac14b855291b71404273470d81d234bc1ef8ece8d8b33341198d288d5f03a469783df0aa702dc68e806b02b60fa6054906081d303a405b8d1d07d2057223bc235047634a46938ccd0ca90fa62b190d0856302dc68e82351a5608cc1508d2482bb0a6c69240e9816e347400f801706d20dac22a854502ba31fc1258d2100ce05540e880e91a4905760ae8d29199a007c1b5854506d20ac47fa91291f190ac605b8d1d01521154073415d816e3474054801f046608d41188d251a56349c1b4836b08aa151470c80bba0863de205cc0b7056100d6357870d006902de054801f016e02e405d8d1f00d605741f48d39046e090c11e82411a5234ac6938d25199a0af402a85530d8a34bc6258d3708ee34c470183d9209d1b161f48d39048234941218d2b047a349c89083e91a7209046928055016e347c1218d2b047a349c15e8179046e34a4666815d00d602a400f86cb2132418c828907f03f604941eb857d0d89154e1f48d39017602e42a943e987d234a411a8231046634ac6938d2511b61b2c7698545052a)) (q (ReplayFast.packedGroup 6 0x2a40068c7f014a071c82986750da61c3c3918125199a02e469c814906ee34b41be8d350236016c691800709620d94690845501fa34740b18d371fd232d42e986450b7504960298d2500ba34cc05480a5001a31fc6668035012602dc22a80f3051e3ffa054c549015102de09283d707ba34c405b8d36824b017469980a500a6349466681bd015102de02e8d33001a31fc05b83770ace43fc20440b780ba34cc05280531a4a003463f8ccd205202a605c8d38812702940298d25001a02da02ec0a500a634940068c7f22aa34e422780531a4a003463f80a522aa34e48dd80531a4a05e40068c7f06f602940298d25199a40f402982951a49014e05282411a7202a469980531a5e01742a2809280bb003463f80a5199a090469c82391a4e02a469980531a5e0dec02e8d23048e394c01a817d1a5a00b4006812518fd014e0548d330472349c1208d39014a33340068c7f22ae158c6968695005a0e04698816900a504960aa816b0cf9024e123800d18fe394c049405d8056082c8b9805c815308e4693806d047e34ac1208d39014a003463f80a91a5e158c857836b0d2a0c6469883db0afe04940ef8f93051e10b41528d1d02c219aa092cd27199a0a7c69140a98472349c036823f1a56090469c80a5199a003463f805107be04940548d3122360c3c1de8fdd0afa45441a490d7009a1a4469190cb0fa502a611c8d27048234e40528ccd048e15fc05481df03f102a611c8d27048234e42bf8125015202946668247006a07e40bec17d009a15047c9802303720c4c188862704ca182a092c2391a4e02940068c7f1a5a00b41bb812502d333340068c7f03be0174691867d041645d2092c00d18fe34b41bb88f88153090469c83df047208fc69580a5199a003463f85450ac2155c0e881db03ae02a4698811502d234b208ac24b0b7e446a054cd3907be349c0368247001a31fc1c7857f0b26238c48c83771a5a02a4691822f04162312054cccd001a31fc0288035009a150437181b9036e099c10488f505ce40b2049c5d9012633340068c7f02aa0094003802d00561ebc6968d230e4215040be86e9036e082412640938bb20f440068c7f06f6333433a867f0e321d0404940a59a523d340528d331a5204540068c7f0152349c45690530cea08dc11a8d391a560f5434640a9846234a2052cd29022a003463f8c2d185e0f9405c85e718b634e4118840f1a4e08cc6928179014a079c0e28d230d961b4c829802b20c61c3c33a8f2b1a423fa42838d371a6a382c03083831a5a0ef4698857f03ea16e410985e0814b02941198d250462349c0bc85e7017234e408a8255046a082469588ad0d961b3c831876d03ea07cc6988d1f0d2e115434a8d390aaa464c62790e50942137c69b40a59e9a02942f38d2f001a31fc0928d31049634b41bb8d2f014a179c0928d31049634b418080b9015234e2125c3bd0815049669780a5017234e42f3800d18fe0c14092809d1a42092c054c3df05da05e4054424b801a31fc1be840f0a0e34d2092c06f014a02e469c8d2f07be179c08a800d18fe00d40a4837d081e34d42b385071a6e34840ac87cf024a0a3c3eb40a59a5e34cc1e8800d18fe0dec052811504660524692415586f6375a08ac2331a4a04544138d2e822b151408a8d3318b63f8434a83ca823f0f941c083b307fe0c0c6eb85ab0cea1c441ca4115801a31fc08a81e71a4600ac1198d250a8a3f8469683811bae19d4829912d046a34aa08ac2331a4a151411b8d390a9234bc34a81151a66316c7f083ca822b08c405282371a7208cc69285491a5e151434a8d31001a31fc6938053017f3f8469640538afe0f941ed802d07020ecc18183351ab614c485540138d8e19f2008c7cb1a3900361258d21001a34740298155002634cc052801103d6078c0f48d291a4a348c14d8f490d9e426481a8ff50d7a1b9c0718361049e00241f786908023004c69980a5049634840068d1d02aa014c05f8d39002234bc2ad8f3d0d2a0f1c6988d37191e13dc8dc4011802634cc1258d21022a34c40068d1d006a00442308d37023e01ac68f8ef109661cb208fc00d1a3a014c1258d2102aa004c69980a507a241fc833877b0d6e00442308d3708aa02fc69c81151a6205b427884e709da12cc32b8c45023e34aa008c24b1a42003468e80131a6602941e88155054e00441b990271a590a9e15e80bf817e34a40098d33014a092c690800d1a3a055402983d50bb20a9c69782b11a6a371c22f86308563004c1588d32854f004c69980bf1a52092c690800d1a3a055439d8d3709ee0d8435f816b8dd21f2205fc24b1a42004c69980a5001a34740aa8053046e34e41ea8fe500ce348c00d810b017e34bc2db82a6817f004c699835105e20d8a009c00d0496042c0068d1d0e7a34dc0098d29073234bc23081eb017205ac2f390171a72125c49e89390b5e24ea009c0b91a72003468e824b1a421cf469b83e120de348c0aa8053199a004c05f81e3054f349414d8f490ede426469591a920fd02fe006806700360da42db80be8027333405c8d39001a34741258d210e7a34dc1f081551a5e0d7c230801900823b14696856f060234941b281e30a8a1d7414781dc801b46d40068d33017234e4009873d1a6e0f84153906f1a4611541258d2109ea0d9c1cc8d2906c21afc35b86e90ed2317c26e8d270c92) (ReplayFast.packedGroup 6 0x145438944d5867a181426a45558906106c2618e908aa716746d245518c7a18fc4e4416b8c1a16740b545298c1a1b82211c0c30845149e5e585991709143e11c8233045d140600f801b01bd13e62eb8dfb0baa37f2279ca9d0b462aea275c36b1d6d0246048823f06a1137e0269078896321e42588892899f401466e44b185d221ca253cef90f491296272862b222112462d7811e877735943b9860f06520fc424284c509fe04ec1dd448b8c1e18444e7447b99b6403409544778c1e184446644758b3a27e2239cb830b2a2e12237c543017645a2236c87b018a272a227d0b123490a0e24882828893259c58a440385d2193a1ffc2e90f450ff62688b0c81b3033c06c802287d3120484543d78c2e1bba1eac39b234d0f4e2ce917e878f027c75843c180d235221dcc27313d50ece3078d7c874f18ec3c343998b2e1d921cbc5a307710da6311906886cf18ec75c421d8b4a08721b2c5a51ff90d8e5a28b5d09922d4a072c15b01c90d86023830f07820d221afc4b307550d463008f828117022c67f837d06f20dd467e408b81160d441c1837f1a0d0d467d0838519f1022e0458fa2866b17fc3038014866313ec50384a4862b36dc7e4431389923a6a188c79b07ee1dcc6b48a0d09f50bc626482f0861b167c6ce411f8b3e047a182c60f099d0c0e89780f2857b0cb415e906c8603126481082ffa1f20c2422642f185d21f32176c49b20310b9e08c84a6857b431c29a42b18a2a152a045c08b1f6d0a9e2058508854301a40289074853f165c333427f8b920792126c60d0c1e2cea124c5152142458471242139be616420fdc5af010507e6025844883eb08140c641f3855a076e11f82ae83af1394215848883a322fc2bc89a4839316940c9877f0dd60cc20e3c47f221107166f38b4106562e120e0c483098641720dec51f006a02ec6f78045044601fa0dbc61b0e9e1e242f7417982f2248c48f81790652245a0bec04b019505e67b4891e82d718fc3cd41698c5219720b2c2e915a500de4d5903b006d017e0f8805e82bb1ecc2f9853482b309942938528802b00541b6415593c6283a0a4c021040e08f4424412d873e02c2092c01d002e06da08fc3f50bb904762e0865a82370cfc228411584ca03ae06b828c817f012401f810c81730efc1d340b789862fc2054cbf51aea3002052c1930db5024e00f83a28123180430482ac811b0d642a8408b99fe0e0468440838b3a14542ee8dc50a69017e2ca89e680bb16ac2ee405383e2460201ac39f0b2100ce03f83ca8023181c2ff82aa801f0f4c0b2877a801b0efc041801b0749002e1df8084800f0f04670400580a6349400580051a3a0584695823b1a4e00cc33a905303810016008800f1a6601740038d2f00a634940068c7f006a03cc14780330cea414c63281c3038e349c002854522da1a0c6988d2d047a047c69c40338022003c69980071a5e003463f8033117500460078d33000e34bc0068c7f014a014c6928ccd002234ac11d8d2700be151445690530cea022c23686848117003463f80531a4a003c69980071a5e0044695823b1a4e017c2a288ad20a619d40198d2d001634740b18d3708de11a4731847a80bf0044695800b001e34cc0038d2f001a31fc052805f1a3a058c69b84691a6a3f84075405f801e34cc02e80071a5e0294666800d18fe11b423a8d351a6e0e14279869504fe34c439f83fd04923142008c00b000e34bc0b081650021002e0078d3300ba02940298d25001a31fc666808b1a4e0234696802d070200cc02f86750016414c0e1823b052a34aa046c0071a5e0c340458d27001e34cc0038d2f014a0dac11d83691a5608f40e4408b801e34cc02e80071a5e02940298d25001a31fc666805100da195483f8545212a02fc019c02d0702375a007c0b9000e34bc0068c7f014a333404585451fc234b4016800f20aa1cc2007c0071a5e022c2a2836b05fe0dbc0078d311a720234019823b1a4e15fc02e80350f860e5425083ad0812024469b815902be348468f81430259024623a85051959022e0078d311a72001c697808d006608ec693857f00a634940bc805d006a22b436586d320c61cbc38781fb0b720aec2e9840b075a0e5c250811d011502360078d3100de02340528ccd001e34c4037800d18fe014402e80071a5e15147f08d2d005a4162046c05d014a014c7998d24806734ac0b0816502ae347469b8d21006611d47f48505091e13b2007c0071a5e1a542a28053000e34bc05282471a7202341228d2b062a01746928ccd006a1a5c7fb8455001e34742398475031219840118025011a34ac0038d2f0d2e01740528ccd00a6349422a800f1a3a11d469b864902ca0c540068c7f00a2416489487e90eda1562046c0071a5e0c5402e800d18fe02940298d25199a08ec69383690d2a151408a88ad0caa34b4829802d0cea451c1c18d3508da463c68e81631a6d01760038d2f011a017469c83db0b9501760038d2f011a34e41ed8d31014a014c6928ccd001a31fc02e8e9d1a5608ec3178696811b02940298d25199a003463f805d1d3a46ea02ec0071a5e00d404680f308ea382c69b4007806a001c0488093016e115404680f2800f014c692805d1a6602a4052800d18fe333401a814906fa34d40928007051e046c68e80f308d603f41508d368237001c029815c800f014c692805d1a66))))) (q (q (q (ReplayFast.packedGroup 6 0xcfe2138fcd01b20cfc2294721a3061132068c0d10045049616e812484e309c487341598862056238fc63b15710a0e20980c5050610fa38cd1a509cd1b860d481148d8b41cc30545fd8b4a21ba2ccc363098e13445a34593871e4692253c119094d160e1d4916f16d9059651e816514f106260c482068b0318346b1455989ce4442176c6e3051902c67f5849d016109fe4c4819313d1035676b82ed01aa126c0b784530a22142c02383c31c5e1b12058c391158602c4126839715962b442ce910f159209fc43f82d7139a03143e3874b0dba33a4562431d863a16421d4c5a50b3a263213fc2db01630e4405841d784b6104c30d8515076505ae1978ac081632b0c56885590b020ea453c80b1049a0e5c7f5847d15962b242ce816b0f721f1c3b987830e96160c4b6827f11f215c4566869306ce0c8456781d70b3237bc562841100fe035c2ce87b90f06145462c861b031e3f5c12b828c8b0721fc16e89cd094a031436e8ac48b032b44170824d072e45bc56587b90f060b7c13f455981620e2e310838a8113022425d43a995a215642ce80b1049a0e5c1d484c109c61e6c3b9858116462ce48cf901e8b030e5c12680b10752138c2ac859d09ca1ecc3a38ac11592412c8848ac487530934058855907520e5c2ce91330b521e6c3d48ac1023e2b222acc0b1049a0e5c59d8b6d1656160c3cd87730ab2130427184e516be2d2423f901e8ab30e5c595858316da1e6c3d491330b520ea408f8b5e8753127c27182a687470cbc2ce85fd0ee61ea480f8a5d023d02c605883918af223e2183c49f1f5505a611e823b0cb502c656180b1049a29e40b4830715a22b2c8b783970f721e0c13fc62112da27340c991370a6e1c145678513159a3fac13f85c921da125c34b4307958e2b4412681691596093418381190b3a10541cb87bb05ce1be4260904705ca44fc4e6430785c221fa0b4cac715962b442ce8415072e1ee43dd878320221be40b4811905ce0a4c260838f2266411c2d482e51ad20b0c1f285f9060e14d20b4c2df10fd04ee4ff858081632b045618169049a2b2c0588ac7065e168c09d83a30ada2dc2058c621023a08ec0588629229d0c767b1860a82d32b0418e824d02d20e4459b8b270dc22d621c8c169072204ec561439182d20c745d08b3f0e3610541cb919f1a7d05a618e8ba10752093459d8b6b16aa0e4420a8b6d072e15644c58fdb0df21e4c08c84c11ba622540b48b6887532a4c5478a8b151a04ee19783911bca297409d416982d207c4170898687470e5c8ca431d8b26400c1d1831d0e320ea456047198b9243bc387c23f2029164e38c8ac10b260ea61cb870f15962b0c2c1832f233e0ea22c9c5250b92164a38cc23b0b9a4052387cb55166e2d6c5ab8b270d25160e2cf85a316d90e5e1cb863915a50e5e38f862120ca18842c183970239160e310870f0b061cec26084e30e321c8416d89cd0e6645343208ac9158221fc5128ac3018a285a399c2db0a3e1ccc0de4721a29a2b0c1cb90150b92160c39082d90e32273456885f512da2b2c566887f0326031462c90c7087d1cee1cb90468e6700d41a08205059a10ca396c43122be008a391c0710c151c8616d85828e3f18ec567438b89c60e2c2718658872f090c2c1863b159e1c3c7f58713072e2b0238ed127218e44221cbc63b159e160c2f982db05b20b5c164887f12da27348a8858f00e62b2c1c78193072e12741978ac28e330b5c2c14713873e0b242c74711833e20d429584328e1f18f456346298a560e8a2c1c63f14f105a631481690cb20b942d482c10bf2160a386c33708950d761ae8c348e130ddc78a46ef8a323b6a375c41306091b9e1bb8ec68da70cb428a906d0d97431c7c746c78c121142362ccc102a1195632a8e388d771d242ce86ba8d7f168c28a91248d7714546a946b79e1238ca357cf091c660a54711405d8b2a0172351c6551c6d1a4e30690b2881b046420646919cd20a6c70b468d8d1a2a241fa8a948d1b0fc41fb8a9c8d0b041c8138452869f167c6d4413b812e0d3c2c0413982761d3209ac135027204dc6f14135800a04d46b5413b994604ec09a8d448b7726dc2dd8a188cff01ac4af466b9f9a1142333c2e9150d10b621690848cbb117c22e8f668cab1954230845d1f0d19567c4845f1f35194e13282ac8c63106c56f44338c1610c62198431004517be32d84ee815f02bc835438b84861972055c62720ca44bc4448ce9110a18ac441841310fe02ac446856d11220fdc1c58ea7146e1d14449877309f615ac260888b230e0e64447438b865a17ba055c0ab112215e442740aba25e222467488850c56220c43f835908260a3c1fb856106420cb4194888b110218bc44980ab0f223a2430d84c1098644cc44385a9037a152c28c888e8157186c209872b0e961d543bc86dd08ce02ac1c5462f87d21f7c515462b8c4e36e22f7c56b11150e2e30d887f07ee0d6427f838b2176119a2f0c59f06560eda2ebc52d03fe16322eaca1b1821172e11d82aa825304a421980c085a70b4c66d45c1965a2e041968b948b7f3b546bb820d1db916ee51484d1141d16e64318c088b6f131c2618b508b33402c50884888aff14ac1d085928afb37c46fb85d91be915be03680691b0d159e22d845d1c6515961e48f2507891586240900722960e1a2adc77109f515662cf87ba8aaf) (q (ReplayFast.packedGroup 6 0x10542fd498b94820ba453e4987979e41ec5e649198c723d4a43cc98d13151b0e10189aa8cef18e431e8bb483072b0c565818307430e8429e4305872e11f424b8443060a104c592832f16910e864f18c59065e170218fc9190051065e1d0831e82ef18342948bc521662f2a08cc1191545044e2248a1102360594541860d065a359c3c287810e9611042fa87b280eb00ac03086770d86065c03a81771e1e08e479c405f90d22af43d986430f721e34381879902262da45b58a8f130e017c5b64113822621e21cacbfb1fda1fcc1ca832d0a2a2f124b5cc69049a308c1c18c608f9718343d98bfb1fda1e0438d888c8e6f218450b8a8283e3183c62a81f1177d1a5e3e58a3e8a2f145c5fd83948a2f18343d987810fe61c1428b88b3181622341dd8b9c858b183c1628c668bc3174443f896d1dd23ce41088da280a72af430686430e061f1c39b87b30f02014c48b85e11b32359c7bd852907622e7205bc6070c121a5c05b836c8d4b05942248a830d4a283a449c4e90c1a1ecc3e387810e6e17841b1895f1efd17862f089171ace2e3a43ec7b30e8e224a039c6390c7e30c443e8a9f00e625aa50cc5a5142f14543f94a139dce36847aa8d511ff128462ce85a314b22e8c1748a9c941f145429a8557140f0cb456a46a58f061a924ffcf9519ea0dec7c349c99fda1122133c267211205244e447f38c1a1fca4f5ccf506ee3e1a4f3c23903d9278e29e8705065e2e7a4e4c607135642224dbc3d5004526b61d091a493570e742c849978c1a183c5e0410f8b56043a4c9c4ed097126464c885a10b3e16744c94991932226e42d38b989323168c2d28996931b1d6c5fe84c317dd262e3ad8c0e872b2dac5b88b7722b62de2001c3950005259e54d8a55172e264c6d98b9a92c7294443d8b3f1b262a2a4afcb2916711a4634889b8929f29a45598c05135a364c60446918d2229c23d7c7af178125365db8329171924e6195832d1321245e195832d16f9226648b8b768d23307c5e08c1b1b662aea08cca5f1762226408c86908e132dec59983f516cd0ace01484bf05360acc38446e58dca24e41bb83811f091b967bd8ced06f63dda09bcc8719060ddc6a680050dca04dc6e749279cb2084a372cddd06ee377a2dfcc850b7e0e041bd8f591e761b9477545bf990a33ac67186e50b7d24862cb8595129d0fc649083f107ee249a490c94907e6248249cccef06e633ca48cc29b097f38ec25f891882bf057c0b18c9a92333b94650487f923221fa34fc0bb21721a7a3b7c29b0edd004e0098074924b34047898d0a924701c42c647d180960d2a384c29b0e110ace72682b30dea19ec0cd8d850702362a383c5410fa116662cc829b052a38da2ccc7071e1900a601485988fa337b41a54709856639343798c9d0fa232ba2dbd05b1af116663848cd686c716641b185b716cd1c26668837319a500a6014838106f63c42014c7091e35009e0148027000924665ba89188ec7331466a44bf87020ddc72140b78ec612fa054c0b70151247e303831e83e32a940f8899a9233425c5bd40a997be304c26880a8816f35d405b80a8922f2dec5a08a53152a36cc4c648f591ea2d3459f847f16c523d647a905f09022f7247acbad1775238e5a68b3f16f21b345b148cd865a2fdc83647638ec60c7a462c60f0f721e0c19685350bee34fa43fcf6b16f11e565cb8be516d621fc1f983290ac104ee1ac8560812f1dfc3ca813b012d22ee55d86ef156d22b605889ee8d8f090432d448d8d8e0a32214c48d085121b613582690a860ce41a08022867f468419f833c8f0f082c43644298936114c21486850f0d18c67b786308853126c226810d085203ca44ac63b0a2e40da449cae315e22b2c5098ad68f8325342ce895689c70fc44fc42c596fe0fd45db411391162a043df87c104c20b041628b1505ca044c08c8afb22d6138c707488f9496293a446cbc51706155c59f459b8b3616544bd488792de2ba4572805f14f501761fb805c910b0fdc5c6487f982a0d645b5487b81622d0a43cca7114da29bc3778a64862f0db418b844a90e716746b3487180563caa437c0b116dd0bce31d82f282bb18340ae41c18c7a07023d0c6390f4121b604f90da8cdf18443374867a1ee0f02377c61b0ddd111e7d48f5f0bb23eba1a3c60b20ee111c1a348638c1210a421388350519218622485a512c5211e196832b1531046e7ec8aea80a726cc6088a6b1826014c55a40d18c12387413480d102364222318c63115b90b9e20d84d105cd1f2e3e58aea904f1654492410f8b5a3062059c1110166043a3f4c259147516e643885b88faf03144ec47d39b9245f46448e548f9f18fc31d88f4825309d409447cb92de29ec0298ae6853f0a7c4238b108f93218443347c38c7218ec45b47c192ea2c440298a808f7f25d458881f115011ede2fa843c8f5f0ca45cc452785ae0bf2239c4730b3e149a3cfc63f0c762a123aec60703e510be217875c8f3b0bec2e38e34834310a40d047918faa0f5a0d6c6390c7630820d0c1ad0342008a06ccfcd01b11e1e81381108ee30f3416f807e81b30364886476f9b7e346c72891451d451db611c82410b191d961208de08ebb18cc874475b90da2c1a3a6c0c506091d0638a90488e3f18fc38f45b98b722fca39ec4250c15037607e82ae81a30374068473b867e1134225833701b1) (ReplayFast.packedGroup 6 0xe5402f40d1857202bc14281a9035615c402982d705fa0b7418c82c309260af41a481e90ca203444f542c381960b0c1a242b9815e0a2c02984990cf1085624c8452815f014c15c8053092615c40578683064215dc16b82fd05ba0b7c0258119157a21a406d83450fa20af400f814907aa127c09581f100fe017c10a810103d6284c18283af094d085615e88690ba20bf418484ef042a0b1428384a70609141e2e884810ace261c7cf44a7957a14a48598bea860b2af418283af890205da182cbf114ce227c55584a717a90b1667a8f871c6e36847ce83df0f8904662bb82dd05ae036c08c8344815f014c15c8571015e174402984930aee0b5c17e82dd05be0b1415e830510ca03dc08083af020a0dbc0f181eb0d56284c20583ad0a2e0dd47c586b7111d0c1616b82df05ba15c42bb805309260b1415e80af05fa0c141b785870a0e25ac328859300bd19467bb8ced06fa3df22c9c5d101a20cb44c38f9c8b0f014c249907d0693127c02940af80a602bc15cc28d0c063f42057c053092615dc2b882d705fa0b7416f8287058a0af41a48865015e0f2c20583ae815f040407b886509e21a5415c83af020a102c1d681e303d61aac509851706ea3d446cd8e871c661adc75a8099015d145e7bb8f811dc236647428eb300ae1a021d7c101093e144215cc695007a161c15c849f019a224c0118a1108150e8611c8a4a869328ec1d785ff1fa10af62248a83023621844c5851505790b1624c8686857308f40e5818c8233286c3e841138cf61bd415c40d187060dd467740738656281a029c2d705ba014c0c7828b033e06ac0d48073040e15c4068811902260bf42e886910f7e043c588411390d22af41ca407380e6014c14281a903560b7416f82d70226071e0e380cb05870d2c2ff8a10838f01fc8b2411982ca1124541811b10c21c1419689c90f0a18e42fa874b0aea2c32089c053033e06a414580d19f9a2572039c0530356067c0c782d705fa0b7416f8407132201cc55e82070ae217440688113068a145c3488acb129e1c2c1fb896706523dea089c05303560a2c0cf81a9050a19ac1a48fcd20ee18d422640d18e6e1122039c2dd00a606ac4c882df2262101c0d4819f0516063c16b82fd0ae201d433580d100e60b143d987810632278c56583a1158503464c8816508922a0c352811b141e18e431f8ce90f0a2c3454f8aad0e96071a03ac349216242e4295821280a7014c089828d0c0e21b41618113051a15c42e886030c120b5c16e818905fa01d40f581e3048901d6089828d0c06014c06882c30ae2174416b82fd05be0b7455e81190c1206240f8886904d609e42c9889910fe1e6c7748cf71e721ea445780748b27164c190812b157a18dc23e88690f761ecc37c874719d2264c34b88c51e163a9c5e8459385fa2af408c8ce9081e0c1208cd06502310b0e089828d0c0e014c16e82df04ce0b0c258ca3b075f163486e89e6858721940209164822715dc2b8811305ae2af406d8ce90186014c17e82dd05be21a416183af06421f441ea81490ca207c43d98747088210542098f9717a642cc5e843af80a60b7416f83af10ca45921d7c2d70ae233a406d8113157a0b7443482c30186014c17e840f078a0c141c7887f11c61f9456542c382ca262c224811b09022312089c0db00a60b5c16e82df019a035c038811310ca459450882c28227035c066811300e20e9e86e81ec858715dc3e8411982ca112408d88611189044e11c82411245014e16e82df05ae15dc2b8899102322af42e88113051a182412b860304d618dc0c4849d068a1a9467480531452164c1d7405393222af417e84070d4a0b143dd87890df23f4c1a2830510ca041c8d18cf10586014c3488aa915c622ec3ca4053880e014c48f868d1ef5044e2b8811905ba15dc16b80c319d2036c08984b11132238c4b68acb10fe0e9a258c2d70ae215dc06180db02260d14674840705fa0c14082836f11250c161b786e482330b742bb89910ae2101c16b82fd05be33a42588119051a1824303826b02e2021409580731a1e264c4938451060a0b1630682c5132d0c163dd8fd32345046616b82df05ba15dc2b88ce90962264417e80c301b60d1408c8397049a2b2c56187b30e8e0c144d4904b159126a61cb8f7d0dd60cbc59241198aee036c1a282d705be0b742b88ce90962101c17e80cd023200841b686e5020a224e7e588931ef60de47bb489386ea0dfc7c241198aee036c1a282df05ae0b742b88ce90962264420382fd01ae021c038807306de1b940b890dd01ee04140f186ab09da084c509872d13520e3c5de8119112612045ec44b1896205944c58a8306b22944146826b06de05c4042812b190d294606180db02250c6634a836b0632084a525c23103d928ee11b824103d928de27090c28f7f1efc79c46d98a2a152c36c85368e172a945e18bbf0e16266a328c2fd03e221a44c3865092c7258c5a04987930e4234709496392c6260248fc32d108e0cac49c820f17051c6e304891e875f0bf4203887f14523e647c08f3915862b2c38d83af1cb625fa514c16505fa21fc5618acb0fca3e041978b2e944b06ac05d44398f72131469f87830871194655e879b0fb22bac5d38650943714ac508c149135517ee55885fa93c707a437241f18c1a07c24c5c98b15f126360f4808a8bf72e2c5eb8baf17d2))) (q (q (ReplayFast.packedGroup 6 0x167456b4093882a24d2043c41f066501e619786be80a718f431f8968805f15c467482d705be01e4029809501b6033431386e105ba09942bb802f0126189c043409580a6189c13282dd00f20252049c1cd136e024a04ac577005e146c0cf81a90586032c04a80f080a701e42bb802f00a615e47f5862101d60e9c1ea81c705ba06ac0fc80d7081e1dc20e3c577033e06a4218852f213d06ae02980eb005e0e9c1ea828d058a1562075d10f00a501e601780eb05ba286c31381ab051601e20d5c6270a3603c60ef8271106903ae16e8053005e03ac143828504ce019418e40eb80a6443c8a685790aee00bc0e381a901d5024e06580930046025670f8032812700842294075885a150a017c2df005d017e1f98884805f0b5c03a802f00a6189c02f80f1039e025202fc02f00a6189c2bb807504ca017c0498269033e06a421882bd0865024e029862704ca146c0cf81a903be10c4157860b024245a202fc02f00be0a2c049405f80ea00bc02982650c4e005416e85770af2264428d805f031e067c0d49131069a408423e81df03d210c415782ab0c16038409082e50a2612e42608cb5035614dc3be87f30e9e18e431f85ed0bea119455641ab83560a243e6860f0bd637ac5d442898c2e18545f141ab90de04dc45840f180a60994706842b0a36067c0d580f10e821bc48d240f180a6146c0e780f0849b0d6436c407599d201d204ac053010f0a2c1824075805e014c8108075005e014c14482650c4e03e40ef82ae80eb00bc029857900ea0a24159912f0aee0d1416e89950c4e46240618ab104ca0a3c13c83052042078c23e80f9055a0b9404a82ed010e1e6c43e87d9038a31743ad8d191ec1021e043824c85db265455885fb0dd62baa04ac5d1012a13144c342b381b60a2204acd03012a369a144c075005e014c13282dd051e09e428d819f035606a48988627204200540ef81e9055e0484161834501ba02ac6418137056a009c37b407580ea0a2c134c02f0127014c3138079839e0c1203ac02f00a6146c13281a90c4e077c155823b0486248c049858e80bf014c176851b033e06a403a805e805f33a416e802f1fd604141b785770162036c1a2910f0af2101c134847d00f22e840438ba107761eec3dc88c50f261e0c443888c810f18341dd407985ba00bc06d8577221e0dbc7f58579080e02c41a2810500f203e43109189019a035c13c808705121c42134c63f1502211c0bbcc2518da0dec63540878742141c35582b280f3443c2e68268805f00bc1328348805f021c16e84b10632265403c910f016200bc0c7855f0f3e1f2a017c08705ba18840b48feb08fa12c418c8079221e0d140588579132a156479081070abe00bc0e2832d12720cac5c18367170100be29481770c7e311c6208c39186600bc62b4177918a05da2afc9950e3e0eee4458ae3160a0eec56b4559851a09ac2a6c0f308a305c40844079884a01e42de4319835616c4304860704d6150c4b291a4858b0194844426989ce44ca043c08704d2146c0ef86e10c5a09c418c408784d20b7417682c50a361b8404382650c5a04bc7f5836f03d2077c1a280b101ba0e8e09b80aa858b1b843168265058a114439e42c584ca0b12134d14d0aee0dbc1a284b1074601940f4828d0c0e09a41358197832e008a1d1d10f0af23fac1b78577229a0d14058817108fa0b74084831d0f7a44c409b88831112220444583a3112112c688783a78c42156218ec28d0c06181c28383a6858b0a340cf81a9058a12c418e84518c0a14ac2af42c58c0217fc22890b121720b121a6c1a9069a0c6228bcd4d1bb20012283c23f0d8d12c611d85cd0bde1982253c58d0c52163a246cc070b462e42229c7ad131d0bb60d5851b144a012c06d80cd13ee0bb434f444f9b8236546498dbb1b5a45546bf442da0ee330a078c1a9033e0994319842d055e14ac07888348877170c2c641978862065a1d7c0711422008a176c239047608c417682a8860b0994155851b046a0c121cad15b22c61b6a1a4c62d05f6429218cc19f086226b441a4305855e0bb607b81ec858b17342c542c390c619ac305871505d90af6378918a857314542a642158a4a15a20f8c59d0b4a26fa0c1c9910f3505265578b0c823318348ca4113997a3afc1c086e681a301f402740af8c72231203cd031089d014e2bc805280c316942ce89b280bf1234228819f03523f32029c2d705fa014c2b8805f02ca01842bb8493015e034424f86370c02180c226828d035207a408680790695034616e82df05ae0a2c02580db068a1f4403f81490bc102be2bb82dd05ae046424f86370c02180c226828d03520b0a030c2d700be05942b8805305fa0b7416f857700c2063c14581a9042a127c31b85ff0c2602bc2e890bf10fe258c7c08e0108763e72057c2150b06059403f80af0b5216340f7824d02ca2b2c1cb86430fe61c0c2fc851505822a42057c24d0b060e5c05783e51ad20e5c3268b7a815f09342c18397079a060a030c05f05ba0b5c0b2857105fa0b7c13c80af0ba221fc7748f81007225b40308cf710ca07ac6d182171ead01860898060815f017c16e85770b060b5c0b28053069218dc30086030c26112c146824d015e040428584c10f9a2b4a057c6370bfe12c202fc57100a60b5c17e82dd05be02bc0c7819f03560ae40688abd10d2081c24982bd03e2) (ReplayFast.packedGroup 6 0x2b842ce86270c1a07141fb80831fd611f418885f31f1e1e143bf87790f5213ec50685dc810707141fb85290b3a18340d380ef092e2b940fd8083232a2f342d48677032a325a0e2c3970d262cf20d3c3f7034e07ec57241bfa10e21ca0d3c3f717922ebc43984831b6e3f1a0cac52b09d5060e21c85f30bea143429d41778a2a183429a91950f0a17d485a416b8c1a14d429c864104f61ce2075c5f71f1d039e2f985f5072e1b2c2ba4079890a01e46b385f50ab21e1203cc60d098a0a0421c40738c7216bc3c840538c56014c0e28571065e1674306853100e60e5c4af87b90ce605ac591849110f501c650e86ee80a7014c03c84070c5600bc29886410b3a168c2178349170a2cc424280711fd60b6424b8571069a2e240eb80ea80e316742d18b310c562e142428831105e14c45d0802f069219041a2828f066615c407585150c2a110c3a88085171203bc24b841f1c7e039c77781a7131a01c434a821281cf06540c8827b0766105c20c8efd01cd021624284130992408a03cc627080e14c4315834500f23fac058847d092e15c41b7808502ee078c0fa40798c5615c467484070a620d140c181bf00f23fb20dfc639072e07fc6364079805e18343d987470f7219cc39a87830d2614a429a85130bee06fc47a81d308820a0403c41d397020bb459e41bf8a6a17dc289843d0aaa2cf41768bc48307101c2988345014a18e41cb8c6d1faa304a052c60d0f721ecc3c187471ace2dcc5f69007178d014e029902080f32bfc51140538c56014c24b853100f202c431681d308fa162c1b781e300e607b203cc49703a606fc23e85310b1600bc30681e3030607141978515014a0e5c3f987b30f761d1c7e9823703260b1403c89de846f260c4c0910912fd029649c832d06562e1c05289f0830708dc1b78182846f18341cb9195131217f44f44183880e14c41a2860d02ee46543dc88c50f062814757899c80a7125c0298531016211f4315857103ea01cc1b78531016218b420383450b16060a0fac0ff05f60aa20f6c5310162101c1a2818382ee02163069195118a2f1c1888bb880a7125c3158053005e11f429883450b16183431a8571010a0414432810701fe0aa41a89135055e0b9412f82d30306145c11b86711ace46543c286390c7e1cac18240858c5615c431a802f0a62162c04281ed031e07d419781830a2a0b943f98ffb087507d6689872508fa3fb431c82bc810b18ac31a82710ae200bc02985310b1602140f3824704da3fec15780dd05ca03e40fa8183830618e41cb831d1b69060e1978515038a183429881830f721fcc3ec878318ba0d3c18e8193133107d62988345009e005420381f502ee0e5a0fac531068a18347f68593232a07d403887230ce210cc7e78516848f02141238271005e11f4298858b046a04ac15480f901fa0aac0e2832f087611d428a87830ce61fcc2ef85af069e2be457582810dd50aae29883450a2e02aa029c62b00a601940828f21020e03fc298858b092e054489a8351005e183431a857104be09c4157813109da09bc25b872d071e2af43dc87cb0b261eec3cc81c5065e3f4c6e9847880a714c42c5862b00a607b40c784970ae20aac19787050f060b6c23ac60d0f7210ee31c863f063a11d2155c47d05b608de29e87850e563fb431c863f060a2c6a029c1e70c6a15c402982352039014e315843b0a620b6c11a8011005e091c2c5860d046e014c55882ab0f521f643d981c5065e1e042ef87050b56437423c42ab88762ac42b48592846f08dc315843b048e14c42c5802f0c1a0b6c4c9823505520aac07c82310b4e41cc2d881c50afe01cc55e879b10fe3fba2d8c2370afe2af42c9c60d0f9614a42c945a78a620d140a3804e865f14c419785c0887708d48124203840610ea2c9c7d508f327640c989c108f2270a2c5c5791321161e30686d688f326f44d88a2b134507263bf81c908f23aba2c1c5a51171110e3bf8745087a110c2fb8eac856316a41584569a1ba08d4008455f8a62197a2acc74b0ae9155629a8d670bee10f45c0432f865e2b921a5c041069515460dd817f18ed14de86c8130840b21242c68205004512262448da489e7126c28840978b52025a258c59d0b4a2582029c60d0f36344c2a8819300a512a631c863d1285123612d87e884e709cc0fa448984f61fca23ac8471511114e31c8a16885f1674246442b869228bc2cf89f2884f096c141431d8a620c720fac52d03e9107e00f842e882b14ac36143bb8a5626aa1dbc4270e190bc630b82f0835706ac63a43a18c7a15520adc15b0cfd0d9e08086848627185c189434f93f628d42ab88ac869b167427943498b4611d2199c5a30b3a2e8a18ec32f065621ea18cc91712990c1654b8aad153e404c55f42ed869e0edc2d49140857b0af459041cf8e8a073a088c0df02210b165058a0913fa28ac50042c391de23c447588e91f9223ca15ecb1b15b62b4c8098af885130a244b085a713f10ace1c784a88513167c2d0895a850f0b9486041ff87ee2d9c1f98b92817b336c4c94035873e325c01a81ff004610c425e8489017a40020b2c98b02ca0d6454142859e7e045c117426981e60432133c6030c1228da0fcc39f0425073e3db879a839b24843e041c7864a10ca0d5c02f1d9906a62e6858e833f04dc47c40f1891a167c5c640eb973e168c60b40958b3e)) (q (ReplayFast.packedGroup 6 0x1bca136c60f0c22278212fc4fb0da24282126c639010621ac82e42378f8e35a43b385a90b5620e41598b1e83ff18e4041887920b907d667480390c562c1401c8acb0af200e42b88b13007207d42d089bb133626d431789a083eb00e40f8817d03ea18e458a41f587ee417458a84c915e107c6242904c83db166c4bc85a11639076e30888d2809f013c19241919162064451841d98c1e18444fe89d914022824502807113c102f630480bc838b183c0e241d783fe261c5d38918838b18442f841c186720d0483941a98c4e0d0c222833b0d8906562d78c1c832303145e1417d8c1e18445014039a25e00e20b5c93b02d6255a030c4a91256215449488ed05ce24ca01cc06105ba00e20acc0b115a5045613281db0ca500e601c862b02b215b4674811515c2251449b88d1122a145430d841320da0cb40ca4115807223e431581590ada33a4313863708fa045401c828f02fa241c02288fe82fb0cb40be88cf11b2074446a417d865a110c39287510f1605f449e895508260d6430d913d0a2a3f1c1c484670a9e132c1fc904082fb0cb42218751120e021447f415999d218ac030803903ae05644968937122a2524196906d0b3a1d243a3815d8f0605720acc0390a6204540be81590162064446b893b20da05ac3a189570df217248c882d9202a07bc14388f6832314c40e280b082b305f40ac891d038a25620c1c59d01ce01e20acc17d02b2242a0bec47f090a244a0acc1c111f1045601c88fc815f039c69f40799a7e17dc2c0406180f214c40578feb05ae11f4058862b0072018408a856d15c223c40c88948822b33a431581a90a6215ec7f58ce90c560994313818f0a3603e4157875d0472453c0f8406180f214c40578feb05ae11f40588ce90c56189c306811502b215b40be81f50c1a2ba40308a7a82fb21a44c88525230e172464b84e682b314c401c879d0af5045603c8531015e3fac16b847d04ca02c4674862b05be09e431380390c1a063c28d8115019a05f407c8105055e08e40c1856d232207642ae856304aa21a40ac9133076a236c18887ad0b7e25ea0c1c627055e08e47f5847d0a6202c401c857b0eba453c12685a50f9e231447e40af8c56189c01c863708fa02ba03cc0390c4e08dc31581830ada33a40f68078849b25bc4bb804512e107b629880b10c6e11f412f85a504d901e603c81a992e616940f64079849a01e42d2896f12ee25f40d4897080f309ec19688cd13a201e4579427b95d6114c57240af91f2160c057426d91fa233447f41838072189c0c1863683db2b2457088cd15dd060e23e81ed0c1a23f40c1826391fa0cb447c425f917e230c02288bc849b0e5c4b68a191599091e89f86a1218102be48680af11f908de01c855e83ff185430b8baa83eb0cb40c141f1925a251c49b816b122907b62ce85a5118d075e01c8dcc83a7064c12641c581c60cb407340a58c3602920e0c63901c506a619681d0808b0cb402241a786560c542ab41918c7e038a01cd12f007105ae20984810ebd038e2ce88c4810f16741fb84fb0f621772030c63f0621014e31c8ede807315e401c404586b2186c753900f0e9213043c782b10cb100e6674857100c2014c315802f008a038c2ce8039065a0e5c0b58b61168e2794209861b010d05ae566816b158900e657083ad15ca06441cb8b3510562784414803883231834313859d15ca0fdc0c88083175e3fac23e83110c7e0b64550419187ee1834313859d15ca0d64241807315d60dbc188840f18e1038e03080e30c562ba2075cdef073e08940d440458c5601842b880eb0b3a189c0178531008a0cb4058839703222d845a389e5130a2d9c209861b03260e5412b858683230e5c2ce860d0f721e0c5668c5917fe05ae1cb85310162167430684130c3601cc04389ee808b18ac02980610ae22b840758321005e273c56e8ae50a2a1674306853100e621ec1ac83f700e207044b78adf15ce064c1b78def073e1fcc62480450aa101c6038805c81df103c80540eb95d2038e1968ad0810f145424440398a2a186c2ce87f30072064413d8553083a021a052c41304fa1baa041c6390b5e35a2030cce90c56020c2b88061005e02942ce80e301d61a4c31f83970da60b6455340eb96c2288c5ed84130902401c46287490e9617cc2f6816a81c7167430680e70d261f1c3d9874b0f0203ac2ba843d08fe2d2a052c0830ae200bc0528b6517be303451384130c36401c28a8194814b00bc31580830ae20184298828f163214540778feb016211f417080a50c82069c15a8a150de60b64209861b06b2401c0bb869b1396403c3a1826309961d3c0718466834f14540d385390f0a1d2c803913b113d069e13d8af702ef104c30d83b2814b00bc05281770c7e0b6423640ef8a2a03bc30a81c513da2d3c209847f034d07160e881c514290746242861506b2132480741c5890a110c3a8808515ed03be28a8b7b14722fc4209861b032a401a030cce9005e0184077859d0c1a071443991950f0a18e42fa83970e9610f4369847d1fd62f820e2cb6114462f6c4d78193119903be017859d0c1a039c3d987470f721e0c3498fed1f1e09fc2fb857480c300bc07785a500c212c41d481f103a2121428a84130c36069e75381958e921d2c0b5c78302d503be05285f30bea0e5c29a87850e96401c2ba8bde8107014c315857115d2) (ReplayFast.packedGroup 6 0xe414780fd004e011c09182a308ee411c260807315920e5c487830d123501ce1f88061920e23f409d88fe804f320c01380b880b711dc426885110a6217442c863f0b3e0c42027c23f04824052012c6270c6e020c16c862702e20094041808d0c56013c3ae8543035e0344280906f0211013e011804f2226020c007808d0c56008c012804f00b6048407c80ff01c211f4203854301760cd400885d1157a0764172823509da242c413846f00c209ec049807280b70484889846f0eca0714276836f157a090407c80ff08fa0aac413806104f6024c0ff404f824203e407f80ed001e189c0b8847d004a020c046862b004602a405e804f031e06bc02d81c704ae02dc055813711fa244c14188ca80b7101c14781c50156174464187d3004e089c11083c700b619d433d90530dea319415a8287018a11cc0eb8932809f013c2a140bd824203e407f80ed001e05c423e80250046020c046862b0a3e0dbc05d81af032e242c0558ab1026e09b45648363061a243a054c12101f203fc076862702e211f40128083011a18ac0118765054a143c55e8015035e02ac1928433026e07140528ad0804b189c31b808305b2003c3158023099e05c4012805fa04e0422012c1710c56008c02f822b024240143138083011a02a401280bd038d0096267820900720a3c01281af015602e63e9813902ea066436090530385017e23e8ccf00bd02a615286e30a1d017e558800f011a18ac0118683064211dc02f85d10556209c03080931a7d017e28f89268047189c041800f011a18ac0e0902100be008c82b854301a2140405c8171015102e616c83d50a86376c36f831b036d02965678ac3159a2b144e685950a32029202fc00f011a189c0e080830c56008c82b854301a214040b8805f01530864084405f801e189c041808d0c56008c82b80d103820b6407f8171003e415c23e89b7199e189c078812120ae007c4db85010a86017c56480a904ae05541b7871b01720e8a0aac35715c2183c2e8818f045a096c13d40a98152150a078c3bb0eda05542e5405fa0ae007c4db854301e2017c114916480bf055412b8501031e08b4207805e846f22d41238896845b2bdc05589db05062ba202fcab10c62174402f890c82ab0dbc1ce871a81e3150c31380a99c3e06da039c0a903b201cc57580ab02aa2552039c07310f203c46f58b4a80e707642d78615045a01cc32687170b2a22720ffc765048208cc20781ff015302a456880f181e21bb20ffc1d900be2bac0558b1b02ab05543a6823713de16ec078405f815601cc58b89d700be2b92039c1d9045a01cc0aac5950fae13e2039c1ff00e61d340aa422d8b5e2e940eb825f0bb63dd20dbc22d0795034683981b680470704290875d0a7e03b407f80f901a2008a0e0c33903820d040db425b8b2a13e445589d9018a2eea123c8a100e222da0f8cce318ca00a20dbc02301da09c411f82ac81e324941bd83811f4903ae29181a30a85023601c800f1209017e2ca874c801f33a42bc800e80bb2bd402e8aee806b147c82b8034801f15dc8978039162618ac04684070c4e00e4007886f162a3fac23e857106de2bc402f80eb18062edc18c813a81d705f4587835918e20254188400f80720a3c2b881f116be300c078800e811b44bc04182e1007218ac2b88b1300720a3c0db886f162a2bc47f5847d0072020c0758a21114e2edc60180c50826186c1ac843f0e921d0c3c786f90e9e3aa423384c105b244cc8238ab30b520b94123808c81d70fdc587807116220b641ac825b01d60c842b08ae284b7096c74784c315f5096e44d8aa5081a2eca0dbc1b704b607c60f88af084b72d7c6018c051e86003a0dbcaf10c8a07c45108b5f114e2edc60180c50902104c2d78359087e1d243a1878f036e389413f85b883e32b2c32281f104b5020e8978082855724ec4ac8953123643c484d8940850f15f48788df684fb147c0fc427b956224dc478893f10b20b9c4a541a186de3eea077c3b709aa068419e4083810603bc47c421184223cb2077c08301de00e44828573121503be04180ef229a33a4481847704f615ac7f5847d0c4e0fdc47e88b9120e23fc2d08e8f0622130431f82f711cd09ee01c890481df020c47c803901de09ec5828573161509ee077862b04f615cc2b58b2116322ba44ed8823104202146748af6810b1214042427b8c4e00e4589856d0c6e33a423e8af104b7275458a881710322c3c571808589920fa40428e8f0fbe1d443a983f907d6193c3a287750dba13f40628e4081df020c4818ce90c5603bc1fb80830ad609f413d85a104b509f6242848315b909ee24583f7049a243212dc96f12e225f44bb84c91d1d07d6264825e81df00e44828083807215e40418feb229a33a42b8857708fa05f405881f5145e26e46038be71782305c20983590c3609ec5fc827d098244cc17b90470b522aec172863f04b6083c60d80ef04a2162c13fc51303f103be55d863f143e34fc5cc832101dd09f630d835917823aa48078e8f0eaa0c843d783e5092a402c60d427b8c360d6420984c3145a3aa48078b990ea21d4c19087610eea0cc20fac577007215c47f5847d160a2c3c0be8af115c602c41fb862706b2186c74784c1226616a44ba85a1062217742f99148810715dc0fa400f8b5e185431c8ae10c1e020c48c864d07f6204c40a82b7001e)))) (q (q (q (ReplayFast.packedGroup 6 0x12c30183cd0bd2045c07586370212140c0b840eb9c0e03cc13380f08197015403180c705ae086c16c82db10ca03ac06587ad1c56005c07984e101e305c406440eb818e015403182d704360e6c1af80db85ea0972065c2d900aa018c16d8865018e0b5c10d87ad02520424432839b06be05c428186ad04d1031e2b680c7080a034c85b82cf05b201542bc80c7080a034c06d90b705b6178c2f382cb048a003c0ee81850032109403f80cb0795036e30084b70c4a13b2063c2d905b61592031c39f0b86163a02ac2cd00aa0e7c031918d07360804118823d0bd2101406380d38c423af2063c4ed0c4a182c2b6852e80c70b5c10d405585b20b6c16882c90aca10142f184bd0c0212ec32d911e8077239401789c6805b1394823401381a600ec7f582d7004e004c0788cf4802700ec0158feb05ae009c786805500263d5404f80c71d76237448687e7109e166414e80db02423a346a88153005a19d433d867d0ef61af4374816d049e13341f78e9a805b0164795806310e200b47738f7d232e137c4ff4013807600ac00980f501d5004e7f582d7004e00ec13c802b1e1a3aec0098da1033619ec37a80f70b320ad207bc6630611004e85687ad1dce08240098870818f027c07a80c71c6e446474640f1807600ac07b80eb8b322372040c0eb21e100ee7f582fd05ae00ea01fc067002e00f4079810a8077020411d823500ce00ec01f80fe81033fac17e823b046a03c404081150246005c331826882473fac17e82d9047608d40788081036622e43458d78822b045416c81b30b6e22e208ac049008603fe117812281e3007400c802b1fd60bf433182690c6e18042ff83b901e2037c225854105b206d2078c2db05f90206331907c805708fc078823304723fac48680ff1e6e3d54773908f00da22e411782d90c6e198c311824103ba3e7400c801d0042175c07580f306e243c47c382e10bd20f7c79f812b010233d4746840509da00ac04f81f7220103fe7f58027022a03fa091cd7911710456078823304720b6c16c88b9003201fc6bc40ff9fce0772078cfe71f2503b623890f881d716bc2d6895081c712841d540dd8c1a16743dd4035837a1ccc19c803505c503462ca82f28183120475440bd897a02ee740843081231884048857a8173165471e403380661a8a05bc4c91d260f5a055c6050c0e0302054c60d02f9025e5688097139a18440078397147a23e42bb857115960564566859d0f7602962d786191fa61e2462e82950571027606d8678812f00bc47c40938c4615ea048d19304720852046c14b05c502264d382d4810b342422e8ca080c70274031408385ae013c2b6856b05be3fac14686090c0e09ac8878083218a44cc8c784690e31020e7f5847d016218842e487cf229a125c482808302d624c2041c60d0b3a0c440718ae080eb0b6c85f405d8ae60b7c2bc81b480b705fc0dd802f1e8d01460df90a0808f101404b85e880731974718845b1c5900ce2b38654804f41c4486402584c62412011c60d0c1e24ba00ac8db2221003e67480230ad6003c16f800f0046099431380151fd6009407c81f2804b0dbc7f582dd0ae600bc315862704ca0b5c14681a50362150429f804f0866182c13882af01ba04bc21a831b225e03fc01983c52262067c05540158046003c00a862b01ae0334192828b005e189c1328573225e03342a18347085a09f40124015a25e189c007826500460a3429f860b082206940d88433002a18dc23e85410ae60b7416b862b022a03440b880e1024203fc70f8df900660f148988027015604dc3848046804f2ac401340338066101a013c1ed004e35943a887a900722b14579805d15ed00e630b846508ce21e41ac8362804f1744274898703ae2e9c63e402591f2242c483890311fe01c44844023801e00e401789048023222c09b8aca801f44bc04182e1011a15cc674808d0ad6189c31b8083011a003c0758523002206a44fb401181060234007862700420db4075826f0346148c00e80192342037c008860b085a448c2578023081e0f22011c26f034608940ea899e802311f4313832100ea07e430582d9157a1044048801115c22c2469f859516150046190802308fa03f4008402395a22c8457b8ae903a22c62008c1d90ba2048455e802300220292011c3bd216d004655e83f7064200442ca89d915ce10f43a487450e521dcc1c684fb00a213040448669008e219c11b88b3010a2272008c24d1a7e2baa007c08d0ad633a4041800f011a18ac3138023080e009416c8feb06de11f402782710256009c0088f3f01fe041c082875d055e150c12b818f00b62b245618ac515a202ac14186c9008d016e0558517190e0dcc023c13501263982008c083001e02343158023004a009c313804f04e20b640958feb08fa0dbc14780111eda05c40c7840700b6011c47489131222109c4654047826e0fc411182ef03e10046041800f011a18ac0118025004e013c2a182fb0021009e313804f04e20b640958feb0642133c2a080271e7e03fc0208107050a0abc1a882a9217207bc12b82e5097a011a039c3f71d1d011e7f5847d080e189c02d804700e6024c1f888f8812704d46a58dd4804f133c313827105b204ac10480ab004e1142039c8f907e213fc5708945127e24dc1ac9184808f1dcc3ba86fb0e4e0b041614027899e0c847f5847d0c4e) (ReplayFast.packedGroup 6 0x1d4047840f0b1208ec170823d047201742b680e91e5e10242bc82e10ada20742b9800500d2325c16f8c3f0156182c2a4862501fe366a055c65f1add023e2c48d8d00ea001c0008231000a205411d8069011e13dc41185d902863582047c0690206367a03ac1470001001e0008147000201d40348815047a001c11e806909ea125c6e04075800a205441280378992203a003c1431ad9000601b823d05c200dc11c800500d601a40008075040e00840c58c9906d220748b6808f000e02ac0688549001a351a003c207031601ac0348d59102a001c4078543099203b2068c23b046208e403580ab0a9239b47338e690bb219242f488448157081c0c5823b00d601bc034806d1a9e3a1c00386490a86035a047cea51cde152474c4001806e01ac03485890002355c75280091d42363486e8e830bb2208a000c037047202ac099806b00d203440048d4302a200046aa84f510290006000808f00d601a40828689190103460358069081e15b40a6881d0d2a351c6ac85491a9d02ae00280ab00d6003c17e87f70ff220941748e8a815700dc2c48005102a02ac6c6882281570fd44128809098e325c408403780d601b473e83c100d601b40a68e57102a13dc73c8009877e1022002d123000a044c1708621024a002480a8037015601b40358015023a1fac41187f90fde168415f40ab8b5201ac0368c3b0b9e171c120881d22da399473a85471046034440f4037801240540898621002a00b400785cd18c609dc1d5400980d601b400282e1022604941e08009001a39e432b8e7f05ca30ec3108015004608d417d8e710bb21fb442087f5091a083c402400982260b8400281250cae01b40358e7f0c4200242c6806b00da149440e916d1cea15242838e64801304941e081330012023c035806d09ca397c739814d0b1a129c72b852d00f60efc1d7814f1cf202ac6e5803708d639ea092c62102d1001631081690226051c00a82e102660024034806d224612cc8ce8e2f205e04c461f853708aa43cc69d801d002e02d428f81bb000a050c6b88d5f214e1a7481c819c8227044c0a3862100d601bc03681691ced048e2bb881882271884037806900da05a46c441038c92209207fc649101e20f4261883a81db01bc03680d7907e161442140c185c2030206acd811b8615246d740c185be1fbc24f806900da0b6c06a84930fd603043fe87fb0ffe120406b856b10060cb410e40c18d721304034806d05321bf437f87530b660d944078819100e202c060856b1039035e16d87fb0ffe01ac034881d06de0d646d681471d2d033630d861f11c1032609190b081230a5c14d8f87047e3c72041c639014a0372029cc7900a5018645a80c51791012e4e280c510e901066538d1b08c23422014c60d03b5008e2e3865b046a17a200ad10f1fd60054082802f0046409c0414023a0de0056007801502ce18848918023005209ac0668109051a03b486940299fd6125c011856b06de448c027801502ce04a401788f911ba00a4017840f0096032418f402980460c840178feb11f2125c2b58091013a01841fb890280473fac02080b1025200bc048847d0c42027401181cd121218ec1888902802b0b7c094809701fe04dc00a82d71fd6020c08180d7092e188404e8129005e04e42079089074e044c1ea836f07e215ac09a401585163fac24b81250ad60dbc29f81b1034a04dc07f800f009e04a401780291fd6125c31081090226448c064801504d610ca092c1370516049209cc40f2386044a092c00f0c4205c4888802f02120494064402981fa103c014413781fe3fac082906f010504d60bc8ec0810704a4017828d0106181c2a1857a81ff0c847f58091092e11f404e802f01fe0fdc57082d714fe24dc09a863f0826168469f4135805e0b7446040ff805e02747f5849701220c8423e82dd01fe22f446088bf09fe406c80340ff8b42240c47e84ff01fe1dca048c129005e242a020c129005e3fac2bd84970b920242014c4bf008200a2094cfeb093a04a2097c5e5202d04a6017856d0ae63fac23e8621092e443c022c8ff008a240a025c04b0051024e0498fd08247007439d9106824316940e941179f621184725411581b63172022c8f911fa00944828907008a074448640f98c1a03e2008c0110749042e0ab8c4281ff183c0e740f98b2e2252026c04d0e0d03de674803f893e44bc01f907c81e31e843ec8533223903ae2b9809681bf07f48c840db8a2a16742d787d90fb61f743bf878d0ce621cc71283730bb9032e439877f0f521df47e9859d0b5e31740fd90a122ba177a04ec49d0139031e2d680b6802300441d540898116112c3548f5a80c7018c1ec83e11f69018e7d983db1f7d015624d850a809703e425f8041801e442a008c01105b20b5c2bc8573036900462b982d700aa018c2bc80c70736086c1af801101b6086c8c680410c0608fc16a40418ada0612008c2d90af2004416b865e8023003c065805500c6031c16b821b07360d7c8c682d905b615e40208405077a0c8c2f185e7048a0b1c17c8ff309da189430585130ada061c29787150032019c06f81390f921f0c3f980108083032c02a8063018e0b5c10d839b06be0b6c1e680f104860b5404482750096010407586031fa205c2075c0eb021103c62f4823501960f3402a8063018e0b5c10d839b06be0b6c16a808904ea)) (q (ReplayFast.packedGroup 6 0x50e0c38044828302ec1e2413f9b5a03b4649413d827a32340788daa827b04940818c90827704ec74a80f1196504ee0928103196d04e6068850a8037159400d830f189902de08a80b6826f02c422641358176084a099c0b1023d025e1c3809682630e3404b412f86aa025a096c353012d04a61b98096824f0fb404b412586f2025a091c3fb012d04861bb8096823b0dd404b411b86b2025a08ac483012d034e242809681a31284277402d897200b205ec4bd005902ee1cf802c815312cc0164013805e004a015c00f00550206322808080fb0fdc04b407b89361cea004c1230012361c1058d9080130024108405f822a025a027ce2908c2116c7134023812e262c0b2811b197e1122003c00f01a633a48878007074d00361e883cf1a09001e3108007221e10240114007800e178c0038015009e0b8c1f28125023a15cc88791330e1e13042bc81b5001a017c212807a80bf130400a82e3094a0f9402f814300f9017e00a84c105c602a43de919d028a017c1e540a987ca01f625e911b07ce01ee00a80a91fd611f43e78903053e4172006c147001a01ec05e4007825e15e40688006809f013c2e38128809f15e4129812705c21884674856d024a04742b9804f0bc644cc1918121045e01f41df80bb08f602f2090c621002a08647f180f3025a10940c08120825b00547b68108824f049c88784088253094c2f441278c42008a08ec1250c42047411a812d221e102468a41239da235cc1068ed881a30bf42e385e88197032c06840b1884a00b2051c0a30161048619381b8823f12dc01641138652025a087c481012d036e7e380968113025c887849f0b8a13cc1b38088814b32c42518cfa8117022c04b4035812e0dbc0454001901a003c52088ff005e27440878af7006a443c2bb8af9012e15c45788af30b3a02948b385af022a036c3d3819305d6177400085de806b2bbc01a8af10aee23fa01ac10f15ee23fc0078a41006a01148a68112806b043c57b88ff001e290401a811395f2020c2b88af28223231404b4035821e2bdc01a8096821f15e447f40db81b6428206ec32b012d00de1f98096805b00b42bc8900805b2404016857715f600dc580863901ba15c40528afc805b00b42bb8afa821714b400e80190bae0814171410586fe025a081c37d012d03fe1c1809681e30e1404b40ed86f6025a075c32d012d03a614b8a6081af14043e840d594e616bc53840cb819616d42d58c1e81a330540878c168197065460d40978722025a043c08713a501ce2e984c300e6025a060c6bb1d4d02ce3c5854e80e302cc0884045801e23f456180450aee2b8a022c8fd008a15c457240459bd22ba40228aeb11fa00bc4e78a3f22ce04540c9811b05b225ba022cde915d2443c7f5862115c200544e7848b08fa003c51f88fd0ae209642bb8ce915ca2b0c5718add034e01c428a859d15aa2b9c1d0831115be18fc53d82d912de01142d48713202902c60ab810b0d7a02c2000c00122b102c6000868e8157000483f408f8ba2092c1094087812e1b2427140758cce2c82037cf95052a3ca2036c2e904c2183430c84130992193c23f80f105e101ae00a852680d3179c12a405d9e020a0470a40458c36048201ac32d0b3a1834310848501ce0c42016cb01006a24040168adf16063fac2b88afd0da6125c5764037801e290a01ad14d160500b658180eb0161002610682171da1001e7f59047092e443c273838b229a3fac310802d208e405423e84c10b52001c2b9848f0089001e04b80151fd611f4310838b1206242c1fb808709f61ddc339811f0bba16842ca890511f622e448482e10069001606580018012001400087e7000e4534412400780120014000800700d601a42bc8571104620742d7803710221a9c09e8423101d00de004800500021274003806b00d200dc323400580121fbc00287eb00d201b435985b306ca048c3f34009805e1f9a002c005229a01ac03780750d62404437c8009052612ac20d8ce910650026002801500121fc414c805c80eb001400a8001800201ac03487e30fde0c2c4054005904a0024408806b00de0b646748005101e1c043b384ac80bb0b64400400980120b643fc40098012000403580690fc6209400a87ef05321c0435a830b027a2294405400980120b7416c8ce9000201ac03487e30fde1fe440782990e021c0c35a87e10616100c405862b0fed0026000806b00d21f8c40a82d905ba1fe43f782990e021ad41858009101500de061813c801304f40618698800f00043f140058ff20a6416e87ee8003030416d800f00020014035806f0ff2209440a87f705d21e9438087030ece1f841ad87a308062044260813f101d00060358001098200dc00787f90fee1e9485e83fe800301b40048007000201a40a38d8e8013205400280070012207402e800100d201b4007856d05fa360c0a0866d1d5613dc79a405d80ba00da004cce90011017602e800f0fed017617487f8806f001441240098a8a001c000800522da205401b8837028e15bc1ac882c800f000400282e100d208e411e823b000e14dc09384b503121894313862301e645b440e814701aa00240818d7b0a92366a004cda31b623504230898a800f00040a3823d0b12001c0048d8d00d2370c6de88230bb208c46cb4009800e08f411c80690012103c2b6881d0d2a0352003c001000e) (ReplayFast.packedGroup 6 0x3d647d385d9130e043c06985d509260002029c5d1025204140298fbc816702cc7c38f9502523df2059c0b31f0a04747bd40b3820a04947bb40af99ca3d640818f5e80e70094037c90b00fa240a035c4c307f900a6075859d015d0096037847d093a125c24f804500020094014806b12062c1c2bb814d01d62c12014c06f092e00941b7849d008a0004209847d0052003c009890b13b6293458c857704b2187c08d8b1318e2145407583b280d701bc24b802506de127402280010026122c23e800f00d602b40a6807301d6291a056cb0f01d6060a039c413023605340398c71064203ac08989d515ae096401e8141162101ae0378497004a0dbc24e80450002104c009848b08fa003c2bb89071192237408d814d00e609646388321022600f447d814112110096037849d008a125c0008413093e11f4056802500d615c44814025808a15ac2b88025120a08e41cc9191121101ae000800f0166104c0358571121902b600780ad016715c446e40ad8ad602b4629806f0ad61274022847d005215c4485802501b62412056c06f092e000430f849d008a104c24f802900260a5414d8291015a15c4464890b1206009448280e70bfa03e445c80df121102b603784970002127c24e80450ae2243438b890280df3f9c059800f00de061c02380011f6e046c52480cb015a3ca2065c187001e0a6c17f8e4e80df0114331806e815b032c059823903c6077c0f08f4f1a2e3bfc3c38f7080df03bc0598feb0052003c009800106de3edc08d89d7149209640568fc50486090403740ad801e292458c8001082616b40568f95047e3ca414d87171bd63ee458340ad806a31e463d800f0c920bac14b829505d203a47e18e4f1e521d443de830904721ed474f80d11c223d3c0bd80ad210503be06580b318f63fac0148b1b164215dc58a80ef0002046c7db8683008e3ea4075804481df061c02280eb01b7167403c40cb81663fac014800f120e2374486890b005616bc7948fc5052a090c7ca40b38166188c2b88fd1120604540698143000102ce7f58029001e02cc0c38493008a034c5868903161629145838577018f020c58240b3800204540878045008e032c05980c70aee240a063c00f0aee10a446e8309018e390a065c001021e011408a800f0206046c22f8b071fa213cc30082ff089a040465240b38002043c02280471fd600a4007801318de31c405985c509820bfc72180c7149a292452783d3148d031e14d82971e3608fc7c240b3822a274c5858b05161a291458382490c3216bc12c851508ae0942049c093120500a60078013000e15cc2b68ce90002031c2bc89071192241446e890d0052033428a811b04b218e40658115021e240c02284f30852011c07a8e4308b20a6c3da80b281970004483811b1f6e1a0c02380251f51031e007847d093a127c0228413018e291c58a8b0500d701ac264855a818f104c0758ea70e921d0c39480db0177003c58d8b0700d62922029c0cb01d6261a023c1870d060c5a00bc053002e02ec0c38499080a44e42608579076e15b401a85730e76031c2f485a90b86192c4ec87d9008e234a063c4050bca094c085856500220b8a05dc0bb1191030e24c84c109a21424099815121e902ee0c38001030e005c2b8803500a6126407789db13ae27542d7811b0b3a14542a582490f1a13043d590c8816f1264284824b0265005e02989d31192030c2bc81150992276c03e8017016e13ec06389d70b521dcc4ec81e50ec202ea061c187000102ee1c788a30175021e0c38367007d014e4648087093215e42bb8fd10c02112c1908052813b27d401b8a3280a7014c4eb842b13aa18e408c408780a6061c24e8579001e021c203864513a618e400084c9022a0c4c27d8c790ee60dbc7db81650f360b6414440538ae215ac2b6842b0c46061c24e8fd113a6101c04388cf022a014a036c0eb018101ae3a78fd30992053a026c4c9028900f630e85ab0a32046c12840358c2a185c579402f9a1634142518cb2803f01f40fa401780fa097a00acca1052e33ba009c00f19d201ac036803d0186027401a87bd01c205540798309002e007c1b682dd05be013407e807f02aa004c00a802f1a1e052442b885f0e2e2152036c09d006a03cc18491070a8201b2061c623006a03cc18490f9002e09ac036860b05ba14740d54035802600d416f8170806b004c017809d02aa00f408480c3120600d402286cd000100d600a802f1219004e0aa800f0026124c00a849f1fa2188c16b803d05fa00d42a0836f009b01340838cef01fe3e1a083c11d024233d2026cf7d19da040c7bb4035892600f47e88623093e003c00a82d705fa0274009802f0126041c16e8405009a00d2083c34502f23df4676810306de3dda042c0851942334c14d88de8027003c249806d013a127c009802f0002043c47e406d85be00f4007828d0c0609ac6748fd10a9900f616f802f05ae0864033803d051a336c017821900ce00f414686030c6e041c04e8fd1204e181c2a18f3f19d20b5c007801505fa05546878859109a215442f885b10ae01b44254149801e005416b82fd005e0524687885882ab0b5c0078015005e009a0a9c56d0cc60dba06ec5a301b9054605d813281bb037408c414f81d2193a0a6cea72296036a0a5c61b0b5e084c1c780bb115213448664147825602f20a2c11b08c5))) (q (q (ReplayFast.packedGroup 6 0x15e400a8025081e00842bc8571149a2c640018feb09260dbc000811b20fa002402c82fd1f0e00341808004801315c42bc8b190026124c000811b06de00844ed85771626000c83e806520de07ac16c82db00fe25ec004819304763b8a010c0130af23fac59086390ae22c642bb8b130a2a1834526861913b6096403a82950042124c7e880010c02046c2a7878b0f6a104c02281c905b225ea010c5791fd62c842b88b191616198c01040158cc6003c1f280030aee15c42bc8feb0a22005400c802316162c140418a448047006400a80218002046c00ec115099213b40d04019963201f45834015961a01f4590400d8d5e078c00a40038aee15c42bc8feb0026003c001800d008e0064010816f1fa2180430185ff221a112c08080cf003a02dc1918025004639140188d09014200bc05483611d2e40fc09f402f808e342488680cf0896051c7d882bb005e01ec16c81cb04023c941dc8f1d1e8a04fc0f3835d1ec900be1e7844b008e08ac09f87c50762058452b8a5514b6017c52c4023889602dc0c38001221a04040b7801901da0f44024812d194e008c0548d11005e08ac64983b115b100be1d6807b072605cc0e587311d923362011c101197202f41f183610046336200ec1870002040400c804701a245dc2e282a704960f0c00e8023005e013c01d876f1ca100ee23084a31c3500be0d084a31d2d00862b8800d008e061c001800f0af23fac009840f09da00940108fbb005e01ac000402f816240640b840218032011c0c380ed009200040108041020207a409b806b00b900660c382fe801b33a4001800f0aee15c42bc8feb00260dbc0068019005e0f942078fe908163f4430085ff0002011408d8031007603ac7d1809704961c94783811e807703545388a731f7a052c2e8403181223912017c01900263fac2bc85710aee003c001800d06de0124722809100263fac2bc85710aee003c00c80250092000c006836f005e05bc0188045020207ac021803a8093046c00040439c1231cc7b2804b0bb6044201dca67007621dc08d80c51c1100be276802f14ce29dc535811b09923eea017c07d15c2298c0368a688033000c2bb85711fd62bcc587804501d6104c00c8ea701761d0a010c9d300fa28ca00cc57115e6004c7f585790aee003c0228b0f01d6000c006836f02de3f443008021004a0064018810103d2010c28480d1005d010e1a2809d1c0a0a0477740318026043406b808a805f0194017814100a500be07580c9069642e405e812b05b2105443481ad00f100860b780130af215c42bb804508262c3c075800307ca3fa477687250262016408685010fa238fc7d68461012d00361b780fb01ea43e43de80f30192022c2078fe902de00b40068e0500023e8c7d6811b09a2018451a400d80020114075800d02362c3a006c1a11c1213440c84003801e15dc2b885791fd6000c0108455021e00bc18080448007003c2bb85710af23fac0018025020a03c4092802108aa043c08a836f008a00bc0b78fd10b8a180430185ff01a244343908101184e3284018804314e229d406e8a590e7605cc0e58cd300a2070c02486cf001a3fd405486d50275014609280f10136029c09e8ce7043e01fa024c40114b21cfc39d909902e6072c0e18cd2808700c465085c5098200dc093812302b632cc35580a90086296c16c856480873284018815b19661aac0218a5514da1cec2d782011a1a16442e8403180623282021cca100a22924018c015053608fc669402f822a00bc58640218002061c2498021005e034c022402f961629140638b0680432c340698aea800715e420784930002000c2bc840f1fa217fc30186010ae2124c1b7816f08163fa47f58013021e011488680cf08960cdc39080b70202092c1e19177011e018c01780230042079c118818d01b1008e0ef823903c208fc1178ef70119008601c809f0042134c22e82a11a79008674c8e4722323c7a001c579081e3f443008493000604048868001000b043c02240038206047402b8579081e3f442ff86010ae2124c1b7816f09e23fa4009810d0006112c6808c9f0a02116c1ee8163000a1aac81980b50576012402191771992322c26d876b05a2418c6148cde800b34040b1802d19620294072919b01c6419c64590dd015602640574003821a040c2bc840f1fa217fc20583ad02de124c2788fe90aee15c47f580130192092c1e18cdd011e04cc21b9177000632ec654845f01ca01dc24340038206047402b85770ae215e422d83dd02be2bcc243812f0eb21d5c397869b0ed21374002800314960884011400380061d8c61e829b1ba1001657981df04720784642822f134200144d2401980420dac00c4023817e016a00ec1171f810066010801d0032008c66389f70a6215cc2bb83ad0196269c06d82db0a82019c16c807f04aa14242b280311de208fc77b40678032008c66380cb0aee0b5c16d806702e201c2018c01900ce05cc13985d1121a02042278f7300623c0a06dc045021e198c00040cb8196008a059c0db016603c40928cee8197331c00c857700ce032a06dccf31f0a040c7ca40cb85fa009406580f1024a009c67740cb85fa009c059ccf501da3e1a011c0190116019c837857703c6014c13982fd0166198c0114053811600940f1857903d6174402980cb088e3ebc7d18f170a922c62065c5d1024a) (ReplayFast.packedGroup 5 0x4e075900e8023011424e8002800f000c00384970001001e006800308fa004c00880071636277458a82590a2a1274022841301d610f40bb87490e8e19040ae4007801a0014001847d000e005c5838b19093a02b40224017800a000c24e8007008a00545828b1300fa0094003840e802b104c001847d0026145407580c11d4e276c3a487430f0619bc3208d66802311f45248a4f148e1274003804500da2932006c5710011002e2108ea68013000c24e800b0ae60014004400b800a000c23e8903008a241424b80eb00023a9c20987430e9e00a448580070ada243448380cd0099001624f800380223f9c331836f001e003400280031fd6004c0008907023600547e88601002e01a435c88b90002002c0878045089a112c17f805520b600e400d8daf042e3c8c77a401b89a2030c08f840b0ae61e5a005c02b1eca3eec26b84d109b2047c016800b0f7a36b41508217010a41bc77940178022000c28280f680233f9c012800d0cc6000c00980011172241c08d801100de240c2b98115036a24141b78ef303262322008c0130cc6000c00089070236003445c8005006a00947e883070c0217fc00880f1021e01140238089002e409c00d8573067a242c01b88fa803706d44828193199500467dc8307120e046c45c801d0af606d44828515002223ec38e8045008e005c0c98ef280230c1c17182030aca006c008401d823615cc4858037214223ec3ed833d0ea644f4022400d801e198c0018feb1fce0004483800d02a6046c0108045021e0072010c00d0c6e3fac00180050cc63f9c0a9801505c21804000842908960b6401f80f5204e0bf40138033064602ca00ec2d905fa009c7c34015920e000408d801d120500360018fe7120e198c00080051fd6242c00685af06de046c7de82431f0e0b64013400d8cc6000c0008fe71fd60b6417e802706de045408789030126011419f8087081602ca004c40f00e500160018feb1219000e0078663002a00942bc840f0c6e184c00080150ae20dbc00280030aee3fac009800d01c21994180830303d60114883810f0826002458d8b0f13ae206c31c8f311bd61674075874d20123d7c7618fa307be028a004c001001a0c04022810f002a000c332906f061218dc30985ff0ae20dbc00285771fd6004c08d80091c123bcc14089dc801b0004010811b0019008600a80250c6e184c2ff8005000615c42bc8feb16363cc405c8021162d003600a80250c6e184c2ff80010ae20dbc00280030aee15e47f5801300122c5452789dd0c1a09640068021881604e409a400d8ba22c7c31d85ab007a3ef422c8e4880133cc41e9917f017202540a58b10800b)) (q (ReplayFast.packedGroup 1 0x125c0008005000e005c008800d0006125c01a800308fa00540098019161e03ac00540138992007c08d8013162500565838b05002a291200bc5790011) (ReplayFast.packedGroup 0 0x3c00485770006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27327 : (runProg 6 (evenMask 217) (s27327,get4 s27327 0) p27327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h32 h46 h64 h76 h87 h94 h96 h100 h116 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s27327 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4391,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1060 87),Z5375,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2054,Z5836,Z2054,Z2054⟩,⟨(R u121 Z2956 121),Z7144,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4980 u32 32) u96 96),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1302 28),(R (R Z5515 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2244,Z6715,Z2244,Z2244⟩,⟨Z3372,Z7347,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z5119 u20 20) u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1663 1),(R (R Z5629 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6860,Z2485,Z2485⟩,⟨Z3595,Z7561,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R Z5248 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨Z2740,Z6968,Z2740,Z2740⟩,⟨Z3778,Z7775,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4457 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 Z1107 94),Z5397,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u57 Z2100 57),Z5865,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7209,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u7 Z341 7),Z5028,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5542,Z1358,Z1358⟩,⟨Z2295,Z6757,Z2295,Z2295⟩,⟨Z3427,Z7389,Z3427,Z3427⟩⟩,⟨⟨Z621,(R Z5141 u20 20),Z621,Z621⟩,⟨Z1712,(R (R Z5651 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z6886,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3649,Z7618,Z3649,Z3649⟩⟩,⟨⟨Z894,Z5279,Z894,Z894⟩,⟨Z1914,Z5747,Z1914,Z1914⟩,⟨(R u62 Z2787 62),Z7005,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3823,Z7798,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4711,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5434 u32 32) u96 96),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2161 u46 46),Z6319,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z3181 62),Z7272,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z436,(R Z5066 u20 20),Z436,Z436⟩,⟨(R Z1469 u30 30),(R (R (R Z5587 u32 32) u96 96) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,Z6787,Z2401,Z2401⟩,⟨Z3488,Z7463,Z3488,Z3488⟩⟩,⟨⟨Z680,(R Z5169 u20 20),Z680,Z680⟩,⟨Z1757,(R Z5669 u100 100),Z1757,Z1757⟩,⟨(R u116 Z2602 116),Z6916,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3696,Z7667,Z3696,Z3696⟩⟩,⟨⟨Z932,Z5307,Z932,Z932⟩,⟨Z1957,Z5776,Z1957,Z1957⟩,⟨Z2853,Z7033,Z2853,Z2853⟩,⟨Z3861,Z7837,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4929,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u57 Z1248 57),Z5468,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6569,Z2207,Z2207⟩,⟨(R Z3263 u125 125),Z7302,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z493,(R Z5097 u20 20),Z493,Z493⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5610 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2428,Z6823,Z2428,Z2428⟩,⟨Z3534,Z7531,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z722 7),Z5205,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z5688 u100 100),Z1788,Z1788⟩,⟨(R u116 Z2648 116),Z6935,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3735,Z7712,Z3735,Z3735⟩⟩,⟨⟨(R u116 Z1003 116),(R Z5353 u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u7 Z1997 7),Z5801,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7076,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4427 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,Z5379,Z1076,Z1076⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5842,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u121 Z2963 121),Z7154,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4984 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1322,(R Z5521 u100 100),Z1322,Z1322⟩,⟨(R (R Z2266 u12 12) u60 60),Z6720,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3382,Z7364,Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R (R Z5123 u20 20) u32 32) u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u1 Z1675 1),(R (R Z5634 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6865,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3609,Z7598,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z854 65),(R Z5253 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1842 u52 52),Z5722,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2764,Z6976,Z2764,Z2764⟩,⟨Z3784,Z7779,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4473 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5402,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z6005,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3055 121),Z7224,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z387,Z5037,Z387,Z387⟩,⟨(R Z1388 u92 92),Z5553,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2319 u46 46),Z6761,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3443,Z7417,Z3443,Z3443⟩⟩,⟨⟨Z644,(R Z5148 u20 20),Z644,Z644⟩,⟨Z1723,(R Z5656 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,Z7623,Z3656,Z3656⟩⟩,⟨⟨Z904,Z5287,Z904,Z904⟩,⟨(R Z1922 u69 69),Z5755,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2825,Z7016,Z2825,Z2825⟩,⟨Z3827,Z7808,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4905 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R Z5438 u32 32) u96 96),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2177,Z6375,Z2177,Z2177⟩,⟨Z3231,Z7277,Z3231,Z3231⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5075 u20 20) u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u94 Z1475 94),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2407,Z6798,Z2407,Z2407⟩,⟨Z3498,Z7475,Z3498,Z3498⟩⟩,⟨⟨Z689,(R Z5175 u20 20),Z689,Z689⟩,⟨(R Z1761 u100 100),(R Z5674 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,Z6920,Z2632,Z2632⟩,⟨Z3712,Z7674,Z3712,Z3712⟩⟩,⟨⟨(R Z943 u23 23),Z5332,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5782,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2862,Z7055,Z2862,Z2862⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4936,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1270 121),Z5488,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6585,Z2220,Z2220⟩,⟨Z3321,Z7323,Z3321,Z3321⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5103 u20 20) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1566,(R (R Z5614 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2450 u79 79),Z6833,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3550,Z7538,Z3550,Z3550⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5227,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5693 u100 100),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2665,Z6940,Z2665,Z2665⟩,⟨Z3750,Z7718,Z3750,Z3750⟩⟩,⟨⟨(R u116 Z1012 116),(R Z5358 u100 100),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2033,Z5806,Z2033,Z2033⟩,⟨(R (R Z2928 u118 118) u128 128),Z7089,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4187 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4439 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,Z5384,Z1082,Z1082⟩,⟨Z2083,Z5847,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7163,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4988 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1343 28),(R Z5527 u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u76 Z2272 76),Z6726,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3388,Z7371,Z3388,Z3388⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z5128 u20 20) u100 100),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1694 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6870,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3620,Z7605,Z3620,Z3620⟩⟩,⟨⟨Z873,Z5258,Z873,Z873⟩,⟨Z1879,Z5735,Z1879,Z1879⟩,⟨(R (R Z2770 u118 118) u125 125),Z6985,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3791,Z7784,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4543,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5407,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u121 Z2126 121),Z6067,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7245,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z405 1),Z5046,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1392 u92 92),Z5565,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2334,Z6771,Z2334,Z2334⟩,⟨Z3451,Z7439,Z3451,Z3451⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5154 u20 20),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1732,(R Z5660 u100 100),Z1732,Z1732⟩,⟨Z2560,Z6895,Z2560,Z2560⟩,⟨Z3665,Z7639,Z3665,Z3665⟩⟩,⟨⟨Z910,Z5294,Z910,Z910⟩,⟨Z1928,Z5761,Z1928,Z1928⟩,⟨Z2831,Z7021,Z2831,Z2831⟩,⟨Z3831,Z7819,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4909 u20 20) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1209 87),(R Z5444 u100 100),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6427,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R Z3235 u64 64),Z7287,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z476,(R Z5081 u20 20),Z476,Z476⟩,⟨(R u94 Z1481 94),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2413,Z6810,Z2413,Z2413⟩,⟨Z3505,Z7505,Z3505,Z3505⟩⟩,⟨⟨(R Z700 u110 110),(R Z5183 u20 20),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1765,(R Z5679 u100 100),Z1765,Z1765⟩,⟨(R Z2638 u52 52),Z6926,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3718,Z7698,Z3718,Z3718⟩⟩,⟨⟨(R u87 Z950 87),(R (R Z5343 u32 32) u96 96),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u7 Z1984 7),Z5790,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2872 u103 103),Z7061,(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3878⟩⟩,⟨⟨⟨Z247,Z4951,Z247,Z247⟩,⟨(R u121 Z1277 121),Z5496,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2228,Z6635,Z2228,Z2228⟩,⟨Z3326,Z7332,Z3326,Z3326⟩⟩,⟨⟨Z535,(R Z5108 u20 20),Z535,Z535⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5619 u32 32) u96 96),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2454,Z6850,Z2454,Z2454⟩,⟨Z3570,Z7546,Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5238 u32 32) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5698 u100 100),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6947,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,⟨Z3758,Z7723,Z3758,Z3758⟩⟩,⟨⟨Z1032,Z5363,Z1032,Z1032⟩,⟨Z2041,Z5815,Z2041,Z2041⟩,⟨(R u57 Z2940 57),Z7107,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4447 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1092,Z5390,Z1092,Z1092⟩,⟨(R u57 Z2093 57),Z5856,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),Z7182,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),Z5014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1348 28),Z5532,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R u124 Z2280 124),Z6742,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3415,Z7380,Z3415,Z3415⟩⟩,⟨⟨Z609,(R (R Z5134 u20 20) u100 100),Z609,Z609⟩,⟨(R u65 Z1701 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6875,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,Z7612,Z3642,Z3642⟩⟩,⟨⟨(R Z887 u20 20),Z5267,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1897,Z5740,Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z7001,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3806,Z7790,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5416,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2145,Z6139,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7262,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5060 u20 20) u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60),Z5573,(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60),(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6775,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3470,Z7456,Z3470,Z3470⟩⟩,⟨⟨Z657,(R Z5160 u20 20),Z657,Z657⟩,⟨Z1744,(R Z5665 u100 100),Z1744,Z1744⟩,⟨(R Z2584 u52 52),Z6900,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3682,Z7659,Z3682,Z3682⟩⟩,⟨⟨Z914,Z5300,Z914,Z914⟩,⟨(R Z1949 u46 46),Z5769,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2848 u23 23),Z7026,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨Z3839,Z7824,Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z141,(R Z4914 u20 20),Z141,Z141⟩,⟨(R u57 Z1239 57),Z5461,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2193,Z6469,Z2193,Z2193⟩,⟨(R (R Z3258 u125 125) u128 128),Z7298,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5087 u20 20),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5603 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2420,Z6814,Z2420,Z2420⟩,⟨Z3521,Z7515,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R Z5191 u20 20),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,(R Z5683 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2644 116),Z6931,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3726,Z7705,Z3726,Z3726⟩⟩,⟨⟨Z958,(R (R Z5348 u32 32) u96 96),Z958,Z958⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z7069,Z2888,Z2888⟩,Z3882⟩⟩,⟨⟨⟨Z270,(R (R Z4966 u32 32) u96 96),Z270,Z270⟩,⟨Z1288,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1288,Z1288⟩,⟨Z2236,Z6673,Z2236,Z2236⟩,⟨Z3353,Z7338,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R (R Z5115 u20 20) u32 32) u96 96) u100 100),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u87 Z1594 87),(R (R Z5624 u32 32) u96 96),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2472,Z6856,Z2472,Z2472⟩,⟨Z3589,Z7553,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5243 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,(R Z5704 u100 100),Z1823,Z1823⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6955,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,⟨Z3762,Z7770,Z3762,Z3762⟩⟩,⟨⟨Z1048,Z5370,Z1048,Z1048⟩,⟨Z2048,Z5825,Z2048,Z2048⟩,⟨(R u57 Z2946 57),Z7122,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4399,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1064 87),Z5376,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2055,Z5838,Z2055,Z2055⟩,⟨(R u121 Z2957 121),Z7146,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4981 u32 32) u96 96),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1313 u30 30),(R (R Z5516 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2247,Z6716,Z2247,Z2247⟩,⟨Z3373,Z7350,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5120 u20 20) u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1666 1),(R (R Z5631 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z6862,Z2487,Z2487⟩,⟨Z3596,Z7563,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z5249 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,Z5713,Z1833,Z1833⟩,⟨Z2741,Z6973,Z2741,Z2741⟩,⟨Z3780,Z7776,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4459 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1108,Z5398,Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z5993,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7220,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z342 7),Z5030,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z5544,Z1379,Z1379⟩,⟨Z2310,Z6758,Z2310,Z2310⟩,⟨Z3428,Z7392,Z3428,Z3428⟩⟩,⟨⟨Z623,(R Z5142 u20 20),Z623,Z623⟩,⟨Z1715,(R Z5653 u100 100),Z1715,Z1715⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,Z7619,Z3651,Z3651⟩⟩,⟨⟨Z897,Z5281,Z897,Z897⟩,⟨(R (R Z1919 u69 69) u103 103),Z5751,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u62 Z2789 62),Z7008,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3824,Z7799,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5435 u32 32) u96 96),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2162 u46 46),Z6325,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7273,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z440,(R Z5068 u20 20),Z440,Z440⟩,⟨(R Z1470 u30 30),(R (R (R Z5588 u32 32) u96 96) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,Z6788,Z2402,Z2402⟩,⟨Z3489,Z7464,Z3489,Z3489⟩⟩,⟨⟨(R u94 Z681 94),(R Z5171 u20 20),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1758,(R Z5671 u100 100),Z1758,Z1758⟩,⟨(R (R Z2611 u118 118) u122 122),Z6917,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3707,Z7668,Z3707,Z3707⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5309,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1963,Z5778,Z1963,Z1963⟩,⟨(R u87 Z2855 87),Z7035,(R u87 Z2855 87),(R u87 Z2855 87)⟩,⟨Z3866,Z7843,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4931,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u57 Z1254 57),Z5474,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,Z6577,Z2210,Z2210⟩,⟨Z3317,Z7314,Z3317,Z3317⟩⟩,⟨⟨(R Z514 u12 12),(R Z5098 u20 20),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5611 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2430,Z6824,Z2430,Z2430⟩,⟨Z3545,Z7532,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5209 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z5689 u100 100),Z1790,Z1790⟩,⟨(R u116 Z2649 116),Z6937,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3737,Z7713,Z3737,Z3737⟩⟩,⟨⟨(R u116 Z1006 116),(R Z5354 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1998,Z5802,Z1998,Z1998⟩,⟨(R u116 Z2910 116),Z7077,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4431 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1077,Z5381,Z1077,Z1077⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5843,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7158,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4985 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u94 Z1331 94),(R Z5522 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6723,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3384,Z7365,Z3384,Z3384⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R (R Z5124 u20 20) u32 32) u96 96),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1680,(R (R Z5635 u32 32) u96 96),Z1680,Z1680⟩,⟨(R (R Z2503 u110 110) u128 128),Z6866,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3610,Z7599,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z856 65),(R Z5254 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1843 u52 52),Z5724,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6977,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3786,Z7781,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4475 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1116 94),Z5403,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u121 Z2121 121),Z6007,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3056 121),Z7232,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5038,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u92 92),Z5556,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2320 u46 46),Z6763,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3445,Z7425,Z3445,Z3445⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5149 u20 20),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1724,(R Z5657 u100 100),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z6892,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3658,Z7627,Z3658,Z3658⟩⟩,⟨⟨Z905,Z5288,Z905,Z905⟩,⟨(R (R Z1923 u69 69) u103 103),Z5756,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z2826,Z7017,Z2826,Z2826⟩,⟨Z3828,Z7809,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4906 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R Z5439 u32 32) u96 96),(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6377,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R Z3232 u64 64),Z7279,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z5076 u20 20) u100 100),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u94 Z1476 94),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2408,Z6799,Z2408,Z2408⟩,⟨Z3500,Z7476,Z3500,Z3500⟩⟩,⟨⟨(R u94 Z690 94),(R Z5177 u20 20),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R Z1762 u100 100),(R Z5675 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2634 u52 52),Z6923,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3713,Z7675,Z3713,Z3713⟩⟩,⟨⟨(R u87 Z944 87),Z5337,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5783,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u87 Z2864 87),Z7056,(R u87 Z2864 87),(R u87 Z2864 87)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4944,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1271 121),Z5491,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6603,Z2222,Z2222⟩,⟨Z3322,Z7326,Z3322,Z3322⟩⟩,⟨⟨Z519,(R Z5104 u20 20),Z519,Z519⟩,⟨Z1572,(R (R Z5616 u32 32) u96 96),Z1572,Z1572⟩,⟨(R (R Z2451 u79 79) u103 103),Z6834,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3564,Z7539,Z3564,Z3564⟩⟩,⟨⟨(R Z780 u12 12),Z5234,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5694 u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6941,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,⟨Z3752,Z7719,Z3752,Z3752⟩⟩,⟨⟨(R u116 Z1015 116),(R Z5359 u100 100),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2035,Z5807,Z2035,Z2035⟩,⟨(R u57 Z2936 57),Z7090,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4441 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1083,Z5386,Z1083,Z1083⟩,⟨(R u57 Z2086 57),Z5851,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z7166,Z3018,Z3018⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4990 u32 32) u96 96),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u28 Z1344 28),(R Z5528 u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u124 Z2274 124),Z6727,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3390,Z7377,Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z5129 u20 20) u100 100),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6871,Z2507,Z2507⟩,⟨Z3627,Z7606,Z3627,Z3627⟩⟩,⟨⟨Z882,Z5262,Z882,Z882⟩,⟨Z1893,Z5737,Z1893,Z1893⟩,⟨(R Z2771 u125 125),Z6986,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3801,Z7786,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4555,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5409,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u121 Z2128 121),Z6071,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3060 121),Z7258,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5047,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z5566,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨Z2336,Z6772,Z2336,Z2336⟩,⟨Z3455,Z7453,Z3455,Z3455⟩⟩,⟨⟨Z652,(R Z5156 u20 20),Z652,Z652⟩,⟨Z1734,(R Z5662 u100 100),Z1734,Z1734⟩,⟨Z2566,Z6896,Z2566,Z2566⟩,⟨Z3670,Z7654,Z3670,Z3670⟩⟩,⟨⟨Z911,Z5295,Z911,Z911⟩,⟨Z1931,Z5762,Z1931,Z1931⟩,⟨Z2833,Z7022,Z2833,Z2833⟩,⟨Z3833,Z7820,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4910 u20 20),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1212 87),(R Z5451 u100 100),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6431,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3254,Z7293,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z478 76),(R Z5082 u20 20),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1485,(R (R (R Z5597 u32 32) u96 96) u100 100),Z1485,Z1485⟩,⟨Z2414,Z6811,Z2414,Z2414⟩,⟨Z3506,Z7506,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R Z5184 u20 20),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1767,(R Z5680 u100 100),Z1767,Z1767⟩,⟨(R u116 Z2640 116),Z6927,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3719,Z7699,Z3719,Z3719⟩⟩,⟨⟨Z952,(R (R Z5345 u32 32) u96 96),Z952,Z952⟩,⟨(R u7 Z1986 7),Z5791,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2878,Z7062,Z2878,Z2878⟩,Z3879⟩⟩,⟨⟨⟨Z267,(R (R Z4953 u32 32) u96 96),Z267,Z267⟩,⟨(R u121 Z1279 121),Z5498,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6639,Z2230,Z2230⟩,⟨Z3335,Z7335,Z3335,Z3335⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5110 u20 20),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1579 u23 23),(R (R Z5620 u32 32) u96 96),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2459,Z6851,Z2459,Z2459⟩,⟨Z3581,Z7548,Z3581,Z3581⟩⟩,⟨⟨Z811,(R (R Z5240 u32 32) u96 96),Z811,Z811⟩,⟨Z1819,(R Z5699 u100 100),Z1819,Z1819⟩,⟨(R u124 (R u116 Z2703 116) 124),Z6952,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,⟨Z3759,Z7729,Z3759,Z3759⟩⟩,⟨⟨(R Z1044 u23 23),Z5367,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2042,Z5817,Z2042,Z2042⟩,⟨(R u57 Z2942 57),Z7112,(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4449 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1098 u30 30),Z5391,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),Z5857,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),Z7184,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z5015,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1349 28),Z5536,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u76 Z2281 76),Z6748,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3422,Z7384,Z3422,Z3422⟩⟩,⟨⟨Z611,(R (R Z5135 u20 20) u100 100),Z611,Z611⟩,⟨(R u65 Z1703 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z6878,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3644,Z7613,Z3644,Z3644⟩⟩,⟨⟨(R Z888 u20 20),Z5271,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1902,Z5742,Z1902,Z1902⟩,⟨(R u62 Z2781 62),Z7002,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3818,Z7791,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5428,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2151,Z6245,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7265,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5061 u20 20) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5574,Z1447,Z1447⟩,⟨(R (R Z2345 u110 110) u125 125),Z6776,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3471,Z7457,Z3471,Z3471⟩⟩,⟨⟨Z663,(R Z5162 u20 20),Z663,Z663⟩,⟨Z1746,(R Z5666 u100 100),Z1746,Z1746⟩,⟨Z2585,Z6905,Z2585,Z2585⟩,⟨Z3689,Z7660,Z3689,Z3689⟩⟩,⟨⟨Z915,Z5302,Z915,Z915⟩,⟨(R Z1950 u46 46),Z5770,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2850 u23 23),Z7027,(R Z2850 u23 23),(R Z2850 u23 23)⟩,⟨Z3840,Z7827,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4915 u20 20),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u57 Z1242 57),Z5463,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6471,Z2194,Z2194⟩,⟨(R (R Z3259 u125 125) u128 128),Z7299,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5088 u20 20),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5607 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2423,Z6817,Z2423,Z2423⟩,⟨Z3522,Z7516,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),Z5197,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1777,(R Z5684 u100 100),Z1777,Z1777⟩,⟨(R u116 Z2645 116),Z6932,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3729,Z7706,Z3729,Z3729⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z5349 u32 32) u96 96),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u7 Z1993 7),Z5797,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2894,Z7073,Z2894,Z2894⟩,Z3883⟩⟩,⟨⟨⟨Z291,Z4976,Z291,Z291⟩,⟨(R u28 Z1290 28),(R (R Z5511 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2239,Z6675,Z2239,Z2239⟩,⟨Z3355,Z7339,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5116 u20 20) u32 32) u96 96),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u87 Z1597 87),(R (R Z5626 u32 32) u96 96),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6857,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3591,Z7554,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5244 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1825,(R Z5706 u100 100),Z1825,Z1825⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6962,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨Z3763,Z7771,Z3763,Z3763⟩⟩,⟨⟨(R Z1049 u23 23),Z5372,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2049,Z5827,Z2049,Z2049⟩,⟨(R u57 Z2947 57),Z7123,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4375 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4411,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1067,Z5377,Z1067,Z1067⟩,⟨Z2070,Z5839,Z2070,Z2070⟩,⟨(R u121 Z2961 121),Z7148,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4982 u32 32) u96 96),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u94 Z1319 94),(R (R Z5517 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2253,Z6717,Z2253,Z2253⟩,⟨Z3375,Z7362,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5121 u20 20) u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1672 1),(R (R Z5632 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6863,Z2489,Z2489⟩,⟨Z3606,Z7572,Z3606,Z3606⟩⟩,⟨⟨(R u65 Z851 65),(R Z5251 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,Z5714,Z1836,Z1836⟩,⟨Z2744,Z6974,Z2744,Z2744⟩,⟨Z3782,Z7777,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4467 u32 32) u96 96),Z35,Z35⟩,⟨(R u94 Z1110 94),Z5399,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 Z2115 121),Z5999,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7221,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u7 Z343 7),Z5032,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z5545,Z1381,Z1381⟩,⟨(R Z2316 u46 46),Z6759,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3430,Z7396,Z3430,Z3430⟩⟩,⟨⟨Z625,(R Z5144 u20 20),Z625,Z625⟩,⟨Z1717,(R Z5654 u100 100),Z1717,Z1717⟩,⟨(R u121 Z2544 121),Z6888,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3653,Z7620,Z3653,Z3653⟩⟩,⟨⟨Z899,Z5282,Z899,Z899⟩,⟨(R (R Z1920 u69 69) u103 103),Z5753,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u62 Z2790 62),Z7010,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3825,Z7800,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4727,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1177 87),(R (R Z5436 u32 32) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2164,Z6327,Z2164,Z2164⟩,⟨Z3211,Z7274,Z3211,Z3211⟩⟩,⟨⟨Z459,(R Z5069 u20 20),Z459,Z459⟩,⟨(R Z1472 u30 30),(R (R (R Z5589 u32 32) u96 96) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2403,Z6794,Z2403,Z2403⟩,⟨Z3491,Z7468,Z3491,Z3491⟩⟩,⟨⟨(R u94 Z684 94),(R Z5173 u20 20),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1759 u100 100),(R Z5672 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2613,Z6918,Z2613,Z2613⟩,⟨Z3708,Z7669,Z3708,Z3708⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5321,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5779,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2856,Z7047,Z2856,Z2856⟩,⟨Z3868,Z7845,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4932,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u121 Z1265 121),Z5475,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,Z6579,Z2212,Z2212⟩,⟨Z3318,Z7320,Z3318,Z3318⟩⟩,⟨⟨(R Z515 u12 12),(R Z5099 u20 20),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R (R Z5612 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2439,Z6831,Z2439,Z2439⟩,⟨Z3546,Z7533,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z725 7),Z5212,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5690 u100 100),Z1791,Z1791⟩,⟨Z2655,Z6938,Z2655,Z2655⟩,⟨Z3738,Z7714,Z3738,Z3738⟩⟩,⟨⟨Z1008,(R Z5356 u100 100),Z1008,Z1008⟩,⟨Z2030,Z5803,Z2030,Z2030⟩,⟨(R u116 Z2911 116),Z7087,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4433 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1079,Z5382,Z1079,Z1079⟩,⟨(R (R Z2080 u72 72) u103 103),Z5844,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7159,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4986 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5524 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2269,Z6724,Z2269,Z2269⟩,⟨Z3385,Z7366,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R (R Z5126 u20 20) u32 32) u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1689 65),(R (R Z5637 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6868,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3611,Z7601,Z3611,Z3611⟩⟩,⟨⟨Z859,(R Z5255 u100 100),Z859,Z859⟩,⟨(R Z1844 u52 52),Z5732,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6978,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3787,Z7782,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4511 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1119 94),Z5404,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u121 Z2123 121),Z6029,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3057 121),Z7241,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5042,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u92 92),Z5558,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2321,Z6764,Z2321,Z2321⟩,⟨Z3446,Z7428,Z3446,Z3446⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5150 u20 20),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1726,(R Z5658 u100 100),Z1726,Z1726⟩,⟨(R u121 Z2551 121),Z6893,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,Z7636,Z3661,Z3661⟩⟩,⟨⟨Z906,Z5292,Z906,Z906⟩,⟨Z1924,Z5757,Z1924,Z1924⟩,⟨Z2827,Z7018,Z2827,Z2827⟩,⟨Z3829,Z7812,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4907 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5440 u32 32) u96 96),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6379,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R Z3233 u64 64),Z7282,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5078 u20 20),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u94 Z1478 94),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2409,Z6800,Z2409,Z2409⟩,⟨Z3501,Z7478,Z3501,Z3501⟩⟩,⟨⟨(R u94 Z692 94),(R Z5179 u20 20),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1763,(R Z5676 u100 100),Z1763,Z1763⟩,⟨(R Z2635 u52 52),Z6924,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3715,Z7677,Z3715,Z3715⟩⟩,⟨⟨Z945,(R (R (R Z5340 u32 32) u96 96) u100 100),Z945,Z945⟩,⟨(R (R Z1976 u110 110) u118 118),Z5785,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u87 Z2866 87),Z7059,(R u87 Z2866 87),(R u87 Z2866 87)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4945,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1274 121),Z5494,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z6611,Z2224,Z2224⟩,⟨Z3323,Z7327,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z522 76),(R Z5105 u20 20),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5617 u32 32) u96 96),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R (R Z2452 u79 79) u103 103),Z6848,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3566,Z7540,Z3566,Z3566⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z5235 u32 32) u96 96) u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5695 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6945,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,⟨Z3754,Z7720,Z3754,Z3754⟩⟩,⟨⟨(R Z1017 u92 92),(R Z5360 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2036,Z5808,Z2036,Z2036⟩,⟨(R u57 Z2938 57),Z7092,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4443 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,Z5387,Z1086,Z1086⟩,⟨(R u57 Z2089 57),Z5853,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),Z7167,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4996 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1346 28),(R Z5529 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u76 Z2275 76),Z6732,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3412,Z7378,Z3412,Z3412⟩⟩,⟨⟨Z602,(R (R Z5131 u20 20) u100 100),Z602,Z602⟩,⟨(R u65 Z1698 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6873,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,Z7607,Z3632,Z3632⟩⟩,⟨⟨Z884,Z5264,Z884,Z884⟩,⟨Z1894,Z5738,Z1894,Z1894⟩,⟨(R u62 Z2774 62),Z6988,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3803,Z7787,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5411,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2131,Z6077,Z2131,Z2131⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7259,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u65 Z418 65),Z5050,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),Z5569,(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60)⟩,⟨Z2339,Z6773,Z2339,Z2339⟩,⟨Z3456,Z7454,Z3456,Z3456⟩⟩,⟨⟨Z653,(R Z5157 u20 20),Z653,Z653⟩,⟨Z1735,(R Z5663 u100 100),Z1735,Z1735⟩,⟨(R Z2581 u52 52),Z6897,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3675,Z7655,Z3675,Z3675⟩⟩,⟨⟨Z912,Z5298,Z912,Z912⟩,⟨Z1937,Z5767,Z1937,Z1937⟩,⟨Z2836,Z7023,Z2836,Z2836⟩,⟨Z3835,Z7822,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4911 u20 20),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5458,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2189,Z6457,Z2189,Z2189⟩,⟨Z3256,Z7294,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z479 76),(R Z5083 u20 20),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1499 u125 125),(R (R Z5598 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2415,Z6812,Z2415,Z2415⟩,⟨Z3517,Z7507,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R Z5186 u20 20),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1768,(R Z5681 u100 100),Z1768,Z1768⟩,⟨(R u116 Z2642 116),Z6928,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3722,Z7701,Z3722,Z3722⟩⟩,⟨⟨(R u87 Z954 87),(R (R Z5346 u32 32) u96 96),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u7 Z1987 7),Z5793,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2881,Z7063,Z2881,Z2881⟩,Z3880⟩⟩,⟨⟨⟨Z268,Z4960,Z268,Z268⟩,⟨(R u121 Z1280 121),Z5500,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,Z6653,Z2233,Z2233⟩,⟨Z3351,Z7336,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z573 76),(R Z5111 u20 20),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u87 Z1590 87),(R (R Z5621 u32 32) u96 96),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2461,Z6852,Z2461,Z2461⟩,⟨Z3585,Z7549,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5241 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,(R Z5701 u100 100),Z1820,Z1820⟩,⟨(R u116 Z2705 116),Z6953,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3760,Z7731,Z3760,Z3760⟩⟩,⟨⟨(R Z1046 u23 23),Z5368,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2044,Z5820,Z2044,Z2044⟩,⟨(R u57 Z2943 57),Z7113,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4451 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1101 u30 30),Z5393,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2097 57),Z5859,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3033 57),Z7185,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z5025,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1350 28),Z5539,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6752,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3424,Z7387,Z3424,Z3424⟩⟩,⟨⟨Z615,(R (R Z5137 u20 20) u100 100),Z615,Z615⟩,⟨(R u65 Z1704 65),(R (R Z5647 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6884,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z7614,Z3645,Z3645⟩⟩,⟨⟨Z891,Z5272,Z891,Z891⟩,⟨Z1903,Z5743,Z1903,Z1903⟩,⟨(R u62 Z2783 62),Z7003,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3821,Z7793,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2157 u46 46),Z6269,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7267,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5063 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5583,Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),Z6785,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,Z7458,Z3472,Z3472⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5164 u20 20),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1755,(R Z5667 u100 100),Z1755,Z1755⟩,⟨(R Z2586 u52 52),Z6910,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3690,Z7661,Z3690,Z3690⟩⟩,⟨⟨Z916,Z5303,Z916,Z916⟩,⟨Z1951,Z5771,Z1951,Z1951⟩,⟨(R Z2851 u23 23),Z7028,(R Z2851 u23 23),(R Z2851 u23 23)⟩,⟨Z3841,Z7829,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4918 u20 20),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1244 57),Z5464,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2196,Z6509,Z2196,Z2196⟩,⟨(R (R Z3260 u125 125) u128 128),Z7300,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z486,(R (R (R Z5089 u20 20) u32 32) u96 96),Z486,Z486⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5608 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2426,Z6818,Z2426,Z2426⟩,⟨Z3524,Z7517,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z5202,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1782,(R Z5686 u100 100),Z1782,Z1782⟩,⟨(R u116 Z2646 116),Z6933,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3732,Z7707,Z3732,Z3732⟩⟩,⟨⟨(R Z967 u67 67),(R (R Z5351 u32 32) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u7 Z1995 7),Z5798,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7074,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨Z292,Z4978,Z292,Z292⟩,⟨(R u28 Z1291 28),(R (R Z5512 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2242,Z6705,Z2242,Z2242⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5117 u20 20) u32 32) u96 96),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5627 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6858,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3593,Z7556,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5246 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z5710,Z1827,Z1827⟩,⟨Z2719,Z6965,Z2719,Z2719⟩,⟨Z3775,Z7772,Z3775,Z3775⟩⟩,⟨⟨(R u87 Z1053 87),Z5373,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2052,Z5831,Z2052,Z2052⟩,⟨(R u57 Z2948 57),Z7127,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1074 u69 69),Z5378,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z2077 u100 100) u103 103),Z5840,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z2962 121),Z7152,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4983 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u94 Z1320 94),(R (R Z5518 u32 32) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6719,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3378,Z7363,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5122 u20 20) u32 32) u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1674 1),(R (R Z5633 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2498,Z6864,Z2498,Z2498⟩,⟨Z3608,Z7582,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z853 65),(R Z5252 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u52 52),Z5716,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2757,Z6975,Z2757,Z2757⟩,⟨Z3783,Z7778,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4469 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1113 94),Z5400,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u121 Z2117 121),Z6003,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7223,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u7 Z344 7),Z5036,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5552,Z1386,Z1386⟩,⟨(R Z2318 u46 46),Z6760,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3441,Z7405,Z3441,Z3441⟩⟩,⟨⟨Z632,(R Z5145 u20 20),Z632,Z632⟩,⟨Z1720,(R Z5655 u100 100),Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3654,Z7622,Z3654,Z3654⟩⟩,⟨⟨Z902,Z5286,Z902,Z902⟩,⟨(R (R Z1921 u69 69) u103 103),Z5754,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u62 Z2792 62),Z7015,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3826,Z7802,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4904 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R (R Z5437 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2171,Z6371,Z2171,Z2171⟩,⟨Z3228,Z7275,Z3228,Z3228⟩⟩,⟨⟨(R Z461 u12 12),(R Z5070 u20 20),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u94 Z1474 94),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2404,Z6795,Z2404,Z2404⟩,⟨Z3495,Z7469,Z3495,Z3495⟩⟩,⟨⟨(R u94 Z686 94),(R Z5174 u20 20),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1760 u100 100),(R Z5673 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2629,Z6919,Z2629,Z2629⟩,⟨Z3710,Z7673,Z3710,Z3710⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z5324,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R Z1973 u118 118),Z5780,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u87 Z2860 87),Z7054,(R u87 Z2860 87),(R u87 Z2860 87)⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4933,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1268 121),Z5478,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z6581,Z2213,Z2213⟩,⟨Z3319,Z7321,Z3319,Z3319⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5102 u20 20) u32 32) u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1565,(R (R Z5613 u32 32) u96 96),Z1565,Z1565⟩,⟨(R (R Z2449 u79 79) u103 103),Z6832,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3547,Z7535,Z3547,Z3547⟩⟩,⟨⟨Z758,(R (R Z5222 u32 32) u96 96),Z758,Z758⟩,⟨Z1805,(R Z5692 u100 100),Z1805,Z1805⟩,⟨Z2658,Z6939,Z2658,Z2658⟩,⟨Z3739,Z7715,Z3739,Z3739⟩⟩,⟨⟨(R u116 Z1009 116),(R Z5357 u100 100),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2032,Z5804,Z2032,Z2032⟩,⟨(R u116 Z2923 116),Z7088,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R (R Z4139 u20 20) u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4435 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1080,Z5383,Z1080,Z1080⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5846,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7162,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4987 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1341,(R Z5526 u100 100),Z1341,Z1341⟩,⟨(R u124 Z2271 124),Z6725,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3386,Z7367,Z3386,Z3386⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z5127 u20 20) u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u65 Z1692 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2505 u128 128),Z6869,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3613,Z7604,Z3613,Z3613⟩⟩,⟨⟨Z864,(R Z5257 u100 100),Z864,Z864⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R (R Z2769 u118 118) u125 125),Z6979,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3789,Z7783,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4541,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1125 u118 118),Z5405,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),Z6031,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),Z7242,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5043,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),Z5562,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2332,Z6767,Z2332,Z2332⟩,⟨Z3447,Z7438,Z3447,Z3447⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5151 u20 20),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1729,(R Z5659 u100 100),Z1729,Z1729⟩,⟨Z2556,Z6894,Z2556,Z2556⟩,⟨Z3663,Z7637,Z3663,Z3663⟩⟩,⟨⟨Z909,Z5293,Z909,Z909⟩,⟨Z1925,Z5760,Z1925,Z1925⟩,⟨Z2830,Z7019,Z2830,Z2830⟩,⟨Z3830,Z7814,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4908 u20 20) u32 32) u96 96),Z87,Z87⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R Z5442 u32 32) u96 96),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨(R Z2186 u122 122),Z6425,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3234 u64 64),Z7283,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z5079 u20 20),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u94 Z1479 94),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2412,Z6806,Z2412,Z2412⟩,⟨Z3503,Z7495,Z3503,Z3503⟩⟩,⟨⟨(R u94 Z695 94),(R Z5180 u20 20),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1764 u100 100),(R Z5677 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2637 u52 52),Z6925,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3716,Z7678,Z3716,Z3716⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z5342 u32 32) u96 96),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u7 Z1981 7),Z5787,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u87 Z2869 87),Z7060,(R u87 Z2869 87),(R u87 Z2869 87)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4947,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z5495,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,Z6633,Z2226,Z2226⟩,⟨Z3325,Z7329,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z529 76),(R Z5106 u20 20),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R Z5618 u32 32) u96 96),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6849,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3569,Z7542,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5237 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5697 u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u116 Z2699 116),Z6946,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3756,Z7722,Z3756,Z3756⟩⟩,⟨⟨Z1023,(R Z5362 u100 100),Z1023,Z1023⟩,⟨Z2038,Z5810,Z2038,Z2038⟩,⟨(R u57 Z2939 57),Z7101,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4445 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,Z5389,Z1088,Z1088⟩,⟨(R u57 Z2091 57),Z5854,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3030 57),Z7179,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5001 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1347 28),(R Z5531 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6733,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3413,Z7379,Z3413,Z3413⟩⟩,⟨⟨Z605,(R (R Z5132 u20 20) u100 100),Z605,Z605⟩,⟨(R u65 Z1700 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6874,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7608,Z3635,Z3635⟩⟩,⟨⟨(R Z885 u20 20),Z5265,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1895,Z5739,Z1895,Z1895⟩,⟨(R u62 Z2777 62),Z6989,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3805,Z7788,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5414,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2136,Z6079,Z2136,Z2136⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7261,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z5053,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60),Z5572,(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60),(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6774,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3469,Z7455,Z3469,Z3469⟩⟩,⟨⟨Z654,(R Z5158 u20 20),Z654,Z654⟩,⟨Z1743,(R Z5664 u100 100),Z1743,Z1743⟩,⟨(R Z2582 u52 52),Z6898,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3677,Z7656,Z3677,Z3677⟩⟩,⟨⟨Z913,Z5299,Z913,Z913⟩,⟨(R Z1945 u46 46),Z5768,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2842,Z7024,Z2842,Z2842⟩,⟨Z3837,Z7823,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4912 u20 20),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1235,Z5459,Z1235,Z1235⟩,⟨Z2190,Z6463,Z2190,Z2190⟩,⟨Z3257,Z7295,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z480 76),(R Z5085 u20 20),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5602 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2418,Z6813,Z2418,Z2418⟩,⟨Z3519,Z7508,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R Z5187 u20 20),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1771,(R Z5682 u100 100),Z1771,Z1771⟩,⟨(R u116 Z2643 116),Z6929,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3725,Z7704,Z3725,Z3725⟩⟩,⟨⟨(R u87 Z956 87),(R (R Z5347 u32 32) u96 96),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u7 Z1990 7),Z5795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2882,Z7068,Z2882,Z2882⟩,Z3881⟩⟩,⟨⟨⟨Z269,Z4963,Z269,Z269⟩,⟨Z1282,Z5507,Z1282,Z1282⟩,⟨Z2235,Z6655,Z2235,Z2235⟩,⟨Z3352,Z7337,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z574 76),(R Z5112 u20 20),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1592,(R (R Z5622 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2463,Z6855,Z2463,Z2463⟩,⟨Z3586,Z7552,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5242 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z5702 u100 100),Z1822,Z1822⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6954,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,⟨Z3761,Z7769,Z3761,Z3761⟩⟩,⟨⟨(R Z1047 u23 23),Z5369,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2047,Z5823,Z2047,Z2047⟩,⟨(R u57 Z2945 57),Z7117,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4455 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5396,Z1105,Z1105⟩,⟨(R u57 Z2099 57),Z5861,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3034 57),Z7196,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),Z5026,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1351 28),Z5541,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6756,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3425,Z7388,Z3425,Z3425⟩⟩,⟨⟨Z620,(R Z5138 u20 20),Z620,Z620⟩,⟨Z1706,(R (R Z5649 u32 32) u96 96),Z1706,Z1706⟩,⟨(R u121 Z2538 121),Z6885,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3647,Z7615,Z3647,Z3647⟩⟩,⟨⟨Z892,Z5276,Z892,Z892⟩,⟨Z1905,Z5744,Z1905,Z1905⟩,⟨(R u62 Z2786 62),Z7004,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3822,Z7795,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5433 u32 32) u96 96),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2159 u46 46),Z6271,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7268,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5064 u20 20),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,Z5585,Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z6786,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3473,Z7461,Z3473,Z3473⟩⟩,⟨⟨Z679,(R Z5165 u20 20),Z679,Z679⟩,⟨Z1756,(R Z5668 u100 100),Z1756,Z1756⟩,⟨(R u116 Z2590 116),Z6911,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3691,Z7662,Z3691,Z3691⟩⟩,⟨⟨Z917,Z5304,Z917,Z917⟩,⟨Z1954,Z5775,Z1954,Z1954⟩,⟨Z2852,Z7031,Z2852,Z2852⟩,⟨Z3854,Z7831,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4920 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1245 57),Z5466,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,Z6511,Z2198,Z2198⟩,⟨(R (R Z3261 u125 125) u128 128),Z7301,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z491,(R Z5093 u20 20),Z491,Z491⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5609 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2427,Z6821,Z2427,Z2427⟩,⟨Z3531,Z7518,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),Z5204,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z5687 u100 100),Z1787,Z1787⟩,⟨(R u116 Z2647 116),Z6934,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3733,Z7708,Z3733,Z3733⟩⟩,⟨⟨(R u116 Z1000 116),(R Z5352 u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u7 Z1996 7),Z5799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7075,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R (R Z4979 u32 32) u96 96) u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1296,(R (R Z5514 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2243,Z6713,Z2243,Z2243⟩,⟨Z3359,Z7342,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5118 u20 20) u32 32) u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,(R (R Z5628 u32 32) u96 96),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z6859,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3594,Z7557,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z5247 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,Z5711,Z1829,Z1829⟩,⟨Z2735,Z6967,Z2735,Z2735⟩,⟨Z3776,Z7773,Z3776,Z3776⟩⟩,⟨⟨Z1056,Z5374,Z1056,Z1056⟩,⟨Z2053,Z5834,Z2053,Z2053⟩,⟨(R u121 Z2955 121),Z7139,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4387⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27327 ok27327)
