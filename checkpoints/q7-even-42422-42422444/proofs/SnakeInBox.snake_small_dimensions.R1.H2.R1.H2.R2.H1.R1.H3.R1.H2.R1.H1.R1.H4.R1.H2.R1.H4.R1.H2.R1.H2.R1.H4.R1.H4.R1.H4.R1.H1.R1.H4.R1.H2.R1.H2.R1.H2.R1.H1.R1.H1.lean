import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38365 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375389) (lf 90117) (lf 90117)) (node (lf 2214846487) (lf 9150539909450900865052) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 1103503963624030216) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426865737) (lf 828759094365454384) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 352267) (lf 3490121) (lf 352267) (lf 352267)) (node (lf 8412526040113556504708) (lf 900818886352961588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 5460866824533992112136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603338648727339076)) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (node (lf 97318390292645) (lf 9150620988537844842550) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 693631315408535564) (lf 110514274869385) (lf 110514274869385)) (lf 61030076833871)) (node (node (lf 31337759285257) (lf 954846689523925016) (lf 31337759285257) (lf 31337759285257)) (node (lf 1387137825643986964) (lf 9150566955237920948296) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107603027) (lf 7453205266386399789082) (lf 6107603027) (lf 6107603027)) (lf 16577650871))) (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 35736342700049) (lf 8633886968994110799916) (lf 35736342700049) (lf 35736342700049)) (node (lf 855787295844221098) (lf 1103489670777962516) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733439179) (lf 7453376422963449479230) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 112711552966797) (lf 3424599) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 8633995059783214399540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 675614716802023432) (lf 117111478853765) (lf 117111478853765)) (lf 108203214782563847118798886)) (node (node (lf 117110136283283) (lf 136347495432199) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 954873077803057216) (lf 4228243499) (lf 4228243499)) (node (lf 981897982156300482) (lf 765688909446594572) (lf 981897982156300482) (lf 981897982156300482)) (lf 16040943847)) (node (node (lf 101715631349909) (lf 963853889584152600) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638441930775) (lf 1117004865827766348) (lf 34638441930775) (lf 34638441930775)) (node (lf 46734814781461) (lf 828750299346173984) (lf 46734814781461) (lf 46734814781461)) (lf 1941693))) (node (node (node (lf 11074084997) (lf 3375413) (lf 11074084997) (lf 11074084997)) (node (lf 6644097059) (lf 1116987273641459756) (lf 6644097059) (lf 6644097059)) (node (lf 96111964126363120197550110) (lf 134701180977188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1826911)) (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 101166882259080) (lf 9150639001836842729524) (lf 101166882259080) (lf 101166882259080)) (node (lf 98530627489893313900199942) (lf 891787498916200456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 57731273498697)) (node (node (lf 7822230220957885309060) (lf 6641530511643681980440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 116554675683392) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 7231817312605183361044) (lf 112713566560397) (lf 112713566560397)) (lf 1666396739890462770)) (node (node (lf 120409073885339) (lf 7822194192156302082076) (lf 120409073885339) (lf 120409073885339)) (node (lf 135802102669479) (lf 9150566962934502342742) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 765702103586127908) (lf 52232775720983) (lf 52232775720983)) (lf 3195139))) (node (node (node (lf 1630343) (lf 3506491) (lf 1630343) (lf 1630343)) (node (lf 10773348927598900822020) (lf 8486529189186280128556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362543137) (lf 134702523154488) (lf 4362543137) (lf 4362543137)) (lf 1859683)) (node (node (lf 10805715081) (lf 3244399) (lf 10805715081) (lf 10805715081)) (node (lf 129204361715875) (lf 9150485880549023481910) (lf 129204361715875) (lf 129204361715875)) (node (lf 8486466157489772093574) (lf 8191020978444014092300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1071986469458690250)) (node (node (lf 963870386017198214) (lf 810731500105793560) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 3959857203) (lf 126450683084864) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 6789122477532624715798) (lf 13893198023) (lf 13893198023)) (lf 2023543)) (node (node (lf 88521223397525) (lf 9150422815860589019164) (lf 88521223397525) (lf 88521223397525)) (node (lf 35737953558581) (lf 9150621013826612281444) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108003719927611542) (lf 909818391173873702) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211535)))) (node (node (node (node (lf 155659) (lf 3522845) (lf 155659) (lf 155659)) (node (lf 4228112411) (lf 9150566931048665137180) (lf 4228112411) (lf 4228112411)) (node (lf 1116994424628740248) (lf 1103466580496564236) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 53332287234073) (lf 891809489148756016) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 42333143932933) (lf 3440973) (lf 42333143932933) (lf 42333143932933)) (node (lf 10847144907794593103878) (lf 981883680853590068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530505183301) (lf 6051162634893771505672) (lf 55530505183301) (lf 55530505183301)) (lf 125909316706469)) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936768500368374268044) (lf 1035930175722225722) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 7231844329804901122060) (lf 1663051) (lf 1663051)) (lf 1648378493627121710)) (node (node (lf 48930482233353) (lf 1053925882802470936) (lf 48930482233353) (lf 48930482233353)) (node (lf 103915996995733) (lf 8634112164368642523208) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430150867) (lf 828746999737548826) (lf 14430150867) (lf 14430150867)) (lf 8121032793))) (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046201075363972919820304) (lf 819749696624312364) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 855786745484361882) (lf 1103489670912180246) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999920078253867210) (lf 891820485338775620) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 918828892453732493) (lf 3440987) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416589991) (lf 9150539922645040398388) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 6789122469836043321352) (lf 125907840311429) (lf 125907840311429)) (lf 127008828350631)) (node (node (lf 99516071190661) (lf 1117004865827602439) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 1035937872303685696) (lf 7449600047) (lf 7449600047)) (node (lf 1053962173398212802) (lf 828739303156154380) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040911023)) (node (node (lf 720660063086346376) (lf 9150566928849641881624) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 65425170161703) (lf 9150639015030982262860) (lf 65425170161703) (lf 65425170161703)) (node (lf 1531270608053633044) (lf 7453376406470775062560) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577847487))) (node (node (node (lf 13221601413) (lf 3506485) (lf 13221601413) (lf 13221601413)) (node (lf 15235063971) (lf 7822338316140471222316) (lf 15235063971) (lf 15235063971)) (node (lf 11732412989545260630046) (lf 134701315194918) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 12913153249393756454942)) (node (node (lf 113261375783046) (lf 3359079) (lf 113261375783046) (lf 113261375783046)) (node (lf 58827831877675) (lf 900819985864589366) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768159698950) (lf 5682263784414951669772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13282196222757368004680)) (node (node (lf 84022336846697872777953286) (lf 7895909108658213191704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215908654132681342992) (lf 1117009263874179136) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854107422429315212) (lf 7231844334202947633172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007219)) (node (node (lf 119859250954395) (lf 9150359765465805717532) (lf 119859250954395) (lf 119859250954395)) (node (lf 100617327796375) (lf 9150611998930776129622) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151126) (lf 792723701350400036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 3244351) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 819754092523339828) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033730115) (lf 134702925938750) (lf 5033730115) (lf 5033730115)) (lf 15504023779)) (node (node (lf 1319057) (lf 3342703) (lf 1319057) (lf 1319057)) (node (lf 1053937981860438178) (lf 954863183003811894) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729259987013) (lf 6051207673089068548108) (lf 57729259987013) (lf 57729259987013)) (lf 1071985919098699946)) (node (node (lf 13745439023113) (lf 7896017195049270280216) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 1053967664244621376) (lf 12148170915) (lf 12148170915)) (node (lf 16040714439) (lf 6272631657866327261206) (lf 16040714439) (lf 16040714439)) (lf 7986798679)) (node (node (lf 121506572230805) (lf 963856087936139292) (lf 121506572230805) (lf 121506572230805)) (node (lf 66524816023607) (lf 1103463281693196296) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106603593) (lf 792726999885283370) (lf 48934106603593) (lf 48934106603593)) (lf 3326223)))) (node (node (node (node (lf 548883) (lf 3293473) (lf 548883) (lf 548883)) (node (lf 6375858207) (lf 9150611967044938924060) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629418) (lf 1103478675124649996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 891813887195267128) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745419427) (lf 1053941275965259828) (lf 11745419427) (lf 11745419427)) (node (lf 117111478853827) (lf 5534689829625983565832) (lf 117111478853827) (lf 117111478853827)) (lf 9003074083391570215076)) (node (node (lf 46732801155093) (lf 94567060471852) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709974640019669132) (lf 9150539925943575281722) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410416455883) (lf 720652913172807692) (lf 120410416455883) (lf 120410416455883)) (lf 1958123)) (node (node (lf 84628054252196339615170568) (lf 900803494800850968) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103915996881045) (lf 954875277631717452) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698602707) (lf 765699903489130528) (lf 14698602707) (lf 14698602707)) (lf 13872496543862660726840))) (node (node (node (lf 2483101701) (lf 3440941) (lf 2483101701) (lf 2483101701)) (node (lf 88521156264080) (lf 9150422824656682041388) (lf 88521156264080) (lf 88521156264080)) (node (lf 12685058221) (lf 1103472079396962336) (lf 12685058221) (lf 12685058221)) (node (lf 999919527894007962) (lf 909835983359918150) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 647185) (lf 3162463) (lf 647185) (lf 647185)) (node (lf 11879620745) (lf 9150566944242804670516) (lf 11879620745) (lf 11879620745)) (node (lf 8412634141899923931268) (lf 6493992579054663139336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 135805189808295)) (node (node (lf 117108525670533) (lf 1117010364392734806) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040468655) (lf 963882476215304256) (lf 16040468655) (lf 16040468655)) (node (lf 182524098199564) (lf 891789699013197836) (lf 182524098199564) (lf 182524098199564)) (lf 1941681)) (node (node (lf 828750302635262088) (lf 1116976278525444120) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 93696104703966975552176150) (lf 9150566961834990714964) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364932) (lf 7453232293481722200100) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16510730430))) (node (node (node (lf 7231862348606289805445) (lf 3178809) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013887651) (lf 954857685445673004) (lf 12013887651) (lf 12013887651)) (node (lf 105015844192430) (lf 1103489672254357546) (lf 105015844192430) (lf 105015844192430)) (lf 14967070935)) (node (node (lf 3288473613) (lf 3309929) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 981884780365217846) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007486189767) (lf 6272559594774731063308) (lf 127007486189767) (lf 127007486189767)) (lf 1630363545429098570)) (node (node (lf 84023517546408279781031942) (lf 7379472332187444281368) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 1035945568885194816) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 6272631656766815633428) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 18143888236565) (lf 8633886960198017777692) (lf 18143888236565) (lf 18143888236565)) (node (lf 135801968320663) (lf 1035947767908532314) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 909817291662245924) (lf 122609976631447) (lf 122609976631447)) (lf 3293449))) (node (node (node (lf 110511187370117) (lf 3547567) (lf 110511187370117) (lf 110511187370117)) (node (lf 15369347237) (lf 8043600170231632674868) (lf 15369347237) (lf 15369347237)) (node (lf 13624713411) (lf 134703462678598) (lf 13624713411) (lf 13624713411)) (lf 15772475619)) (node (node (lf 1812111379) (lf 3424627) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 8486466144289054965814) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 675616915825278988) (lf 57729259986953) (lf 57729259986953)) (lf 15906726061)) (node (node (lf 31338296188951) (lf 819738699360550936) (lf 31338296188951) (lf 31338296188951)) (node (lf 12282388627) (lf 1117021358502264896) (lf 12282388627) (lf 12282388627)) (node (lf 1695945) (lf 792716003695263766) (lf 1695945) (lf 1695945)) (lf 16712130791)) (node (node (lf 121506572181645) (lf 1116978477548437532) (lf 121506572181645) (lf 121506572181645)) (node (lf 66524279119897) (lf 1103473177297993736) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769431) (lf 7453367404769078444074) (lf 66526963769431) (lf 66526963769431)) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 35736342732825) (lf 810742495222071340) (lf 35736342732825) (lf 35736342732825)) (node (lf 105016045559963) (lf 134699570495500) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558297154224209946) (lf 909828286778523704) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 112711552868493) (lf 3490133) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503581351) (lf 900818887963639860) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182403) (lf 666607517547266056) (lf 125908377182403) (lf 125908377182403)) (lf 61029942616103)) (node (node (lf 99516071190675) (lf 6442975239) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 1116994970223116346) (lf 3288719399) (lf 3288719399)) (node (lf 129207314784459) (lf 738667311682322444) (lf 129207314784459) (lf 129207314784459)) (lf 16040911055)) (node (node (lf 88520954929289) (lf 9150503878454858579992) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857884217955877012) (lf 9150548943038434689100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698569875) (lf 7231952427191074488352) (lf 14698569875) (lf 14698569875)) (lf 2007277))) (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 94564442964012) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 1103475378200330276) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 111057654448202) (lf 14832804045) (lf 14832804045))) (node (node (lf 647215) (lf 3490145) (lf 647215) (lf 647215)) (node (lf 101166882275492) (lf 8634103146174271488052) (lf 101166882275492) (lf 101166882275492)) (node (lf 1630279) (lf 828737104132898824) (lf 1630279) (lf 1630279)) (lf 1108012517094375590)) (node (node (lf 7822122132367603810436) (lf 136348502524000) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 1053954470104891456) (lf 12819226791) (lf 12819226791)) (node (lf 14832738507) (lf 5903633724897170210836) (lf 14832738507) (lf 14832738507)) (lf 974899)) (node (node (lf 85231410240267290920763402) (lf 6641602571436743295004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107957911) (lf 9150611997831264501844) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653250196) (lf 7231889378995314442276) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 991329))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 55528357404707) (lf 9150548925446248644652) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738356162593) (lf 134701986283568) (lf 35738356162593) (lf 35738356162593)) (lf 6510338137)) (node (node (lf 9731940489) (lf 3441003) (lf 9731940489) (lf 9731940489)) (node (lf 102815948431523) (lf 1053942375476887606) (lf 102815948431523) (lf 102815948431523)) (node (lf 127008023109831) (lf 7231790286609372577804) (lf 127008023109831) (lf 127008023109831)) (lf 131407411962059)) (node (node (lf 118209782145171) (lf 8486276976612030644248) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879686289) (lf 1026940568519524416) (lf 11879686289) (lf 11879686289)) (node (lf 1695947) (lf 792714904183635988) (lf 1695947) (lf 1695947)) (lf 2040053)) (node (node (lf 1279039888305635348) (lf 7822239228152575868956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076626847213796245654) (lf 1053967664244621408) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 828753597881057318) (lf 135804116066455) (lf 135804116066455)) (lf 3244301))) (node (node (node (lf 13490135177) (lf 3260743) (lf 13490135177) (lf 13490135177)) (node (lf 99517413499013) (lf 9150404814656219037748) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161600707) (lf 134705073340504) (lf 14161600707) (lf 14161600707)) (lf 15772442787)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 1035927976699232310) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 7231817308207136849932) (lf 57730333745161) (lf 57730333745161)) (lf 15906676941)) (node (node (lf 48932092846103) (lf 837753100017549336) (lf 48932092846103) (lf 48932092846103)) (node (lf 1482805) (lf 8412670170690432434248) (lf 1482805) (lf 1482805)) (node (lf 1646737) (lf 82470352125974) (lf 1646737) (lf 1646737)) (lf 2023639)) (node (node (lf 8117414157133615939724) (lf 954848889352650780) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12416639157) (lf 1103489669972656136) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882073) (lf 891806190613872682) (lf 66526426882073) (lf 66526426882073)) (lf 3195163))))) (node (node (node (node (node (lf 155653) (lf 3440925) (lf 155653) (lf 155653)) (node (lf 4228128799) (lf 963856088607408156) (lf 4228128799) (lf 4228128799)) (node (lf 12416622745) (lf 134699302060040) (lf 12416622745) (lf 12416622745)) (node (lf 48933972287513) (lf 855780692129726512) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 614411) (lf 3195211) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 918833285130879028) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 5534653800828964536328) (lf 1613893) (lf 1613893)) (lf 1603338648727339044)) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 97318390292621) (lf 9150639002936354357302) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 6051252709085342334988) (lf 13490512009) (lf 13490512009)) (lf 61030076833839)) (node (node (lf 48929945329673) (lf 963853888912883736) (lf 48929945329673) (lf 48929945329673)) (node (lf 1387139475112755220) (lf 1026930672914923592) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6107619411) (lf 720660608680460314) (lf 6107619411) (lf 6107619411)) (lf 2039929))) (node (node (node (lf 1335443) (lf 3326247) (lf 1335443) (lf 1335443)) (node (lf 53330676293657) (lf 9150395803058917769260) (lf 53330676293657) (lf 53330676293657)) (node (lf 855787295844221082) (lf 1103490770289606676) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 891817185730150462) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 774704907479523460) (lf 3490135) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879637157) (lf 9150503893848021368884) (lf 11879637157) (lf 11879637157)) (node (lf 125907571875973) (lf 675614717875765256) (lf 125907571875973) (lf 125907571875973)) (lf 108203214755541699262988326)) (node (node (lf 86321931657349) (lf 136348502523968) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 963880277192015936) (lf 7449468971) (lf 7449468971)) (node (lf 1053955576194228418) (lf 7305703363693911605260) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 16040943823)) (node (node (lf 101715094446217) (lf 8412679151501408124952) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772698647) (lf 8486529206778466173004) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 855771896036704288) (lf 48933972254741) (lf 48933972254741)) (lf 1810621))) (node (node (node (lf 13221568645) (lf 3391797) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 900814489917128748) (lf 11208532131) (lf 11208532131)) (node (lf 11732417495893935570974) (lf 134701181108260) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 53332690034775)) (node (node (lf 1433735) (lf 3457381) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 837769590544482358) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 891787499989942280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755017)) (node (node (lf 1237015) (lf 6715317487938654404632) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 1026937269984591936) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13758931085) (lf 7305604288900155785236) (lf 13758931085) (lf 13758931085)) (lf 2023669)) (node (node (lf 120409073868947) (lf 7895981168451274506268) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802102669463) (lf 1026938369496318038) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 7010555471708161441828) (lf 48934106488855) (lf 48934106488855)) (lf 3252619))) (node (node (node (lf 1122313) (lf 3522875) (lf 1122313) (lf 1122313)) (node (lf 11611185315) (lf 9150611975841031946284) (lf 11611185315) (lf 11611185315)) (node (lf 4362477601) (lf 134702523285560) (lf 4362477601) (lf 4362477601)) (lf 6913040483)) (node (node (lf 11879456905) (lf 3260783) (lf 11879456905) (lf 11879456905)) (node (lf 129205167055019) (lf 7822338321638029361206) (lf 129205167055019) (lf 129205167055019)) (node (lf 8486466157489704943750) (lf 666609717644263436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071986469458690218)) (node (node (lf 963870385950048390) (lf 7379508360984463310872) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959873587) (lf 128649974775872) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 7231844335302459260950) (lf 14966972619) (lf 14966972619)) (lf 8121147495)) (node (node (lf 88521223397517) (lf 900805692213428252) (lf 88521223397517) (lf 88521223397517)) (node (lf 31339772813337) (lf 9150639028225121796196) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553853078) (lf 8781559997477323096102) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244303)))) (node (node (node (node (lf 286731) (lf 3178785) (lf 286731) (lf 286731)) (node (lf 6375596059) (lf 1026906483659112476) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 1103469879031496716) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 96764003287088) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 42334217805837) (lf 3457357) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144912192639614982) (lf 98962489475124) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55531042054213) (lf 6272523563778688778248) (lf 55531042054213) (lf 55531042054213)) (lf 1099008066820260036)) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 1053944574500143162) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 58829979623499) (lf 7305631306099873546252) (lf 58829979623499) (lf 58829979623499)) (lf 1648378493358686254)) (node (node (lf 48932092911641) (lf 1116976278525181976) (lf 48932092911641) (lf 48932092911641)) (node (lf 99517816152213) (lf 9150620998433449492552) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698586323) (lf 7453376403172240179226) (lf 14698586323) (lf 14698586323)) (lf 8121032761))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 8412535047308448284716) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12685107381) (lf 134700241453078) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253867162) (lf 909834883848290372) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 918828892453707908) (lf 3473755) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879637129) (lf 963869282746941492) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182341) (lf 720650713075810312) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941383)) (node (node (lf 117108257235077) (lf 963886877550231636) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 1053952271081603136) (lf 11879702699) (lf 11879702699)) (node (lf 1679437) (lf 828739304229896204) (lf 1679437) (lf 1679437)) (lf 1958125)) (node (node (lf 828750302635278484) (lf 1026904284635856920) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93694038668630720082395158) (lf 963886874932985940) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531272257522401300) (lf 891800693055733792) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577716415))) (node (node (node (lf 11074183301) (lf 3522869) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 918828888426643500) (lf 11476983971) (lf 11476983971)) (node (lf 12819325111) (lf 134701315325990) (lf 12819325111) (lf 12819325111)) (lf 12913153249393488019486)) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 918834384642506806) (lf 58827831894059) (lf 58827831894059)) (node (lf 118210990497987) (lf 5903624713299868942348) (lf 118210990497987) (lf 118210990497987)) (lf 1621361843598311496)) (node (node (lf 84023517438318590189256710) (lf 702645111196188696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369129474381430800) (lf 981902372551442496) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1695823) (lf 7305631310497920057364) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 981886983818403986) (lf 810733699129049116) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642742935) (lf 9150621006130030886998) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511405016791359471638) (lf 7453313358275015016484) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3178761))) (node (node (node (lf 9740205143286557491204) (lf 3277119) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229436579) (lf 7527091336166825705524) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570601027) (lf 1103490773510832196) (lf 5570601027) (lf 5570601027)) (lf 15772459235)) (node (node (lf 1450129) (lf 3482023) (lf 1450129) (lf 1450129)) (node (lf 1053944579064430763) (lf 8634031089679745056822) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 40136939708425) (lf 6272568601973985820684) (lf 40136939708425) (lf 40136939708425)) (lf 1941739)) (node (node (lf 31337759301653) (lf 810731502253277208) (lf 31337759301653) (lf 31337759301653)) (node (lf 12148170899) (lf 1117018059967332416) (lf 12148170899) (lf 12148170899)) (node (lf 16040845519) (lf 6493992586751244533782) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 88521223348365) (lf 85768349941788) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524279136281) (lf 1103464381204840456) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882133) (lf 828755795830571050) (lf 66526426882133) (lf 66526426882133)) (lf 3162391)))) (node (node (node (node (lf 548899) (lf 3195173) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 8634112140179386712092) (lf 1318945) (lf 1318945)) (node (lf 1414164371814629402) (lf 1103483073171226636) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 50033349713947) (lf 891813888269008952) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 95117487743109) (lf 3391829) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282290339) (lf 1116991671687970868) (lf 12282290339) (lf 12282290339)) (node (lf 125907571876035) (lf 5682263782215928414216) (lf 125907571876035) (lf 125907571876035)) (lf 1099008066820014244)) (node (node (lf 46732801187861) (lf 1116991672695062580) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488437388) (lf 963872581281824826) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206509478091) (lf 6272631652368769122316) (lf 129206509478091) (lf 129206509478091)) (lf 16040943823)) (node (node (lf 88520954929301) (lf 8412616101106624823320) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857885867424759972) (lf 8634031101774372962380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 7231916398394055458848) (lf 14430134467) (lf 14430134467)) (lf 16712122612))) (node (node (node (lf 4630585349) (lf 3457325) (lf 4630585349) (lf 4630585349)) (node (lf 10805805208) (lf 918828887084367916) (lf 10805805208) (lf 10805805208)) (node (lf 12685058205) (lf 1103489671583268896) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 8781560015069509140550) (lf 14832853205) (lf 14832853205))) (node (node (lf 253963) (lf 3277151) (lf 253963) (lf 253963)) (node (lf 12416491657) (lf 1026919677798645812) (lf 12416491657) (lf 12416491657)) (node (lf 8412670170696942895236) (lf 738665111585325064) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1108016365720846534)) (node (node (lf 117110136348821) (lf 125351037239303) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 112156629106752) (lf 11745452199) (lf 11745452199)) (node (lf 1495237412451287052) (lf 909804096448970764) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 15973843120)) (node (node (lf 1269787) (lf 9150611964845915668504) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407757334) (lf 1026937269984690260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364884) (lf 6494019616045590200356) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16510599358))) (node (node (node (lf 73735) (lf 3227961) (lf 73735) (lf 73735)) (node (lf 15235113123) (lf 8634031084182186917932) (lf 15235113123) (lf 15235113123)) (node (lf 35738356228145) (lf 1103490771766001706) (lf 35738356228145) (lf 35738356228145)) (lf 14967070927)) (node (node (lf 2214731785) (lf 3342697) (lf 2214731785) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 100062001102902) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127008023060679) (lf 6493920523659648335884) (lf 127008023060679) (lf 127008023060679)) (lf 1630363545429098538)) (node (node (lf 100615582834835) (lf 7822194189957278826520) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450159) (lf 1053959967663112256) (lf 1450159) (lf 1450159)) (node (lf 6375989319) (lf 6493992585651732906004) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 18143888236557) (lf 9150395794262824747036) (lf 18143888236557) (lf 18143888236557)) (node (lf 7010591510958326464662) (lf 1117012562409160794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 8781559996377811468324) (lf 118211661586583) (lf 118211661586583)) (lf 3326217))) (node (node (node (lf 13490004101) (lf 3162439) (lf 13490004101) (lf 13490004101)) (node (lf 12148056197) (lf 819754094670823476) (lf 12148056197) (lf 12148056197)) (node (lf 14161584323) (lf 134703462809670) (lf 14161584323) (lf 14161584323)) (lf 15504007363)) (node (node (lf 1812127763) (lf 3473779) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131685) (lf 9150548930943806783542) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745221) (lf 675616916899020812) (lf 57730333745221) (lf 57730333745221)) (lf 1941733)) (node (node (lf 48930482233367) (lf 9150404799263056248856) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550824099) (lf 9150503904843137646664) (lf 12550824099) (lf 12550824099)) (node (lf 1679561) (lf 828744800714293270) (lf 1679561) (lf 1679561)) (lf 16712130775)) (node (node (lf 6936696433977169445004) (lf 9150485866255372320796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 66524816023577) (lf 1103475376321282056) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332287348761) (lf 882798991359115306) (lf 53332287348761) (lf 53332287348761)) (lf 3293463)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 53328528777241) (lf 7822230229749414133804) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911276715) (lf 1103472078591655956) (lf 105015911276715) (lf 105015911276715)) (node (lf 1558295504352788506) (lf 999900278654959672) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 95118293049477) (lf 3539285) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503646887) (lf 9150485879449511854132) (lf 15503646887) (lf 15503646887)) (node (lf 117111747322053) (lf 5903633718300100444168) (lf 117111747322053) (lf 117111747322053)) (lf 57731273252903)) (node (node (lf 117108257235091) (lf 9060483136) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 9150611983537613340730) (lf 4228259887) (lf 4228259887)) (node (lf 129206509461699) (lf 7231889365801174908940) (lf 129206509461699) (lf 129206509461699)) (lf 16040911023)) (node (node (lf 101715631349911) (lf 7896161310237346398232) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424645268) (lf 9150566957436944203852) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8043744303020015894674) (lf 7305739403486046912544) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007261))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 2617548835) (lf 1026915279751872556) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244535) (lf 1103478676735262756) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832803997) (lf 1071967769371410506) (lf 14832803997) (lf 14832803997))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 9150611980239078457396) (lf 96768164659336) (lf 96768164659336)) (node (lf 47834058006599) (lf 7305793433487435923464) (lf 47834058006599) (lf 47834058006599)) (lf 1108016365720617126)) (node (node (lf 7822230220957885309074) (lf 136347495694347) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 1117004865827602496) (lf 16040452263) (lf 16040452263)) (node (lf 15906480331) (lf 6789077440436839301140) (lf 15906480331) (lf 15906480331)) (lf 811091)) (node (node (lf 85232590957989897410068490) (lf 6715389547731715719196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015777091751) (lf 9150621005030519259220) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 7305676355290286866468) (lf 1761367) (lf 1761367)) (lf 991297))) (node (node (node (lf 1122439) (lf 3391803) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 9150566939844758159404) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592289) (lf 134701986414640) (lf 4362592289) (lf 4362592289)) (lf 53332690018337)) (node (node (lf 10805715085) (lf 3457387) (lf 10805715085) (lf 10805715085)) (node (lf 129204227498147) (lf 1116992771199598646) (lf 129204227498147) (lf 129204227498147)) (node (lf 7896134315035445444742) (lf 7305577262904345001996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407411962027)) (node (node (lf 819738705199775878) (lf 9150359763266782461976) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1450129) (lf 1053962166686400576) (lf 1450129) (lf 1450129)) (node (lf 1695943) (lf 828743701202665492) (lf 1695943) (lf 1695943)) (lf 2007269)) (node (node (lf 1279039888305635340) (lf 8633895967397272535068) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9076653869361651826838) (lf 1117018059967332448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 8781478932684030279718) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260685))) (node (node (node (lf 7379382255801213173892) (lf 3293511) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125906229502117) (lf 837768491032854580) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235342531) (lf 16442523736) (lf 15235342531) (lf 15235342531)) (lf 8634112179769926238370)) (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (node (lf 1351106279510458404) (lf 1053942375477149750) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12101532535098123534404) (lf 7305604284502109274124) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906676909)) (node (node (lf 18143619751945) (lf 9150422813661565763608) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339638464533) (lf 9150539933640156676168) (lf 31339638464533) (lf 31339638464533)) (node (lf 113263389507728) (lf 6789122479731647971354) (lf 113263389507728) (lf 113263389507728)) (lf 2023607)) (node (node (lf 8117414155484147122316) (lf 8412670146501176623132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107974297) (lf 1103490769484300296) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 909820589123387434) (lf 53332287332425) (lf 53332287332425)) (lf 3244315))))) (node (node (node (node (node (lf 286725) (lf 3473693) (lf 286725) (lf 286725)) (node (lf 6375612447) (lf 9150548916650155622428) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 1103512759717183496) (lf 16711622837) (lf 16711622837)) (node (lf 66526426865689) (lf 882802289893998640) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (node (lf 56628540203047) (lf 954862082686713908) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505150531) (lf 5682227753418909384712) (lf 55530505150531) (lf 55530505150531)) (lf 1603336999258325028)) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 103915460059301) (lf 954865381221597242) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490495625) (lf 6272613637970259607564) (lf 13490495625) (lf 13490495625)) (lf 1648378493627318318)) (node (node (lf 48932092846101) (lf 83569326686232) (lf 48932092846101) (lf 48932092846101)) (node (lf 101716973740197) (lf 1117002666804510792) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107586627) (lf 765696606027989018) (lf 6107586627) (lf 6107586627)) (lf 8121147481))) (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (node (lf 87045020344130017658339344) (lf 819749694476828716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855787295844155546) (lf 134700107235348) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 104460584681534) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 918820095555379332) (lf 3359067) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416508069) (lf 7896161325630509187124) (lf 12416508069) (lf 12416508069)) (node (lf 125908377247941) (lf 5903651732698609958920) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526599)) (node (node (lf 99516339658901) (lf 136347495432203) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 109957605818432) (lf 4228243495) (lf 4228243495)) (node (lf 1053962173398221003) (lf 792710506137124876) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16040943791)) (node (node (lf 101715631349897) (lf 8634040080386325397528) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307680295) (lf 9150611993433217990732) (lf 34638307680295) (lf 34638307680295)) (node (lf 1531272257522516036) (lf 7453367399271520305184) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 134156258083004))) (node (node (node (lf 10000375941) (lf 3424565) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 8486403088396713525292) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893935505438) (lf 1103489671985922086) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 52232909938767)) (node (node (lf 1695879) (lf 3506533) (lf 1695879) (lf 1695879)) (node (lf 58827026571307) (lf 837769592691966006) (lf 58827026571307) (lf 58827026571307)) (node (lf 98531217821732469624815622) (lf 74773770731528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 66527500738633)) (node (node (lf 30238650343447) (lf 702645109048705048) (lf 30238650343447) (lf 30238650343447)) (node (lf 1369129474381430828) (lf 1035944469373550656) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832738445) (lf 693635712381304852) (lf 14832738445) (lf 14832738445)) (lf 2007267)) (node (node (lf 102265051635858) (lf 8486276978811053899804) (lf 102265051635858) (lf 102265051635858)) (node (lf 105015642841255) (lf 1053959967663194198) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 7453277329477995986980) (lf 52232641372183) (lf 52232641372183)) (lf 3318163))) (node (node (node (lf 9739988966106397196292) (lf 3162431) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 9150620983040286703660) (lf 12148056227) (lf 12148056227)) (node (lf 1597507) (lf 1103489673596534846) (lf 1597507) (lf 1597507)) (lf 7181475939)) (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (node (lf 129205167022243) (lf 8412634131997808754742) (lf 129205167022243) (lf 129205167022243)) (node (lf 1646665) (lf 8781316788803793485836) (lf 1646665) (lf 1646665)) (lf 1071986469458493610)) (node (node (lf 1253401) (lf 7527082313574408159256) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 136347495694400) (lf 12282405043) (lf 12282405043)) (node (lf 16040714443) (lf 720658409657204758) (lf 16040714443) (lf 16040714443)) (lf 8121147479)) (node (node (lf 86322065875085) (lf 918820090991345692) (lf 86322065875085) (lf 86322065875085)) (node (lf 66524279136309) (lf 9150639029324633423974) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 91266445148198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)))) (node (node (node (node (lf 548875) (lf 3244321) (lf 548875) (lf 548875)) (node (lf 4228112407) (lf 1116978477548699676) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 1103472078054785036) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 855785090176237624) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144912193109417990) (lf 1026919677798383668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042086981) (lf 6493884492663606050824) (lf 55531042086981) (lf 55531042086981)) (lf 1099008066820260004)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707655931444491223180) (lf 1116994970222854202) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 58829979639883) (lf 7453205258689818394636) (lf 58829979639883) (lf 58829979639883)) (lf 13503516619794991923246)) (node (node (lf 48932092846089) (lf 7822320290746845429784) (lf 48932092846089) (lf 48932092846089)) (node (lf 103916265447573) (lf 9150639012831959007304) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916739) (lf 84669375381530) (lf 14295916739) (lf 14295916739)) (lf 8120901689))) (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 88521223381137) (lf 9150404810258172526636) (lf 88521223381137) (lf 88521223381137)) (node (lf 12685107373) (lf 134700241584150) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253801626) (lf 107759119564868) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 253969) (lf 3490139) (lf 253969) (lf 253969)) (node (lf 12416508041) (lf 8486466143189543338036) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 720650714149552136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 135805726941351)) (node (node (lf 117110136316053) (lf 116557293027412) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 1117002666804314176) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 882782499758440460) (lf 42336231399437) (lf 42336231399437)) (lf 16040960177)) (node (node (lf 828746454143238280) (lf 1035911484024815640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93696104730989123407855654) (lf 8412679184486756958292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 909815091565248544) (lf 117112149942421) (lf 117112149942421)) (lf 16040845503))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 12013854883) (lf 9150503889449974857772) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 1103512761730449446) (lf 12819325103) (lf 12819325103)) (lf 12913148743045081579550)) (node (node (lf 1140957193) (lf 3457383) (lf 1140957193) (lf 1140957193)) (node (lf 58827831861283) (lf 954863182198341686) (lf 58827831861283) (lf 58827831861283)) (node (lf 127007083520195) (lf 6051198665889813790732) (lf 127007083520195) (lf 127007083520195)) (lf 1925227)) (node (node (lf 84023517546404981246148614) (lf 9150287705672744402968) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1369129474381414416) (lf 117654187327552) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5302214727) (lf 7453205263087864905748) (lf 5302214727) (lf 5302214727)) (lf 2023635)) (node (node (lf 119859250946194) (lf 7822230220953321111580) (lf 119859250946194) (lf 119859250946194)) (node (lf 135802505322663) (lf 9150639020528540401750) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215052822) (lf 828752498369429540) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227913))) (node (node (node (lf 9740205143287027277830) (lf 3309887) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148121765) (lf 7822239241346715402292) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 134703328460868) (lf 5033746499) (lf 5033746499)) (lf 15369789635)) (node (node (lf 1204243) (lf 3359091) (lf 1204243) (lf 1204243)) (node (lf 1053944578930204834) (lf 9150539923744552026166) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 57730333745223) (lf 6493929530858903093260) (lf 57730333745223) (lf 57730333745223)) (lf 15906726117)) (node (node (lf 48929945346069) (lf 8486313005409049673752) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550856883) (lf 1053968763756265536) (lf 12550856883) (lf 12550856883)) (node (lf 13893214409) (lf 738672808166719510) (lf 13893214409) (lf 13893214409)) (lf 7986667575)) (node (node (lf 103914654638221) (lf 1026906483658850332) (lf 103914654638221) (lf 103914654638221)) (node (lf 35737953542169) (lf 1103469878763061256) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 828755796904312874) (lf 48934106603545) (lf 48934106603545)) (lf 3211543)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 9150620974244193681436) (lf 18144022470681) (lf 18144022470681)) (node (lf 1414162721943142426) (lf 1103490769752735756) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275530) (lf 8781541992974418231352) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 95118293082253) (lf 3424597) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515811) (lf 7822320306140008218676) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289283) (lf 5903624711100845686792) (lf 117111747289283) (lf 117111747289283)) (lf 1892455)) (node (node (lf 46732801122309) (lf 100059853537291) (lf 46732801122309) (lf 46732801122309)) (node (lf 1433647) (lf 9150548933142830039098) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 7453223273088327909388) (lf 120410282221763) (lf 120410282221763)) (lf 16040943791)) (node (node (lf 84122774184073) (lf 8486403077401597247512) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 9150539935839179931724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 792721501253402656) (lf 14430134419) (lf 14430134419)) (lf 136905708437688))) (node (node (node (lf 2483134469) (lf 3522861) (lf 2483134469) (lf 2483134469)) (node (lf 10805805200) (lf 954857684640202796) (lf 10805805200) (lf 10805805200)) (node (lf 12684992669) (lf 134700912541728) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 999907975236354118) (lf 14832853197) (lf 14832853197))) (node (node (lf 385055) (lf 3318163) (lf 385055) (lf 385055)) (node (lf 12416589961) (lf 1053941275965521972) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 6494019600652427411464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720846502)) (node (node (lf 117110136283269) (lf 126450683084811) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226795) (lf 1026932871938015296) (lf 12819226795) (lf 12819226795)) (node (lf 182524098150412) (lf 909804097522712588) (lf 182524098150412) (lf 182524098150412)) (lf 974947)) (node (node (lf 50031738724379) (lf 9150620972045170425880) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091763) (lf 1117009263874277460) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 6789167521225479897124) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 15973728446))) (node (node (node (lf 188423) (lf 3277113) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 9150539918246993887276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356228129) (lf 134701583630378) (lf 35738356228129) (lf 35738356228129)) (lf 14967038159)) (node (node (lf 3288473609) (lf 3359083) (lf 3288473609) (lf 3288473609)) (node (lf 102816082665643) (lf 1026920777310011446) (lf 102816082665643) (lf 102816082665643)) (node (lf 118211393151171) (lf 6789068428839538032652) (lf 118211393151171) (lf 118211393151171)) (lf 1630361895557480490)) (node (node (lf 118207768879251) (lf 7895981166252251250712) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686289) (lf 1117010363385823296) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 6494019607249497178132) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 15944730714125) (lf 819740898383806492) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925158) (lf 9150612001129799385178) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 90166933520420) (lf 135804653068487) (lf 135804653068487)) (lf 3178765))) (node (node (node (lf 10268844169) (lf 3211591) (lf 10268844169) (lf 10268844169)) (node (lf 15369412773) (lf 8412535051706494795828) (lf 15369412773) (lf 15369412773)) (node (lf 15235326147) (lf 1103512763877933126) (lf 15235326147) (lf 15235326147)) (lf 15504007331)) (node (node (lf 5570224147) (lf 3506547) (lf 5570224147) (lf 5570224147)) (node (lf 26941055131661) (lf 9150566945342316298294) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 5903651734897633214476) (lf 48933166948361) (lf 48933166948361)) (lf 1941709)) (node (node (lf 31337759301641) (lf 837753097870065688) (lf 31337759301641) (lf 31337759301641)) (node (lf 12550824083) (lf 7896161336625625464904) (lf 12550824083) (lf 12550824083)) (node (lf 13758963857) (lf 828744801788035094) (lf 13758963857) (lf 13758963857)) (lf 16712130743)) (node (node (lf 8117288054694580748428) (lf 8633995046589074866204) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11511308765289750364184) (lf 1103478674856214536) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 66526426882121) (lf 882798992432857130) (lf 66526426882121) (lf 66526426882121)) (lf 3326231)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 53328528777233) (lf 810742497369554988) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911276699) (lf 1103478675661520916) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 101162049798200) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 112710479093893) (lf 3359063) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875298467) (lf 7822338320538517733428) (lf 127005875298467) (lf 127005875298467)) (node (lf 125907840344261) (lf 6493929528659879837704) (lf 125907840344261) (lf 125907840344261)) (lf 61029808136231)) (node (node (lf 99516339626131) (lf 6442975243) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 9150620990736868098106) (lf 7449485359) (lf 7449485359)) (node (lf 129207314800843) (lf 7453250294686092181516) (lf 129207314800843) (lf 129207314800843)) (lf 1958095)) (node (node (lf 101715094462601) (lf 954846690329395224) (lf 101715094462601) (lf 101715094462601)) (node (lf 1499191) (lf 1026932871938179148) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7453313356075991760928) (lf 1744981) (lf 1744981)) (lf 2007229))) (node (node (node (lf 9463472261) (lf 3260721) (lf 9463472261) (lf 9463472261)) (node (lf 2885984291) (lf 1035922479140831276) (lf 2885984291) (lf 2885984291)) (node (lf 34638576148527) (lf 1103489671851704356) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 130849266532440) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187975) (lf 3375461) (lf 1187975) (lf 1187975)) (node (lf 101166211170440) (lf 8634112153373526245428) (lf 101166211170440) (lf 101166211170440)) (node (lf 56630687899719) (lf 882780299661443080) (lf 56630687899719) (lf 56630687899719)) (lf 9076870067985174806694)) (node (node (lf 7822230218758660702340) (lf 1117019160485757030) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 963886874261880896) (lf 16040583343) (lf 16040583343)) (node (lf 13758980237) (lf 675621313871790100) (lf 13758980237) (lf 13758980237)) (lf 811059)) (node (node (lf 102814874558611) (lf 774704902110019612) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091735) (lf 9150639019429028773972) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587159) (lf 7453250307880231714852) (lf 48934106587159) (lf 48934106587159)) (lf 794689))) (node (node (node (lf 1237127) (lf 3440955) (lf 1237127) (lf 1237127)) (node (lf 10773132750418740527108) (lf 1053936877919010860) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35737953509409) (lf 1103489673193881656) (lf 35737953509409) (lf 35737953509409)) (lf 6510338081)) (node (node (lf 11879456909) (lf 3506539) (lf 11879456909) (lf 11879456909)) (node (lf 129205167038635) (lf 7822320307239519846454) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 7453151215494289850380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407411765419)) (node (node (lf 963853893275631750) (lf 6715425574329711493144) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466419) (lf 1117012562409111616) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 81370840498196) (lf 1827023) (lf 1827023)) (lf 2007253)) (node (node (lf 1279038238836817932) (lf 9150404801462079504412) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653868811560468630) (lf 1117019159478976608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 882796792335859750) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293453))) (node (node (node (lf 106507) (lf 3342663) (lf 106507) (lf 106507)) (node (lf 125905692565637) (lf 8486340042399976734772) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161633475) (lf 134705073422430) (lf 14161633475) (lf 14161633475)) (lf 1876069)) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 1351104630041640972) (lf 1116992771199860790) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12101532535098123517960) (lf 7453178237092054122508) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 15906480301)) (node (node (lf 31338296188949) (lf 900803493190172696) (lf 31338296188949) (lf 31338296188949)) (node (lf 1387139475112869924) (lf 963880277863219272) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1728595) (lf 7231844337501482516506) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 8117414157133615890572) (lf 8486457122796149047324) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12416639129) (lf 1103492968507588616) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769429) (lf 909820590197129258) (lf 66526963769429) (lf 66526963769429)) (lf 3277083))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 548869) (lf 548869)) (node (lf 2080595991) (lf 8486484144393913319452) (lf 2080595991) (lf 2080595991)) (node (lf 16711622809) (lf 1103463281961631756) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 7453376415266868084784) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 42333143965709) (lf 3375437) (lf 42333143965709) (lf 42333143965709)) (node (lf 10846928735012479320070) (lf 963869282075672628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 46734412161093) (lf 5903588682303826657288) (lf 46734412161093) (lf 46734412161093)) (lf 1603338648727093284)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 130304007577741) (lf 102261024358458) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514207752328) (lf 6789122472035066576908) (lf 110514207752328) (lf 110514207752328)) (lf 13503516619794991923246)) (node (node (lf 31338296188937) (lf 1035911484024553496) (lf 31338296188937) (lf 31338296188937)) (node (lf 101716973740181) (lf 9150611991234194735176) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107586579) (lf 7305739400187512029210) (lf 6107586579) (lf 6107586579)) (lf 8121147449))) (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (node (lf 87046200935750735069642768) (lf 7896026213243641315372) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 846779546229620890) (lf 134700107366420) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 891820484265033796) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 918828891648401540) (lf 3391835) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11208532105) (lf 954862083492184116) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289221) (lf 6789095448238279049224) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526567)) (node (node (lf 117108525703317) (lf 1035937874518523976) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 1026930672914726976) (lf 7449468967) (lf 7449468967)) (node (lf 1053962173263995074) (lf 792710507210866700) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16040911055)) (node (node (lf 6789122479188201341064) (lf 9150548914451132366872) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307581975) (lf 9150621000632472748108) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 882793493800976416) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577847519))) (node (node (node (lf 11074117765) (lf 3473717) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 9150485875051465343020) (lf 12013838499) (lf 12013838499)) (node (lf 11732417495893667069982) (lf 1103490771497566246) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 12913153249393756520478)) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (node (lf 58826892337187) (lf 9150422830154240180278) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768226848774) (lf 5534689831825006821388) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1621353597059760200)) (node (node (lf 47832447000599) (lf 7822122132363240767512) (lf 47832447000599) (lf 47832447000599)) (node (lf 1369121227842879504) (lf 1053958868151468096) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121509793800333) (lf 6789122476433113088020) (lf 121509793800333) (lf 121509793800333)) (lf 2007251)) (node (node (lf 119857237680274) (lf 8633850931400998748188) (lf 119857237680274) (lf 119857237680274)) (node (lf 105015642841239) (lf 1117010363385905238) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038939215151174) (lf 792723700276658212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3211583) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369281699) (lf 9150638997438796218412) (lf 15369281699) (lf 15369281699)) (node (lf 4765294659) (lf 134702925807678) (lf 4765294659) (lf 4765294659)) (lf 7181492323)) (node (node (lf 11879587985) (lf 3309935) (lf 11879587985) (lf 11879587985)) (node (lf 837765199746654370) (lf 9150503894947532996662) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933166964805) (lf 5903633720499123699724) (lf 48933166964805) (lf 48933166964805)) (lf 1062978719843958954)) (node (node (lf 18143619768341) (lf 7822230218754297856024) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 1035953265466703936) (lf 12550840499) (lf 12550840499)) (node (lf 14966972615) (lf 720658410730946582) (lf 14966972615) (lf 14966972615)) (lf 8121147447)) (node (node (lf 103914386186389) (lf 954848888547180572) (lf 103914386186389) (lf 103914386186389)) (node (lf 35737953558553) (lf 1103458883646619656) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 792726998811541546) (lf 53332287348821) (lf 53332287348821)) (lf 3293455)))) (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 6375596055) (lf 8634103132980131954716) (lf 6375596055) (lf 6375596055)) (node (lf 32439015923739) (lf 1103475376589717516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 882806687940509752) (lf 1794139) (lf 1794139))) (node (node (lf 81000833945388945089052676) (lf 3539277) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 1035926877187342388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505150469) (lf 630578720528236552) (lf 55530505150469) (lf 55530505150469)) (lf 1099004218327990436)) (node (node (lf 46731190542357) (lf 94562295316487) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486540) (lf 9150503897146556252218) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291233317385788735498) (lf 720652912099065868) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040943847)) (node (node (lf 84628054252200188107210772) (lf 7896107267041817853976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101716973625493) (lf 7896161338824648720460) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 738678305724858400) (lf 14295916691) (lf 14295916691)) (lf 66527500640313))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 88521156264080) (lf 837764092986343468) (lf 88521156264080) (lf 88521156264080)) (node (lf 12685107357) (lf 1103469879971020826) (lf 12685107357) (lf 12685107357)) (node (lf 990912328639266970) (lf 1071964470836527172) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 385041) (lf 3539291) (lf 385041) (lf 385041)) (node (lf 12416589989) (lf 9150548929844295155764) (lf 12416589989) (lf 12416589989)) (node (lf 7822338331541218279556) (lf 6272631650169745866760) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 131407143297191)) (node (node (lf 99516339626117) (lf 117656804655190) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 954875276826345536) (lf 12819243183) (lf 12819243183)) (node (lf 182524098199620) (lf 891789697939456012) (lf 182524098199620) (lf 182524098199620)) (lf 1958065)) (node (node (lf 828750302635278472) (lf 1053925882802733080) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93696104730989123407855638) (lf 9150548947436481200212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 87967910264864) (lf 121510330671253) (lf 121510330671253)) (lf 16510730462))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 15235080355) (lf 7896161321232462676012) (lf 15235080355) (lf 15235080355)) (node (lf 12819292335) (lf 1103478677137915946) (lf 12819292335) (lf 12819292335)) (lf 122610245099727)) (node (node (lf 2214731789) (lf 3178857) (lf 2214731789) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 963870381587300406) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118211393167559) (lf 6124985642184786214924) (lf 118211393167559) (lf 118211393167559)) (lf 61030076604459)) (node (node (lf 84023517546408279848181766) (lf 6641602569237720039448) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702701) (lf 1026938369496236096) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 720657310145576980) (lf 6375989323) (lf 6375989323)) (lf 2023603)) (node (node (lf 1286173) (lf 810733701276532764) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 1026940568519573594) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631495) (lf 882795692824231972) (lf 122609976631495) (lf 122609976631495)) (lf 3260681))) (node (node (node (lf 10268778629) (lf 3350935) (lf 10268778629) (lf 10268778629)) (node (lf 11611185285) (lf 7896026217641687826484) (lf 11611185285) (lf 11611185285)) (node (lf 13356277955) (lf 134703328591940) (lf 13356277955) (lf 13356277955)) (lf 15369789603)) (node (node (lf 1543675923) (lf 3391859) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 963870382258569270) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933166964745) (lf 7453160222693544607756) (lf 48933166964745) (lf 48933166964745)) (lf 15906726093)) (node (node (lf 18143619768329) (lf 9150395792063801491480) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282388643) (lf 1117019159478976576) (lf 12282388643) (lf 12282388643)) (node (lf 1695949) (lf 6494019608349008805910) (lf 1695949) (lf 1695949)) (lf 2040055)) (node (node (lf 121506840682637) (lf 1053928081825726492) (lf 121506840682637) (lf 121506840682637)) (node (lf 66524816023605) (lf 1103472077786349576) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348809) (lf 7305793452179133595690) (lf 53332287348809) (lf 53332287348809)) (lf 3227927)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 18143888220177) (lf 9150638988642703196188) (lf 18143888220177) (lf 18143888220177)) (node (lf 105016045559979) (lf 134699570364428) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558297154224275482) (lf 909828285704781880) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 112710479126669) (lf 3473749) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282355879) (lf 7896107282434980642868) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311491) (lf 6789068426640514777096) (lf 125907840311491) (lf 125907840311491)) (lf 61029942616135)) (node (node (lf 86321931657363) (lf 1035927978913873974) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 9150566947541339553850) (lf 3288719403) (lf 3288719403)) (node (lf 129206375243971) (lf 738667310608580620) (lf 129206375243971) (lf 129206375243971)) (lf 1958119)) (node (node (lf 101715094462613) (lf 9150485864056349065240) (lf 101715094462613) (lf 101715094462613)) (node (lf 9002839869819446395028) (lf 963882476886474828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569923) (lf 7010591498306157215776) (lf 14698569923) (lf 14698569923)) (lf 136905708437688))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 10805772432) (lf 963864884029161516) (lf 10805772432) (lf 10805772432)) (node (lf 851282596235411612) (lf 134700912672800) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853149) (lf 108858631192646) (lf 14832853149) (lf 14832853149))) (node (node (lf 647199) (lf 3342687) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 1116991671688233012) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172896167501956) (lf 792708307113869320) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1071983720075411622)) (node (node (lf 6641530511650192507012) (lf 136347495694343) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 1035940071326974016) (lf 16040452267) (lf 16040452267)) (node (lf 13758980293) (lf 76972793987084) (lf 13758980293) (lf 13758980293)) (lf 974931)) (node (node (lf 50031738740763) (lf 9150638986443679940632) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107957927) (lf 8634103163766457532500) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 7010528450110397169700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135255903944894))) (node (node (node (lf 319495) (lf 3309881) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 963864884700430380) (lf 1351717) (lf 1351717)) (node (lf 4362592313) (lf 134701583761450) (lf 4362592313) (lf 4362592313)) (lf 122610177982670)) (node (node (lf 3288604689) (lf 3391851) (lf 3288604689) (lf 3288604689)) (node (lf 129204361732267) (lf 1035927976698970166) (lf 129204361732267) (lf 129204361732267)) (node (lf 127008023044291) (lf 7010429357724455305228) (lf 127008023044291) (lf 127008023044291)) (lf 130307900334251)) (node (node (lf 118209782161559) (lf 774702705234247704) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450157) (lf 119853210615872) (lf 1450157) (lf 1450157)) (node (lf 7449862223) (lf 765693306419363860) (lf 7449862223) (lf 7449862223)) (lf 1108019663920054450)) (node (node (lf 18143888187405) (lf 7527091322972686172188) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 9150621008329054142554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 7305739406784581795878) (lf 122609976533143) (lf 122609976533143)) (lf 3195149))) (node (node (node (lf 13490069641) (lf 3227975) (lf 13490069641) (lf 13490069641)) (node (lf 15369281669) (lf 8486322028001467220020) (lf 15369281669) (lf 15369281669)) (node (lf 13624729795) (lf 134703731245130) (lf 13624729795) (lf 13624729795)) (lf 15772442819)) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 1026920777310273590) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 6789095450437302304780) (lf 57729259970569) (lf 57729259970569)) (lf 1941677)) (node (node (lf 48929945346057) (lf 7896044216647034552344) (lf 48929945346057) (lf 48929945346057)) (node (lf 6863008549520194945170) (lf 954873078608461896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1679505) (lf 882787996242837526) (lf 1679505) (lf 1679505)) (lf 2023655)) (node (node (lf 8117414157133615939732) (lf 9150503880653881835548) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11511308769138242404376) (lf 1103483072902791176) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 48934106505241) (lf 7453376411968333201450) (lf 48934106505241) (lf 48934106505241)) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1335431) (lf 1335431)) (node (lf 53330676293661) (lf 8486313016404165951532) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911211163) (lf 1103483073708097556) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 1071957873766760504) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 112711552835717) (lf 3408215) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005875364007) (lf 918833286473154612) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 6789077433839769534472) (lf 125908377215173) (lf 125908377215173)) (lf 108203214782563847118798918)) (node (node (lf 117108525670547) (lf 126450682822667) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 9150639005135377612858) (lf 3154468903) (lf 3154468903)) (node (lf 129207314768067) (lf 765688908372852748) (lf 129207314768067) (lf 129207314768067)) (lf 1958063)) (node (node (lf 88520954912905) (lf 9150539907251877609496) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930791) (lf 1053954470105055308) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972369477) (lf 828750298272432160) (lf 48933972369477) (lf 48933972369477)) (lf 1941725))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 2886000675) (lf 1053936877918748716) (lf 2886000675) (lf 2886000675)) (node (lf 34638576148511) (lf 1103490771363348516) (lf 34638576148511) (lf 34638576148511)) (lf 995415378645057692)) (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 101166882275464) (lf 9150620987438333214772) (lf 101166882275464) (lf 101166882275464)) (node (lf 56630687948871) (lf 882780300735184904) (lf 56630687948871) (lf 56630687948871)) (lf 66527500755045)) (node (node (lf 7822230220957683957892) (lf 6346382606463792283672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 981901273039798336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121509793849541) (lf 6789095454835348815892) (lf 121509793849541) (lf 121509793849541)) (lf 679987)) (node (node (lf 120407060603027) (lf 7527046286976412385308) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107859607) (lf 8486484176279750525014) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 765702102512386084) (lf 52232775721031) (lf 52232775721031)) (lf 3187075))) (node (node (node (lf 1368199) (lf 3473723) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 1116987273641721900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362543153) (lf 1103490772705525816) (lf 4362543153) (lf 4362543153)) (lf 1585320401457315872)) (node (node (lf 1187981) (lf 3162479) (lf 1187981) (lf 1187981)) (node (lf 102816082649251) (lf 900819987475267638) (lf 102816082649251) (lf 102816082649251)) (node (lf 8486466154191170060422) (lf 666609716570521612) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 129207851638955)) (node (node (lf 7896026202252887867526) (lf 6862999526919656341528) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 125351037239360) (lf 3691421747) (lf 3691421747)) (node (lf 1958095) (lf 1071938082557460500) (lf 1958095) (lf 1958095)) (lf 2007221)) (node (node (lf 1279039888305586188) (lf 837755296893321244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1515577) (lf 1117021358502264928) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 7453376409769309945894) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162383))) (node (node (node (lf 221195) (lf 3457353) (lf 221195) (lf 221195)) (node (lf 125906229436549) (lf 9150422829054728552500) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235375299) (lf 134706147213416) (lf 15235375299) (lf 15235375299)) (lf 57731139018789)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 1351106279510409228) (lf 9150611981338590085174) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490512069) (lf 693631314334793740) (lf 13490512069) (lf 13490512069)) (lf 1957999)) (node (node (lf 48930482233365) (lf 918817891968090136) (lf 48930482233365) (lf 48930482233365)) (node (lf 1387139475112869908) (lf 9150548940839411433544) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5839167571) (lf 7305631313796454940698) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 2214846491) (lf 8634031075386093895708) (lf 2214846491) (lf 2214846491)) (node (lf 16711622839) (lf 134699301928968) (lf 16711622839) (lf 16711622839)) (node (lf 53332287332377) (lf 93465468403754) (lf 53332287332377) (lf 53332287332377)) (lf 3293467))))))
set_option maxRecDepth 524288 in
private def p38365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe9c7a8434988b20d22485c90b02a23e8e3f9886d0891242e322890b0891138e03084e29ecb1fbc4344f219e420b427aac7110f6921b645a886c9e830c9402b82091e823d92410cf5510413bae1928209081a3bac224881d903a23e4434488590de2212745ceeb05923a2a7d0c0f900513e7e02f83bf02b53e7601384b49f37054c0844f3989a61782731cf3905a51f960218e628513015c14440bb8fca02ea7ccc0eb1f2f156c0644f9581d63e4e2ae80c89f230d4c0644f419e8221a27c7c0811e593e3678287ca9f171fe443a4f8991de232a7c3c46d1ed13c4e78980ba9f0b0c7c7754f8381d63dfa7c0c875110724244414f7f865603223efc05301761f7c48387cb00d200147774f1986b20322118c0e704613a260cd83d490ef02ec78c814a8fc702ec3ef87e3120e23e43e5887700ce001c26048739d1221ca7bec05f065a03227bdc053000e01a27bcc3a71df13dde1d38f2c9eeb00b40484f7381aa15347b34f7181aa154c34d8f669edf15dc06447e98fd202ea7b6c0bb0fbe241c3e580689ed7014c0b7814a9ed31b3c2874f6789e21f0e02987c29e9705bc7a54f598fbe02ea777ceef0511242e7ac80ba91df242c47787409ec3014c7b04f65881a1102771cf31107501b6771806c9ec7014c0364f61806201927afc16f01a60c6477c4f5d80a600cc27b80669eb711641a54ef980a63c7445a8821050e003c0028ef89e3b014c3e887f31e393c4e789828c9eb31f94435c8e510d53bfe00a80bb1dfe1f02416c8b5105921f6437887c9eaf21b47aac8b50ffd1f863f080ba9e03103405d8f0103713cce79982249ea73cc43ec4f5181e60522167c40d059d3d3e2c186430c2d3d3604082ce90b7242c42d4f4b80a6034c100822502921fbc40647dd905a22d43ee4f4993de1eec50b47c78f8e2262453c90b114d3d1e3f788288fcf1f9c05d48939216224a7a2c36106fd3d0e1b08412904b209474483429e8323e440e8eea9e7f0d841be4f3d8abe03223e2c0d90f893cee02e83bd02b53ca61b08f289e7302ec77f88269e6f241c4124f3591f22072799c80d1e6323e43e64f2f82de0892796c05501763c640a84f2b906e0d2a794c37d1d9e104a42cc90d10b13c864138839068d067e01f819e9dcb3b941a34ef38e823bcc45e4f179212209a789cf1710391f5602b8f20811f02ec04787df120e1f5240cc0d105f20d1a3e2c03d01451efe40c88210f7e1f143e5887b1e253c9e3f180ba8f8702ec3ef87e30f7e1f0c3e588771e273c4c0344f2591f221da791c821116a21ea790c23f05113c7e23685c509913c76032800302911f5e3eb8839921220e278dc55901913c5678a80ba8fdf23e43f74ee781ae11747734f198fde3c5e47c87e29e2b1f9473f8148907f1f1441f4f13800e130a3f5c9070fd53c4602a803101a605bc787c0651dc702ec77187ca8ffb23943fe4f0d89fe12c2745ce8b06853bd677a88189e17081c0a44f0988ba0d0a783c90710311fe648487f89e0b241c4394f0381763c063fc8eff92121f8277ec05708ba0a1c1128819120e202a77dc22501763b8c40547f18fe2239440f4ef98292019477bc7eb1deb241c3e54ef3921a23b2778c7c51041235e48588d69ddf208405d87c50fcd3bb619a82ea9dd708fc1434ee981fe0732773c3431dcb02ec41b8ee3920e1f7a770c7170f613b7e3ae849b0c7216c2767cecf10b1240e126824f0ead1f1e3e389029dbb055c1ec4edb836a0762421c90b10853b563af8ed49db303a411a4ed78ed212f42e34ed586ca0e52769c24900512136486884c9da31d742c4863b024e16ca767c90d10813b363ae8367025a0e52765c5810b4d3b260a383ae9d8f1d643b7879291e323c43a04ec59006225647f8894914b1dbc3d847958eb21e523e4c7c9114a1852761c8ad11762182760c8911d7f24344524ebd836a105275dc7590f25362e28581b51b153ae630b8eb78e8222a447f88f09d6b171c759c891113b243444e4eb1884610941b982e89d5f3aac3ab4ead9006211647f88449d57008c012867a9d53094c19b82e89d4f1db42f981470b913a9619a82e69d470ccc1744ea18eb61a2c3cf85b09d3f17a474ec57f0b493a6e00b8025095d091e1238245084d3a662118427048a3a5e19a82e8860b091418282e69d2b175c2e781089d270e2c07d81368bc711dc2f14e918ac211dc2944e8f81ee04da746c3471d172064744c907106d3a1e21684269d0b241c4324e8380c213743be84da833f016c070819f00f53a0643c8e7f91ca1fc273ec42b06ce0e4a73dc0c50051092612382490ead39e6030856109b539de2b185289ceb01843c987710ee6138a739c56b019139c607e859a9cdf1d2c3a885de9cdb1de45e348b1920e22c2735ca41085a2c323cbc7590ede1e5a2f1c5610a4117762f1874d0bb939a63af82750d2539862388e609ccf156c03084ff08de1372732c05b0ab6140c26e4e6380b60394282807a9cc314dc72fc5590a4139762ad850309b509ae13f826b0051396e37e87471cb318f421a87a49caf18f43d24e55866e0baa729c24b05cd22fe48588be9ca3142c30d4e4f8d5e391a726c107038d392e2c6858f005139261b1843b0821391e12583330541391632185830c29390e2f784fa9c8339042f885f5164939065918607169938fe5aa8b650bde2cb227dc4bd09f5) (ReplayFast.packedGroup 6 0x22aa84ec3610829426e12282e8a1331eac2115097843e076a49ac6650da9247e49a87bd123d425609985b2a127160430d480591162012848c7790f6d423e02b887b1e4a3bc4793908d80160a22845c0830aa222ea844c0db0191421e31a862e9f133e24350508580920292841c40d0891420623684f120ff130c7c68068a0fb159c2e786250cad41ee0748f929d0301542e288f91d02054283cc31b08b2110283bc03301aa13dc03450758ce21b82839c31b08b21f9c4368440a0e300cc27584c320df3e34033506d807a0292835c0ff03e9193e32790698b2218a2833c0ff0389419637e8548a0c7189472650618ef21ec282fc3a10291417608283670389416e22c82031e6541660ae905787fa058a82ac20d074e0522829c1b11f513ff623785d71ff93e963768fa4a0a307140e481070c5107be17981eea09f00c40344fad8cf23eb2826c6a50d561d5a825c67b0ead412631d87a4a08f1dec3d7504588f611e43ab4f0181020c84780504388660e4a731c0810642103473150419dea0a227a8c3a71ea21fc41435025874e409281fcf75095d40f62ad84dca07716242d85039873a3ea27a3cf4705a540de38e87aea06b0d941c950338ace138a818c197026d40be0cd822ea05b1bbc373502b8e461eba814c66b0d15409e37587110dc9409607781490fe63bc47c2502380ba0322810c39f1e81407e3318684a03b03340168064a037031c2bd50198c1e06ea80bc40d041206e280ac32f1f29404e09c814101f60e4a808c5891dbd403e38980c8a01b03dc0b1500b8faa208c437870c9e430174790500982ba009426d50079eea12ca802c39d051939ce19e8e72a007159c2eb84e0a0031fc41464fff8dd61b9a7fec56709b53fee1b084109ff30e742284ff78c7216ca7fac57f1fad3fce2ad84da9fe3156c2bd4fef81be07c42a280a49fdb1c7c0644feb804e12c27f4c4f91ec53f9e3ac87a49d1b0c6434c8e8d0511218e2e281508e83218c3a04fe580c203227eacfd508a13f8e23784e29f7b08fc7838f37050e3ef41694fe18b761a542714fdf8c721e927eec24905013f6e2b4846f09b93f663af875908113f5e3e088409fab0cf43d74fd38ab6138a7e8c7790f5d3f3e378830a9f9b0cf4186c56901910c2618687a106113f2e07e8ede9f931bd43d24fc7804604041ca82809f8b0e8c7c287f11e153f0e19e80c89f83228c4794fbf8fd63c2a7dec39d1f77102c2284fb99e623d8a7dbc7cd00c93ed606f8543014d3ece23784b29f331bc418742d181020bcc11e82d09f0f1f4441f8346904b3bdc03241ef862e08f441241ed83da07bc3d24f7588ea11cc3ab4f7380ca3bdc7854f71909a21027b5c0e90af53da633680289ebf05bc78543db907e0d2a1e9c3d30e9e0f6a7acc28d1e473c8c2614f1f8f1e0fda485c21112153a2e02b8e8a9dfb035c77e42d1862e0b42777c0571ddd3c4e02b8f129e23020c7b94eeb86323dc23dfc0590f7d39d61008f109c7f015c77542cf81020b3a486c31b1eb524260418f68920f020c7c348ff8aae193247cc54f1e3d23de3ac8e7491eb390471f48f180c23e62475c2011ed523a61008f5e91cf01f47ba406980a601a2032c05300c901ae029806a80cf014c03341b980fe06e2143c057050d024603e8090837701fc0dd44c580b21312261c0590985023603e808c8983016426044c980b21322263c059098d0a2e02b828a851f015c147428d80ae0a320a8c05502a1052e02a814a829b01540a6414f80aa053a0a4c05502910b4e04082d28a1f020c28747938eb21e4a472c19b1f3d237e47f88f0914323fc45048c191fe2302429c8f910a5205647c88149177241c7ac4871920e237a431c87110c5212e438884a906b21c441a480990e220223fbc8710fed22e645d88b8915b22ec45648a39176228a44cc8bb1131223645d888c910322ec44048079176201a46dc8eb11b5233647588cc911723ac445487f91d621fa461c8eb11851f0648687c091ab243446a48c9921a2322437c86f11d1234e43788d2916f21bc45b48b5916a239a468c8b511a1215e45a8856902f22d440b48b391ca22ca42ac8e510a9203e472880e802b242400a48139212204a3a0c8f70e8123ce47a874091db23cc3a047c191da1d0200ac7c100293cce06980531e653ec62068209064211027c2c0571f093c2e07980551e153b362158ecc9d27012c7494e5d80c23972346c75b0d190e5e3af839687331d7c1cc4e4f80be393a150c05f054116ce3ae85b289bb018426e416180ba05820b1c05d02c501ee02d807a82bf01740af415d80ba0572345c75b0d151a4e3ad86928d1f1d6c34746918eb61a422dcc75d0b7116d63ae85b48b631d742d845b78eba16da1cac75f07290e6e3af839a87271d7c1c944df80c2137a270c06109c1136e03084da9f5f1dc475d4e7d8ebe39f273cc4771cf1391e02f8e469e430cf479e482581023c82168c82505a1056e02e819b02b53cce79980649f5b19dc0144fab81ee3ea602e815a90cb241c43284468f9b1f3447c883b06953e9e423883391d620ca7d2c66b0dcd07d602e819902b507ce0fa87a303e51e4e3b987929a9b35340e981d119b9353668681d51a990d2618d8348907301740ce815a8693035c1a448279072209a433c07f04121034192823f074e0b4c413890910ce11227a8c20900ae)) (q (ReplayFast.packedGroup 6 0x3bba929c25b070649468c28686a49f1a648ff47d5863e1f52926c72120e9330e66184e7197d492e00884c8a4931bdc3d2524783820db421152178ef6485a922c4f71c6d490e3dd8938a483210c8c0523f8f8223ea3e3c7c70f2148f63a8874b0bc1395e3af8e568d770c947bc46b78d761d2c35b523b8c72433291cc02d1e1d35fe00684c899f733ec6bf81d51a1533ee0eb81d119f5171e39f87390b8d46363ad918ca46f05bc69e52138efa484a91ac5190dc148ce11d9208994b0314010923099271ee43de8922990b321464a8c8103a6324a642cc85190e07546524c8583ae074464252318dea1bac291507f8026001483f522f8cc61a02916c6fb0f4941c62339070a4573f5c1be4d6da1c643ea659cd6d196605bc6c75229880e1e5a913cc9b02f232a2912c1711921488e0b38c9ea44348840c3816f02f634ea910d2211a8e05d469c522182d206046b0521f851e1fc40a8521d90860dfa72bc4331cad486e31b87a4a433459c7a2521780be0174225836d07b9485637d827b21c20e4a909c06100be19a435c4fc18ed23f0476b5211822243e2907c4c1000e019a906c6dd0dbe1aca83cc20320f1482e3c09044a4130c6477747bf8f7e0a22903c7510eaa0952902c2ef05d20db4901c42d0845480623384e7098147fe11d91fd864e0a228fdc63b0b6147e601e80d900f547de00d8021004e392c2da51f59cf6137277dc56909b920b64a6894507de25023ffc4710a411f7610184551df51f6e3bd87b0837318940e6408d881a0bd404681b90006003c3ee408d8ffe1ff441687db059e001404651f3885e395a8f8c611037547be108832908911f7618b87dca3db081c0798150a3d7015410787e6a3d3164c8f3c47f0ead479618f828e86070cb4181824b05d1478e08185d302c547861068150a0171b3c80551df8956012c34851dd83ce05028edc75723b3159436c847f0a45475e46d86d0a3ab236c45551d391aa210275cc363036a3ae25d1c6650cce2e8a8d4c08b2351474638b91cf8eee1eba8e6c58923971e043ab4fd39fa6141a1ffc77507fe1e528e4c48b238f199434051c58f02177a8b5c7370e7245aa8e1c3fb220547062c8862921d217928dfc4890d8a1a028dec6690d1546ee36086630d0246e629791b7911a23128dac7810bb5437642288c121ba0dfa873c66521ce1b428d9c36b02420e628d8c665235f22f446a86d0a35b10d437e80a1061d46ae24984a3005146a60ef8ec50b51469e02480aaa34b199434190e3a1c6231a8d1c4830b6941068208068a34301e4160519f88723b863bb8ee0a33b10e43d8519b8c6e07e28ccc46d1dfd465e08585a8a32b12348c9c8f3232322642d2518f913223ca8c6c6f30f49462e2858e44a3131c3c3994d3f9a8e34fc0e98cd4a30f1a0c8c2c8c3108d460e1af810d06fd46061af837e9e731df479c508b8aa21c2c45a87e69e57422c795517f8cca1a0a8bec50b0da145ee37f91798cca0b2436951778a161852764c76d1d9145d62bf85ed0b4d45ce3b681470bda043c2e48eb30b4d45c633282c922df142c36a516d8b0217fc088916b8b4e45a61bf91679096226a8b2c6410f65458e16484150da6458646d885ea2bf230c3404d85859206d46c250818a9a42028aec02d00ce3d4c473515b83aa343a8acc7730f29455e2c886510c6145563bc87b2a2a73bdc0a4425184a2094c3ab51518eae094c213514f81020c5c3f3514da1ca10d40524f818a9a11b42648f810a1d452e2a8846d0d3a13228a4c69d098d451e2918529228b18d487951438106153c45d5141864a0844793513f82520e6a89ec177029d44ee20f81c4a273039c06451378ad2138289ac32b060244ce12282e6a263010403d45d58b26175423d8756a25f164485a50958b124252896c6650d0944ae72382baa25341bc260512799be05dc6634fe58abe3f921d9c5690f5d0eae1d5873907651f7617a87dca24b012c09e47dd811a1f747a64cfd8a1633f2891c6af054144861978450a23f177c2f080610ace032288ecf530119446e379868aa2331b3c3845117866a032288ace910bc6444e37786e2a22303bc0798cc890ef015443b510f809e00a2886c6730efe1d5a885c3170686209c7a651098aaa1a5c261510781fe058a882c56709c143a62b090e8a2070d942198394a203107c87fc33508a143f620f8ea4900b022c29a880503b90c1e18380dd014d43ee3318682a1f315fc2f385a6a1ef232445e50f5824a0e52879c5910c55050607c81c48277050400b813aa1e31d4434550ef8b163b7a876c58b0b6143ae37587a4a1d311dc26e50e78d02230446c44b7a17214ca256c4ad003612da872c0df014d438e425837ca1c31d4c34850df8c66162c2d950dd8e7a1a0286dc893117e1a0439d85a4a1b3162c2db50d784f60e6286ac275072d434e3c085e4a1a31e041eb50cf8b1216d2239c7510d1a1a2c0278473095d43362c485b2a1970d941cb50c991aa20ba863c4a50d2143167678f44a1871e040ab83d6a1830b7474350bf8cd61b8285ec6350a3218a285dc637216942e646a8886a16f1e040ab85dea16b070431550b38cde00a2858c8a9112a169a7b4c66f1ed142be2c586289e330d4478c50ad885a1e92855c133073142a609385b2a14f044c0ee441988321e92852c8591001428e16e86e2a143216420a509f9116) (q (ReplayFast.packedGroup 6 0x41b418951dba3b6009496551db8cd21a34345827d08e239ec2914fe78cd21a32310c7590ede4bbc7f387af083618848ed536588964d8e3bd87b2a6c32f6c2f38bc8a6bf123474e535d8efa1aca9adc41b0ead4d6623b85610a454c3631b81c12619030e061842d0a7a4d5a95dd2bb0f654d5e1ab830ea6ab18e429b85590b6216342c58528a6a71de43ab53318ab214a27cdc11b1f353e862d885b308e23e82951c8d91182471a061c0c325464cc2761cec308294d4697c9304a69f2dc43de8bdea6974d2c9a6c7b90f762a2a9a5cab70f7a2a4a9a4c025003604f29a3c8db12694d161f783e515a94d0e085837e8aeb15d406440c5804203129a0c59300514cfe116813c818b0314294533d88fe14a299cc44b26714cee07481f8a6731dec3db533791322312998d3310f6a0cd417780270ade14a2998c565066e4cc299ad33305de4bde19592f6a667094c122868ca6630bbc0138528a65f120c345532d87ae4cae07f81c6a65323f4421889306fe1cfc2d3532784e21a4a992c27106250c0615f830105794c8e2f8860716e94c860148375263f16543ab531d8ede40da760c58121263b042d25319a5be40da869c59502b2434a987c11302222512974c41b0f654b7e3a187a4a5470b542b7852900423dba061c0c325bd396e269915a8a2b4a8c0d740c3818618d472d40c38a2a144498780a1086a06fc98c82ef01860cac9745309a6122d8a98dd09d1d9e3cfa98cc01f048a3c64189530f8c6a070472dce5b0c554b7e96f930ea62b237c46c86d4a61f144431a862b0e9a4c3c98a531789163a7a98ac7b3066a0bbc00f93138aee445a061c2ef018600a2988c3df0f294c3e31a930d8c561d1c856530b87c24602978c3e523014b96254827d0d214b7e28892df25e24b9428887b5066e0bbc00f80c8a6130fbc5ef5307809e0c4a982cbb50f762d02981c7bb16c54c06088811312954bfe2fd85fd170d4bf6245912ca5f7087c0ec52f98f7a1ee45a452f7866e1cca97ac24b06660bba979c113043e353a978c0bf05de008c0e252ef8ede1eca976c5fb0bfa179c5bf52eb8be2266a96fc635085a107c96f52e984de0c4a973c35506254b9619a913b003a0322971c75b0f494b862fe85e7155d4b7e3d287430f654b762fd85fd15354b6e2fe85ff12dd023618d808c9e0308247804e638412398a7e3c0f71f8d4a562b29294a5b3164485b51bb891246ea8a0c05722813c2606b8f089d03083c74050838642420a812c20d20493d461928f50a5671d4c9594cff8eca33fa69ec6f11a79495e0738236812300d4048401580ae0052922d257248947c610591f0a39b1d748e651498aaa452296bc32f227145ce2bf9172a0bf083482f42cf86420b3a486c0d7121924262a88908920f153448348ff842223fa47cc05911f14b3631b92cca56f18cc95b50f5886643d2891c33b2245453606f914ca25f18dc89748e7819a239a85fc6ed217d0c1619a8304a38704948e14fef808a3fba754c6db1d51394e1998e52a5a71bdc37586f525a64b5c06080a9014e4b2400d8526a5af1bdc37586f525a6149429192c9003602aa969d2c125a6029a96ac5250a46162c23885b6a16b1494291802708fa42d417652d38032006c17480c70a454b462b2879f0f5e1ed43a6841f0c554b3e34e87be844f1f3c407865d044d4b360e0862ca597156429152c98f421e7c963c1c1258b18ac3aa8426a58701fc040909ca58302fc06082e9004e148a95fc56b257b0cdc06452bb8e9e108295cc25b05f94ade0e0929ca56b0db41ea512988721f6a3f1c7e30002003489452b3884610a42168ea8a5631d4c35c52af8cd61bb434652ad81aa1efa955c75507b14aa60bd802f20b54a9e1b3842b08454a9623384c4a547058480681b0a543037c054507f85e60d223dfd07f0f7d479611f91e4a2b71de42c886510bb543ce32890f2a23b012c09f495f87e60fbc4af4d83891a44b267fc5eb0afe172a540ccff22b6360a0c2c1851921258e4b18a8107e225f24b1c3ef07e6258a65fc7810bae0f62016cd2d197e00b488e41b9820e06e294fc7f1029d41b606c906ca53b162c315529b8eae3dd494cc67500514a5e2378ff2a52b1b748a34ea384963a8a949c325073e3c4a88ec0cd223a0192948c41f066a0ef4228528f8ef2176a937c18724dd411e8238450a42b10c490a45178dde19dc28b86e0a51b4a345a085eb16c94a362f385f1169147f612182a09a7b0b74185492f993205d469e492d8bda17cc2fc8bb4925724bc49685f1125524be2fe85eb125d205634e91fc8fb31f6440a825ea51718e42db41e383c60292944c5810b494a1e12b8686a50b206c1445283839e44ea940c627038d0c1620b8304a4ff080406b8876a4fb0e74880527b8b7623aa93ac59b0ead33fe0eb81d119fd499e93a92671d8e324a93ac7b924e949e63a885b2a4ef083c2e2814aa4eb1eec48d52738a6e398486f84aea4e313dc635526f81a60192921d24312350056040823f002949b63c083dca4d71a2c934c7510b6d499e7638938a4cb1a6c18c80d7211e132400680132411498e1d388e8a4c31f2c032409185f2024292fc39d1e25497611d82869c930b24724525b885e071a92cc0d5063222ec43b87cb0006019265dc4ed09e632ea922d2451c4e13e4714524589ea491292bc4eb09e213bc7165255847e) (ReplayFast.packedGroup 6 0x211c42088c311b621348e3936b0da11cc63dd8a250b224a3a0edd1d10dea1bcc37b87a10f3e2a7c9cf8aa315762a4c55f937f0116123433282c30a664b144448887111e06cc46088d51012076c8e386d108c61a5c3988d2295431bd465286f70f421ed495d85650e3e4b040644a9fa73e288a52ec76f25de4c743d7852323b211f4315841d0ead294e1618934949745a42d54a4991a221ea51fc11326ee44b251bd0dd11891dce3b993108187030c31a84190e3e14442bb8a27a4ce0322512c113148228f45128a3725e21d9c333835f1fe927ee33389fa94273b1c9a74a0f86be3f5c98549ff8cce27f61af89fb8ed61f0220cc7b50f5e1d343a184190c5527d62268f6e93cb1a4c34684a92165276e1af837c93b31d4c74c49d78efe0f624e7cafd1386297a4e3c09703f24cfc0fd478b8f161a0a4dfc35b1f21244e36291c891db0bdc49a40c3818614248e89365144e4e2c4768913138227fc4fe89d913ce27ec4e6825b0cce271442388c311b61a0c36886bf0dfe28044ddc76f0f5d244e061938b11da4d9428489131376294c5c98aeb176e2d1c298c25b01162714298884693774d9428489bb168628d45978acd04b6022c1af8531108e0df41ef83e50f2e2d224ddd3650a121eec4dd89bf0f7a294412d808b0a62211c57489c586be0f841be4531911614c24e1c35f07c2096c1be49bf8cca29245718a5d172926ee3de8bb292274e2c4768a850f7a2a9a476c0c3144e4d948e88913139e23b44fa89c71426276c50789ef091a096c331835f07c2438c34248ed944e4d942848a3f11da27b44f889bd13ca19943b7825b0f5e360c37f91ae91db14249b28a2723a228fc9ac87bd13ae19944df848d149626ec12d8d83117a235436886ff0f5e1d843b7877913ba28141af857f11d926ee4e289bb0ed60d7c476915b0afe270a4ebca27141526fe33289bf13ae27dc52ec25b06be0f843b78ae506f928fe3dd89ed137a28ce4f2939713a9273e51389cb0f7a273a513c637085e4b1c98c90b49227474406185091226289c5198b39147e2da45b6848d04b6022c3318a3b8a6646dc3424a338a124d9408987bd17b22e7c2468a5d011614cc4448afb108a4c2a515c48d01164e4a513c0c31226044c9b293590a122a7c5158a27146612345258847112e16a439f857f22b60e0412d8a369467199459d8acb14661dbc1af825b0f5e0e0437f91d7108d289e9b293590a1228ec2468a4b108e225c2d4873f0afe456c1bf838107c2096c5134a4b911614ba51dc7bd0cca1424525825b26de1d642ac876f0a461ebc23e847f0dfe1d5c368835d11b221141c04a2b8a12030c9b28913153e47445158b6b16ce1dbc33387af0dfe1b4446c8845147528ae28491d126ca030c4898113153e2a84515808b039e39b49bd855925de148c22680270042009400d80c9050202ac09f8ccd19a20bcc59bc35b19a528ae5318a6114561dbc3338ae495432e8c5d28aa10ede2b969d188469477044c51d8b6b15aa460455cc3df0f2d28ee9858ec715fd28ae515930b14752a86572930b16692a7e8e8938094432cdc5658a330d7e4bc412d9186943b044c56a8a3b166a2d9c1af876725e2022c333884110921f04403939092274744284891314332a845108ab9157a123404586630a66222446086810d7e3b1c5604913a3a214249cf93a50cca2a7c2468a19011614cc44388d50da21bfc3da87af0e6611343b7855901d6244c0644a1994321ef450e4a9f95061ef454f53a5951a1ef455953a391b64e863d786ff0da14e7e3dd8a83151a2864547808b091a1afc9cec533273746dc8e35399808e02aa9cbc25b06be0f948718d82a72b0d7c1f2837ca58f18dc21792c6a3cf11f48f35393822614cc444888f112a20242d49391a14e15f40d9862aa71f2bfc1f08b6aa71b17ac2fe8bc2a7174c34965537f94462aec9bf8aa2a7131dfc95a537f8116123425b8934a6f71564291802725ef4bdc174530d88fe11c43454621808e0292061c42d01864c34310937b26fe4c7429180211e32032406f830ea6ff4d440618621269e10b4986850926ca4d2c9bf9387a6e64e163dc87bb13d54dfe8e8811327024dbc7368adb06be4dfc9bc8b6a9ee30eb47b89180a6ff4dfc6c19383a30a0e02736c1130f7a2f7457e86670ed60d7c1f09181108e210446d87c10da215fc37f8e6d0f5d4e0608987b90f762b4c5b0835f0ece4bc433388471082236c3e086d10afe1bfc7e88b4ca6ef2314463884b11324ddc1c0537f84ae4df61ab830aa6f702fc06383510a460c3c00d80a4a6f30d5c138830aa6ef1cfc2d4537581be029286ec8990b551886061842d21ba18849a8537195521ee455350dd818610b431090dca3b711fc33d50dda69e437406182d923b64c3428482c326964d94723937526e6044c9bb87bd17ba2bf4333835f07c24dc436a537796de2b6c333835f0daa2364422918107020f7c12b835705714dd63dc87bb16c227ac569866702264bc48e986d4a1bb0b0c061930d0a1247449b290dd269f4d3c981c7b9260543769a590dd26de23740899373941a1ef44f848dd91ba2d9457e8bdb06be0f8449a9371a3a60dfa46ec7bd16d624d424688dd111a14ba9b7cb3b26db1ef45d050dd8f761ee49a58b5f13d62b4c5b08b33126a123408983e50d7e437446c536b8d320eb29b4c2c126cf)))) (q (q (ReplayFast.packedGroup 6 0x1e140d981bd27ea22a4422837d04ae436c346866f23551e1637993eb13b20dcc1ba91aa8947120c2974493a6d61e343c285a50f724d3c9f7933f280a16043dd842f15a6246c51c8b330de60d7c28594030906128c24993ff277a099c330868ca6d74d3c9f7933f280a16043dd87b9085e2b4c9b58b330de60d7c3b3850b2806120c9ed54058f761ee49e58b40a807276434581b30cc23adc728540182ae4e5a9fec6690d1d4fee8b28616a4271bcc7f349fb8de61a4a2d2d34b267e4fec4fd87b9251e1ef43dc92130b4a17ec59645a58b021ef43dc934f0a16169459652138f724dba4fdd3fb267e4fbc9e593fd15fa2e845c293d917a62f7c1af84870a1627ec9448b7d28021bcc3b58bdd0cd2484aa00cafd06be2f7c52f8ba127964e9437993ff0cc2199c5ee9213a1663f9c38b804f26ba11cc2379212a7ff1f0446f8841110e23641be853305ee1b524fdcba10a16224475f86150c8247444fd8bdca7fb1eec5ab87bb16662b4c1af83e527fa180459253fd8f764d3c28593db090e2c929edc42f25123b0444b889b0366222c42593db0a660dfc1be80850216095c0fd879f0d194fee9e592f927964c129fcc5810a1617ec2d2c4870b4a14bc4458896a7ef160430b53f597424f645e98e5117bd4fce0fb81fb01b6029a936c15724d94fc600c8027095d4fbe217875b27db4e5c7538ea98ef6112c1b693650fb61c7475486570ba21d5a9f5d3db1d321a329f4c2770d2544be328912ea7cf125c3484acd87de2b329efd3df26454f962fe86010c0a26429f1ca8b07d229ca9f0ce910bb54f7e2ff86031709207640e8440a7bb2bf42fd8ae0875b0d7c3b383aca7b71d4c3378e96a7af4f5c5a053d997a616045da52dd8b522ed254aca9515362adc2fd8aa8952b4f6496e860715294f6654c8601154d4f5e3038b2095d32ba43008adea7a3258c54d899707da2cb2991c9b1132e17ec4cf495da75225744b083e912dd29b65548a8507d229b2976d36b27492df65be92ed26464f429ead3b308414f4e00f825505be03225bed3d516fa4f4a9eacbab176a17d45bb4b7d8bd618045be53ad89b61ada9d4d3a7275a4ea29e9cb850bd22f1a9e8cbaf0bde2dea9e7c1bd1d31484e379875b1fce484c3be824927792a5e2f88a96a79b09d41cc53cb885e18ec8c653c9a79225ac2fc8aaaa793182c2f88968a78f4ecc21153c592b617cc52c53c38ad6195a9e0c60b0be2181c4c753bf8b124d4a9dec42f276600a49ddc1bd1d2d4ede2179319037a4eda9dcd3b90bf218345be53b9932217d44d053b7885e05749cb53b58182195a9d9c37306ea00a29d8c7670eca2b3a9d7ce9125dd4eb61f783e107da25ca9d4d3a915b54eae0fb81fb01b608da9d4c3e313154e9e1f283f107de25c2998d3310a914e9657e83e116c94e8e19b87b0a73f1d943b38aeea72f0db4225877b23220f729c9c6570ad61ec29c8c0c70cad4e262108ea90ead4e06252937f88e2148a9bdc75b06e619bc3ab52d38c764b4a9a1c57d0e7e4d0c2db5371836639424ecc68b13b21a4a9b5c3e507de2b4a9aac6b90d6a15a426d533f8eb61be48f9531986da112c211530d85863a9e1b6844b0841228645488a11d4d4bc6238852683c307840e352ef9f521792969c1270b714b4637f8732a15b1bdc85652c9a30a43ea962c353056d43b60a38ce693a318cc8764419894a16c2061c419018627424e7c9cf16c94b063338be0a51f2f4c3de8b5c81874d5406151d78efe46be33a8756a3233a8c2104e97884e3a5c211516986da4732736c84511820e047368684a1c718cc2c585b121be11c402684b0a1bb1ef450650db8de6095c34950b58cde099c34650b38de646f27fac4830b613e461f08a2c9e931df43ab4a2b87fa14c220cc0c31e9218cc28886f50832499c5154f498186162c319862b0ab2148c013802100363e82736c483021616da691c10b21bd32963bf929a97b318cc2c58bb7809e2e8e02585b6973f1eec5a34b938de64c3259cc7bd17692bee1b6842895d70d5c1894a918f7a2a42572c35f24552b8e2c08a9e94bb29748e34aa18afe2a7e24591c914bb46444624a33891a28fa4fac58113db15fc5e040c597b61ef45b540c3818627b4062856f13ea28ae38f8f6e93eb03144fa87b4944b0fb44ad4a218f721eec5af4a19891a3b024f6c0c313a3156429248ed9116236c6c188ed0a6527362c085fb0916169246ec04f09651cc624690da8a630a6c9c441db8e861d1435940c38a12030c3cc879f0dee1bcc37a81db23a24d9452e8a1d0a6227343988a008a6347449b8873115da2e5452a8bb90a622d22398c7bb146a2d0c5a28acd04b61afc1af83e51ad9076e06186f50de61bdc3cf87990a12474452e8a1d03b61cc47a4930317522f8c5158a668e6328644e841db81861bdc37a8a1d0f3e1e6452e93650de6076c39888dd13da28444fb89dd13e2096c6c19185138927b63dd8a3313d928763cf92c925a242d246ed3650dea1bcc96986f70f421e7c2848a1d149a272496481c103f60b0c08588dc943b1bdc447c7bb0f7228e2398c79f0f321bd452e934a83b7030c3cf8aa108721e6437a8a5d26ca47449ac86f325a61bdc28481db0e62223c50e8a2b26dd28767368b6a911f044c3dd8a1d0cca28ac510473182261cc45318a4d145a29945208665091a0d7c985876b07c2) (ReplayFast.packedGroup 6 0x6cc3c249c797a619945e393930b06271a9ddc77d0eae4a663399298a6e319d414a86b8a487007c763934b0c76324c763842f02660e649219370a72f12542db4c938f72324a90bd217239a1624768863b0eba1e042178ea7272e094c09885b11eea4ef2649c01f2776183c3ae842f27da007ca1085891da24eec31d875d1d8e324c217934b27524d3c3de86650ef22874520915126de096c0d9850b0f0b50a445488d90f0a18622d2c6410b4950a6460884507060df4085873d285216daa10d3bb0c1e4e4c7638c93277650849a7543384b64a32a10d41d003e1d7476386650f7a28745aa8adb26de0d7ca1f541d9d8e4d2aa00c44b0ef646429e9cb5d07c22bd29ddc01f1d8e4a3c9dbc1c1085e108c3ae858b256e1eac8a84c93803e3b1c2178133073218ec6499370a72f18ec86693b6a6e309cc1328e4b0b654c36132827300514b763bf829b0ce6133435c52a3867a0ce435b4eb18f020ff476e4ea98b2619cc7a44939891a28dc6c148ed8b26443200fc01f0926288400f88ab89263b1c06246599de643ea00fc8ab0cb2294c32c893911da22ac00f912f1d8e10bc9a787bb269619945ab825b0b022b941b69401272e3a9c9dd89851d5204443028c41224a3092572cad325da1d9c5724a538f7628e249cc8ed1156007c897865906ce1d7c763842f269e1eec3328a1d16ae502ca198581091a1e24a0b8681021622f41cc8ebf26e23a62476c6591d8e4c12455c01f225e19643bc8ec7176a2f4c9ec88ed1d8e2f7c332842f12722adc3d887b30dfe1c7c3208eb10366185c45488ab108a236c4e7930d0da524e63af92a703661ec450e86ff283a502a476c6591d8e2f7c3328bb5003e44bc9ec8a5f1272112c57e88ed156e096c4e7835f108e21043e088c30ed6360c5ee8ba10dea4e7a476c6591d8e2f7c3328bb5003e44bc5e98a5f085e1d7c50e940b0a16123452981b3212622a445588c111d9294e1b393d917be109c74c82c307321b5408588d9112a4b7232cc7b90cb2007c9e987bd14a61604763912f0ef2124c2178b710f621ecc770871f0dfe190475881b30c2e4a8c455874911b610841619420a86b01e42834a539d8e44bc94746599d8e4a34763801f225e4f4c529928f0f7a1604225844d1526248c5b88adb04b60d7c8b6866513161964a07917f165a22f446387c110961dac1be838116de0f7c08591d100f241ec0d846599246160422694350cb217ec596943b1676142c3e48d82a87711342b65435a86a2cec2468d83266e4a22a1ac9230dea4e7c5b786c10ada2cb29cfc71723a240543994a538f72294a951c66516ba28743d88b3b0dfe5072946c7bd148148ae32a87ae94a70d9c3af912f1d8e10bc9a787bd251e28742c08b3b14a6142c24686590a5e18527a7d2a3284d14461af83e52455007e763801f0a224d3c982934b0cca3d3c976928d0f764e7c51c8b4d15a6096c2bf8ae4a51b2f1c2bf89c69e9f10bc98c81c12725271e57e9435139d144600f8ec727a6324c9a787b90f7a4d2c3328b55251a15fc2888b5d27262b6c1af9431287622a42858f4f26de06cc4e345118afe10bc0e0851126322cec56d848d06be1db48c949c7943a1d249dd863d085e109c2118e970032271c2b79116a7a73b1c97c539388961dec8f9d39326c9144650e8749038218dc288842f27763a642138e971d46006412989c727a5007e763842f0ebe0d9c00f91f3269e2874a05930528921eec5e98bc714a617b44d8944b880643d2a24cb63169a4a34a19542d8c0a17ac4d05403917e224c8bf942d0b4d47ce00f83670ebe3b1c21792f90f721ef450e8b5d16aa2dc459d928d14a5287637a91f2803f10bc0e083671d2e007c00c92a7089a18dc3af87a50dea500c50e54478a1224d2a22c84711863fd48965443a81a44b2a20c76d06be23caa1fc50b287550f68c2912ca13f4cdc896452fa13e14baa1dc76d1c8b160c72247c98f9222f2a0ec50b283950e626986b6a3230db48c892b4a77710bc01193baa86f096c1af85830eda3f5c4e254358eda0d7c7eb543396ae294c599543186be1db446f542f9102231275bc3751d2d391675b8e44a85b042c12b8398a85718ec81d542989061a12a13c6650da545468a88e96a84b4d0c477542384b64692a10c6d316cf19943338b66a83f126c96945118ca6144431645758ac6195a2b6c56d0ae95076849941ba3aa1b42a0cc0270b35505e2d49337238d45b61af83e322d9505636090faa827142c297541184b6276a27ec8c5110213f2760c4050f2d294e285848d25123b0444b81b311b6294c213540f8bf62a7a450c5830c8622847a7540d9d7e22f29f5d04509c54f362469289266e1a1a52ec48d14b9124e2178ec709260d9c8c693eb03d24f32a05d36f0f762ccaa04c0450279501e3b494058afe464aa01d0e520f607e250ec6370382287431653ff8c122dea9fac4bd1c6d4fae37993eaa7df164c9a953db8ac614929e5c5930ead4dae75f8616a67f04bc13f8398a1b74fcc74fc04903f5124e2498637085e46324ecc5630a45246e2438e9e8927124c9a547858c824e822d2c6ff0f5d124e249928f09471ee43dd8b5689274cfc2d2849327de246c3de93cb085e4be49b7934f19262b6c2c087850a160d7c0d98e511156222c25186f32166500c3b58b6e92374fbc57e835f12724f2c21793a50de6)) (q (ReplayFast.packedGroup 6 0x356c65c81691ae532f69228cbd19823312a5dc1590bc2520c2ef54b98d860fc41f98a8e95a30f5c15283dc95135194a384a7194e22b4454454b782a60f62868c157216e1d548684ad187ca2b42538c3ef07d229c2a5ac74d0e9e0422a59c6f309524fa26fbc2c91bed52c63bf829b26a9036606c80a6a8af19b424c868a9bdb37b45a44e03a90e18ba6d1d4571c0611746d154af85923fea046c0d101194f8e97693e2a95b2a549eb83e115b9193e31b864ea7531a4c346866d095d29e653c93a912b92b365668a6ca9571bcc25593e8a9531d4c3a583d6a94f0a4c12a54a58d5a1d5a327c64f0191528e2ac857aa94301d415f4add95ba4f72a4fc58b0b1e0732a4ec66f04d21a32999d33305dd526e21a863d8de618f49715499809a04f2a4bc371039951163378d24a79700a40de93c6a78b164c240531f8f024f2a13fc31106260d44177426b84fe09aa6f6cb2d0bd22d5217dc2c905f52c8659085eb0c022c8a695cdcd1a560bdc6f65223a78a297a8e9d2211952488c64b4de7a3a61b4a6e3c12721bd241642589050f21371624c858d0b6d36fe38786e29b7b1df498f4d159a2a371417a8dbc9a4b1bcc3464d1f9bd6380417a8d289a2f345c6f38d2505ee371a68bcd1705e60be468f4d179a2e0bd46df543d837e51128e5c59123954eb6a1e93aca92b2e4c291549386560cc4371549186560b9aa47c2c908215236027868aa9170914176492f86ce0e520c0c92f030205ac650548981fe3ea280dc0bf203542c65e090b11799521e2388028a46f149c33684710d213266a438d4f246e3262a43d485194205ec6b2548582ce05a465550178ad21792560cac1144511f623e85209eaf0174081934102c52ba60ae83d895bb2ba43038adc84d710cc13540f181e2405c7ab9082a907159c26e548186ca472a660c4e919814f0631b93c0a8ff1654084547d82aa06a29e0c599037e4f04a3dc9d90c5d4f0631b94490c56148c0df8e7a93db271c4f68bb095bb2b7456f85fd15c109ae1359469278151e63bf94650ead4f0608e8394a3eb11bc8fa53b9a7824ee2a3bc3d928eb040c3ab5473a7ae0fbc54a4ac194fe0b2456054718f024c7aa37c6e70e2a0b9aa36c68d0ea619b4337839928d70474014546986d20dac014546586de51927dac0491f69291e5238a5f0bf62952a33c591289151961b8802896ef15742bd4991932226343058b76932318142fe8990a7ff15ec2af8732a0170c9c805525980ae49629efd3df26464ffc5da5463a3660e641b48028a87704cc1cd5433a86650eaa30c7810b2a0dc43ab545f8c76392c014811f0b653b763c08edca8bb055c1e9545b824a0e6aa2cc75507a94f769ee8aeca7af4f5c5968b490bf62d929ebd3d70c0217f4592545788a611546ca47e380b21f8aa2ac04d095e04f41b28f7481f703ec07e8756a8a71bc43d25451818208daa27c22d0191513631e9064a89318dc3144ac586c20d7c5624e63847e398aa22c5990c55510e04a830ea877510c5a45433a86617aca198605130550ce59e85f91301180ea1d94330c0617b45bf544396aa17b44c54acd959a1e0c1f28a6ca87f01e40d4499b8c0218344cd4a4f949e17ac3028954949f293c2fc895296432c842fa8b3c8a7714ec3d2543d8efa1ad2a1dcbaf133e17dc5bd5433932e17a44d3542194aa29642f6895aa4a349441be53bd828e28b29dbcfa90bc146fe56c8989028e2d4a534c665237d25763c1895d07e60fac53453a385864e8a9d2d4431ca14e8e28486d4a4871cac3d7521788de137a53cd3a914f1475633286d094f3257454983e714f142c62858b98a13f23f43c84dcb86be508a649c07903612eb69868392969716042bf8b4a942712345094ba3a13e4a22572c5812162185a521c2571271284e2458b72939f113438f87b0938f16042c18bae935711349d184208f0b18ec2d94493935617e45e1401f803e124c3c28ec714422f6a4d1d1d51ca124462f889108f0b1ee43c249118c16268a455c5f117591e16455801f9d8e4d3c509878506ea0dcc1ae8755003e18ec4e389cf0b6616c408581270262120c90b93831222255c014860d0922290a529d43d06f9273e4e387bb242e273c00f866514261e141b6836706ea1d3c3a487551d8e4bb451c8b57143a096ca058ae50a163b449d784091c2d273e4e3801f1426485c9218a52938f284c7638c9317a61e141b38ab714be096c00f863b06da0dd41b9874f0e921d5424993a5139e271c4238a1d1da2230c5d093af081244b42858dcb09062e8c1404c939d8e284c3c28367156e297c921801e9427324c509538384b64e0c89653afa7b64eba649c7b919254ade36891d50c31324e00f92b71da21e141b6835d0eaa3b1c90b93a92866324a9c9c48926dd4ade00f86650f0a0db43a4835d1d8e485c3de8b5514822b6c50e936f248650fc94752438f0a1d5431d835d04b60db4763842f256e070431786532486049c9d48c92a48718ec2db81fb0a824b52649c63b1925485e3c283672839324ea22837c8f0b3b1c9a7801f276e490c649863b0eba3b1c2178665277a1eec51c8b57143a096ca05850b15ca16243bc921722a24bb43c24ae58f762d5c9c98b4d0b062b929f6c7510b1a4d529dec665003e4edc9218c930c761d74763842f14be096c5e98a1d1742142c4e385890ef2485c8a893a50f0b) (q (ReplayFast.packedGroup 6 0x2dec54d8113022227cc4cb95c7045b1e6c3ce822d01be07f2ae3c7430e8e571cae4c55d2a2d571ead587992b6356c406455b3ab5256cc2bc95c5ab5615c406455c38eb21d743af8aa9133e043450055c1940204444e955bf9f52008c15055bd8f7a2f72addcafd2b731ef456d55b786a656d638f8732ab6756acad954bd87fa52f2ad9c0bf0f3256c61a995af9fda1ccaad6c55d0bb556ae3a1874700ba01842f055a98f121d64ad3cb550f7a2f1aad2c353052e0afaad1c71b0d69568638d8732903b0c941d3881d05194ade28592b6ab3f0d84acec2c9082936fe3388dbeab37025418950498eba10d48244531889614c28cec6ff23394e86332850b238e1f2445e864111aa4e82743c2d91d0d566639086b29fd700647f55597808a02aaacad5911f5e26c29cfd267273d564e93386f7273d56463dd8984ab17499cac5558f87de2612ac6c2710df61a3220cc63908312a265448028ab171bcc9cf54c18ad65302966c5192599562615c82bb00f2102283ac56b0ac641d2ac3c7770e421ad2584d46519492af62c8847c94fb28f45b682c91611287e50f8a7d05922af21a1c3431ec13e6e2c5836d03863e6aac2c5892b071e040ab85e093771d7431987a4914b26ec80a88a4ab031e7c3d1830eaa4718eca9140d9807a0362818c589219a16c40269030a16f162485b47c98b02199424686810a161f22abfc04d0b613ad674e857f1d6955f62c19176a9c71bc416e842508421d4c08292810dcd33de33894e2928b251467b81d51af555ee37c8692aa5f18ec2db503587f240d2a2cc39f1c654b3e19b94c69eb31e743cd81f6928b075c67b4943928a25341f489429c771d7c3ab4e33864a0a32718c74d28b1378e34d83251eb137863be93712a5e00a26efc555259d35f619b82ee9ae3156c2704d5f8c7216e2617c4890d011cfe39f85ca9817302c6f08e310d3a38ea605cc0b1bbe1a5c6f14c0b8d361a647194c098d361a746af41d183a230bc0eb8c0883a307540e88c0a99f333e40ea81d11a1133e667c81d71af9350e6a18cda9a8b337c6a281d31a9d350e6a581d31a8533de68381d119ed1f6611f85551e4500d601a82f90fb2024265bc80f1079328665b8ca102e605c465c4ca1996e327c0c58ca0996f06240c3816f1ae5327664e818902de35c264ecc9d02e632da68ac50b1a2955e607d8136aaef0cc47ca557584a20b9aab9c41f20a155c62b187fe9dc7094475243439dc60d0aab7c4ff252d40c607b9030aadb040c0b1537f8ab24dfaab5c1c52acf005cab3522586c6104a0bec17d0426488491291d2a21708f4179910a85a3334c66682d119a155a65cc814715cd559e01284b090cf335c6638cc9199e219c6685565804e00941bb8f7482cf059c0b88cd4aac70c5c1a5556181fe0572747c03f1d1d557e01f813caabb038411b555b8ac211dc27155598d3247fc41188d30d8d555e84784c32aab0034aa9c0131ddd5546a94862f0c561a3caa7c47113b1540e3769502a50b155c3864015802a4a12aa6c6bf0d45552e8fc82b6a10f14648435549832e551e07b815ea43b044490e4a6baa8e2b2c1f78a6aaa8f0fa41f28a82aa8b044c8c055438c6643caaa0c157035d54fe19d91fcaa7b1c5c3594f9d809e3e74140553baa5e519476e5539809e0a02a96c4032a5954de14c80c8aa6b51a40148119072954ce28182beaa6310ac1cc552f8ce6135c35c552d8de609d485a8e690d1a0e5c23a804d023200a2a95c133220554a63a8862b0c5e11fc4ec55278ef21ebc32895258ac61482528ca5112ae17f44a9542194aa297c2ff895a94a3182c3028a50949f293ca1055239c9616c2389c5590e261b82a90c7a30b65547e2ca85e0a9d3199446188db29d21a0a84bc363212e10ec400885908254f8673b93e0aa3b1944a334e138d3a1a6470952ad86324ab2a8dcb0116de0f8455f5519a0f6545e2ad85daaa2b03a478d4f6d80a63db2a89c55324015446072805b1f25543e23b8e91222a19c4271550d86660322a85c54d08da1302a84c4ff1ff9541e17582e704a61b82431c20f10c55416378866b04e21a32a81c66b0dc554063888732a9ff1c44371529d8c664a72a7ec43922c953ee06a8068a9f31f3c03350999cfe052a350c74f0e9a070485d842f21310a1614286a0a9ef07042178422a9eb42b400f54f3893e446aa78c5910ca21792a77c7530e960f623e0c3610f8153b61ae87c0a9d722fc46b90fb29d3509c12b82c30615539e38890bea9cb029418950a38de2428a8dec6f3093e46f2841c2092105538e3758dbea89b0284a26545b8866516a854c63b21514cfe219933ea5cb1bf497254e18df64c9a863c6f9218d34f62168d3c81230344048543d8c6e50f2a4ec6fb293924be215892e92170154485508b8106422a78ac0551e2941ce10190729f7b0c7c7de4e8b85963a2a77ec3191df93c8e34e8f231029537e40f87cf00ca001414454dd80823b4aa6dc35704da0b02a6cc04d1d3604e2a6bc67309b53b1610c8ec4a9ab00fc03d54d3886209b41c9539fa73e3b82a68c68b216a46aaa67c1131e89533621887a4a997013425754c982c60dac1ca54c781d23cf2756cedb1d5a3d12a62c7b1066e26ac2128105038d3fb638e8feca9871c7c3da4ec58b02043c2d38ec51db553061989138a97f1eec56c54bd80f2055c0d64cc18302) (ReplayFast.packedGroup 6 0x4a46640920f89de337a414c8291996066c837c0e9046d20a60ff8205040633246708cd72912441c0b2819d0b76175c6408cdf19b613bc3ec8f251e62483a3ecd29119a220a43ec8ccf06720a941548ccd19a6114411e82f308163d323ecd1070bae4a446688cdb291206746408cdf09de16ec0b287d90f5a33923ecc7d92292001c83755c3902a336a471cce501ca140c72e855b1cca16ec2eb869519c2337c2ab95c319ae0ca4108870b11c622cc325865b0af6332c7d7923b03322642ae1cce501ca156c02e911719a20c8c72e85d719c2155c66f8e650d2a174c2818e83180e338c0648339199e4eb411f86710512208c43787070d9e33748a3935901fe14dca6e8cd9199a13ccaacd5992ab1564634e84670aaa132212ec23d05e609747a690c5a18a3d0aab8c3cb1c8e546497a554d886a02540fe54d581924f962ae9036a7bf0d6c07282c0a7bb1dec225842b0f621c448c84991a7be26449f2860d27b925964b294d507e20fb459d54d595060fcc55154218c0a182c5d9528d93621ef44c552278f7256428dbc6f706ae46da797ca210189370e5b58d6b96be17f45a14d65a51a297a69fc7bd14bd25164a28d3e9a7347f41604cab9a7232ac6cf81751ac934e69138177031a3582676c6632a9933a60bb8183031234e2528c0d31e5d286e50d82f705e633b250dcce905ea35aa4e0cb4913e2044c54949b9946a28e42fe8a4092a72944a10494f8bb21d5a49fc93f129e270408889b8929f04340878a1a927f254c49f8113129d25fe2c1861492cb26644b283ef12fd36de6e18db3063636da6e1c3170642370a8aec027049e349425a5119819a457263ac3270fbd31363ac875d0ae22df2623cc470d321a6c63a4c47989a1a5c6234af78092572a539c323223128a65398a2904b62bdaa49c0df0a8a2dda910c1050389474e07294d482fb1baca4987150e6505ae91091d302fa32540b58c9a8a7f14fc30e9570a2fb199c8be55b187be0afaa9ed21305420aea288c7670a21415e0d890570351506e14d82bea3331d443a6953c9a8b15fc2f585a695032a046a24fa7893e40ea30ac50b283618526a9c2f705ea354a72cc6fd1cb1350e3a787530d6533ee0458534996315348cc4c8d9f4e0bea645ccfb1a8532266458cb119120bcc6464cb185ea0bdc65855ab8dee10b418752b18e9e4ac2ad4c2f319a55666666867f19b13e2e2258afa996b23e47c591f09917322c65782f9196954663bb86712b314c8e2c8863093cb1be44f253058df21a2a980c5830a1650c446c86d0a4d318e42529269218d46be3bb91aea5f310b497c82d927a94be601481c3278d34f616e842d1a7a4b6e18880dd014946de218826d06153f463288fd0a02f1ee45a64f538f722b4a63bc48d238d239e7a988e6934326845544a6da0ce177a4fccef7029926862468aa29283405c3d7428b84760a2a2a0c7bd16a90dee29a91b70d0d08b639e837c822b31dc4fc810b06f608b44a085a325b6044408a85410bfa18044d087430e8e176c536875d132126b6aca89ac98ef08b44fc837b1282168c96d8111021604542a085fd13421e64ad5865527ca15e4ad845418eb21d7497c85fb26461e6c3ce8c6f260207f461b865b18fa29b43f2854118e6300c63b806b1f1a542a980c579046d4be63ac89b0a5b71d643af92db156e1d7c3ac92db0c0a25aa4fcc9f90eb21d7497c49f98eb21d749824947867a531a4a0c22d0eba2504a8c95c30c16251c08689f8928f1d743af8aa6928308b43ae875f0eb22504ad48966928308b44a0875d0226570c3dc899c92831d743af8759128e25344a085fd260156ce7798680ab534b6c4b555198eb21d7c3028111021e274a9eec607133940962a184ac9d3f3e340354c6981be150c8424a6d89fe31ba2a0c5630a8229b2566c75b0eb21d7c55d8113142129b63cd875b0f3a1d7423887ff096a189c74f492b959a29b457683e1169108b61bd892b04592a6e32a9036845b1d743ac8b7d045a31a461b93d7204a56ac54d80c8a04b1e641a98c5b0e6611649ee4c6982ca1e6449883532b661ccc0cc833706760cf46168c57189640946344931ab561d0c3a39519019124ae1bd822d00f215c4ad495b30eb21d7406495c5125624c2ad9c1650f320d4c399833706760cf462b8c4b057e31a4812819b185956a60b284e506f601e4601802f00d61f4441f8571045a042c3cc81a9186e0174064835318b61ccc48693dd867a31a2116c57904594bfe98281131419291e3af87590eba2a543ad8a4704b631965dc92ff17b508b6632822c93e718044f9422d82161d7c3ac875d152a4f745da8113045a28329eec7590eba1ef49eb4b8397064bfc5bc4c658eb21d74622c7bb27ad0deead495b30f120dea54dc7430e8e57224f9c60717650dee3ac875d13e613b427c84f327be2a6c1bd471b80863eca1bdd5ab02161d0c3ac875d0f321d1c38d806f2b8e156cae5837b2b9a177c0d58c2907fa0ab415a93dd188a1ccc1d38e7318c90dee3af87590eba2a54ad587430e921e643a38199034a177c0648c5d06a60dec3998c3d1ce62b44a5655cd8eb21d743af8157033a52b462e55cb8eb61d747d955c78e861d643ae875f0e8e17840ab819d295a317a38dd5ab0f322fe45fd855b1cce032438d83530e652a6e3ad875d00ea2fe42bb84ac93e7042c3ac875d0ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x1d442e786bcac47331c34a85bb047e337c89e8cd7065e334c19e8ce50efa17844718ce2a27b0c5405f820d074e0a3c40f8e7f029e44f40b2807b190158861008203198e0f2c66b561dac3a587e0728c80ac3b1abc66d8ce3019600c427880690fa203ac41f8cd32be30c5caf8561b8f5a3382a3ac3cb02c60404a3a56199dea01a2b0bc16502de3ea46634f4d862e0bcc7dd8f4cab9f0ce46038023020a573c3ab94710efa0a82ae7c0ed004a008c0a185bb0672017c35382a1073a0eec66a9617029a39fc3e795cf21a71eb486955cf8ad2137406484e500ee032cae75617998e05e466f56159e0a1facb0a839d07960eec6638cd502ea053ab0ace4f1c8e336c34a920f098d584e27c80d50f963d8c0c4960d81d2332ab05c4e5019603a40728ccb1902337c0c48f629f0f107c0dc833525ea394c178845100c2159c88b80cb180e0f141e683cb208a1d5c35486db290633942728077063a32048938f871ec5582636682ee9e4716ec19380e51e46336c2ad80f32c0e097634c8ce281e7016c40d881f1e2e204c73f814f02960e8c1d3800301e6335466b82b3222e33340648cd1065e09746695607864e47fc1468ccd0746580e1598cd480230044009814b0fe20a22791c5bb1e460394193869d2be6452cac88cdd19b2156429b857aabe721e443d8e7f1de2052c84cc00f05113c8e27285030a0a336c66c84670aaa56447918879001e42627f1c05b01c60322221c39d0816112c66b845508853e360ab815300c6415a7c1c40b1e83073c0e24e8984060c6c45d47dd8426018c1ef81b08e5313c42618f8d1ec5110622a820301020c8405d87dd10d6073c7d884411992102c0e243cf81020c84793429f80ba05941ce854b079e320466f960b053e336c2aa96072be6339214fc05d02ae0f3cb058c810162152c0b2839d053e556c7f18cdd19b2338c2a88f5d019233943e5833b066e3c1c6678f8519a10a7e02e83cf2c12337c64080b102ca0e747448ce50aa2155c66e8ce10e5241ec14f8cce9d131a5496786af19a2333c67191e509f23d02394c283073a05940ab8f8319c2018cb068cdb2ab65424394877f19b21ad4b0496030ea63a22b06c06302ca0e74b04805d01d2581c66f472982ae152c02e955b2c161ca40644f83816202e42ab855319ca336c23b955b1cf2397434a86af09fe32046678ce319b23d7477a828c9bdb0c6418f8cd31f0633421e7c157180e06646f68cd7078e0f3cb068cdb2c231554b07d201067a3392b06d0451cb9582e07480e52c1306c41de8cd71bdb055c0a98ded01ca415a6f6c15700ba05941ce80b10a96337c6038ded190206c41df83c30772333cb038cdb27d6411434a8ff309fe33646718f5d0f963c1c7195607816202e42a584ef0aaa3394064833719a208fc1438f419dea3d8a6f6cccb02ae054c02e8165073a02dc2a58cdf033a335422a8b2119b615342a9855519ba338467280c906760cdc1988ccf19a2334c11f8efd1e82073c9408cc89643140c72e929723ee2c843cb8decac07055c1ce8cdf077a0f2c6679603036203947908ce50aaa336cb02c4771cb9580e02e81650162152c0cc8c81006613d403387cb1e0e3e1466880e9222d443e7ba910eac03017c6038f6100ca33340158243006600a47ba8cd8abff063466f55fd99aa0efc66352738f5a335a92ec45d0455492e0189080a403154ca888ce088cb492c667817908ca21e443e8e7f0fa605340a78003015a0834107806519ae338464083392a2111969258ccf02f2119464080d509de3d843e587eb029a053c00880b70981119623285550aa63394670833b2a2111969008cd90086141467184ed2a16130466e846524e5492e0bc83190746492c92e8ce5103e3c1c73f87cb029a053c00180ad041a083c0328cd719c2320419e9510abf7003c143524b863a155434e83a3051a207c4118e7f10fa492c0a655f98b86337aafbd5e919c157d618d8cd6abe7333c19d80c8abe30bcc1a355ef88a6558aaf6c69719b25664274910914921b1aaf5c6970d9e3e04af4c5bf19bd579e9f58cdaa4ab020492a55e5a2023322af1c0810106334466e8559222d577e1468f131e0e000493055db99c6576c671869d0aaa0acc66f8cd50f1e1b2c4678f051e0e577aaf0c69d0aaa3c9479a95df8986004c40a55dd99b24dfe29b937eabb713b466f55d78c4e3a42471c0ad0d321f54411886f20821b343678cdd11c63a42a6ec699063208e40058005047e334419a82e905de0bc420f8347199220ec798806919025374670855704160c12a6ec3352a21410634c83190e093a0e34c8319060a020403f800b19a233247468289083e0cd4178882305d621bc3668706860b0c6402b8eef0fce48cc7728239047e22d466682f119a21c1c18290fd1d4a1b3420d8e9698eb1a648208c7491c702dc47180e9199607fc10295d691c711dc2b080610d321bfc18c8c07222e334411f87d51d1a207c4118f0705e639fc43787cb199a1c1c36693590a6e336483b8c810a063974159913111c63a0c2dd859119aa059466394dd074603b40a655d984220824aebcce10c4e3322aeac82310de1c2a820c00100164102ae9c0610e5241eaae8c0ad041a331c2eb956102ca0664ae7cf6319013de666391271ef1573641b95c990e21c2a7bdc87b0fa23dec88455c799be13b467155c5833a) (ReplayFast.packedGroup 6 0x130c003806a880f0aac35b41ab99be03942ae80f319b60664665805b19c613b406481ab19a6035c20387ad06760cdc66b8ccf19a2116434d87d51e6a20ecab1440799c6336c672869719a6016c07280c9062a101ca8682a7053233441848ccd05e62912203cce319b6339434b85550332332c66980d7199e1adcaed9557132a0ae4100819d198d06ae02d855d01ca032466d819919963df480a8331199e335c60486b7056a2ca422a8cd481e7338c7918479003600940cc8ccb180e039403d8cdf01e6331c80185d7033a058c66a8b21221a11541e38cd681e73c8c2378cd919be13cc8fb805b0ace03940648315003601ec23d81991996050c0d582b3056a101cacc868f19a62c9c5c38b7908b2335c2f587ad19ca06646658201055a0acc6678ccd01e6493a791c56700b6520c7918ccf01ca54daab8c315063a3f8c669529f874e4a7c7194f238332332c2b384db0bae331c10085bb29061a5402d80e51e4633943d68cd7074e03240a783370fe63344a89cef123c93c8e0cc8ccb198e080479153ad8332332c0b98cdea6b7019c00384c2a57b115422352b1864e31d294dc25105dd47ae33886dd0d694066177852908164062868d127190141ae27b84f119b2336c3578e66a013062c66f4fcd81ae0354665819919013d5e18e834a90af0664665845d1e161fcc42b8f1f19bd3a7e06b8e89106e24326f1c8b310f12e2e2e284c691c713e466f43db8aae0aac1568cd319aa0c7406b845d07b647aa1a1cc8119ae116418d80d311c63334018834305e20bcc668824b1c9e391c1748cdb0d2a1b748408cdc95c33d846664a498742264e1548cd491c7084c0a18cd705460a946698cd5034e11641d08970919f0184064911706720cbc6688ccf19a6020411f8fcd01aa238c90448658d2e13c474f84c690a315a42714827862e2cda35ec4f1017202bc18a805f08da1af434a8e47054247f46688023199a0c5c0188cd300d21f2c78284c10b76058c66385c501d639cc67046bd815e209c35e8cd2904f13c423680b9098621f43e984b9015e301c18b90811ec6334401580310496391c66686ad0d4e0a9466a8175198e55c47ab935a902702bc18a80eb1efa23c42af855919b6339466e86970556320435ec2a3249633321a2c31b06520d12232c31706460d166698ce501d6157c7be430d81ce408a167c46519bd07d666c84672bd9066666f81f5054e333435e8cd9059e336c1a282ad19aa292466b805b061a331c0cc8fa902c204041cb915914f10c361d0830c8d7b07d41558cd3054e33341568cd5059e336c5248cd70fca337c0cc8cc7074211962e18464868b0b3c66d8ce303ea0ab466a8a4900b60a5c83d8ce1068a1f942828cdf07fe4344276878f0b7e2dfa1a2c1f5052e0b3c66d8ce3054e016c66c84672c590c3610685c32c4e11943fa8cd310fa0cb4a89907b19c10b3e0fa82cf0556334a167c1f5061a292466b855b055a0b3c2298cd4859f07d41538ccd1492335c18d80e100b60324a86829719a241ac179823d19920d1441382ce861b07d45248cd7198e08341868ce506520ab415586bd19aa334c42883a108a6219235ec1f51492335c67182ad0556335466983a108a6337c0bc8f1e861b07d4070805b06760c3212fc2ad19a907d666f88cf199e338c070805b0d7a3364279855f03ea336c233825f19a2445c19b8cd720f6408c6708cc70aa60e9c6f1425f999e233c2af80e100b6531c1988cd32c5608da0fac503119e15a40708c0704be331c0cc9023201244c403d83310ba6005c00d82b903ea3bec1dc904c84bf333c46792bd19a208fc67186bd19b213cc0708ae1226201ec6669599003600ac77d869527fa1f544c9881b02f2204c66a825f056a56a2570cccf119e4af466885692c56334c1988fe28d7b338c3f281a519aa1e3c6678199198e0e8c03c87970d7a336c34d84ed0b862e2c5708b7f25623b7235ec8cf0abe1f940cc8cc700f205940218ccf01c24af4733929719a21a542dd831f2c561f540798cd30d7a23c2467cccf19c6016c6038ce50d3258940218cdf0fca05940cc81a500f2331c66a83a3119e581c276881f19b639fc73392970ab611bc3be93ad0b761d443a9814d01da4a6a467cce32c4a337c3f281a519aa1e3c6678ce50d32233c66691ff1046234c36548cf99be338c6678ce50d320c9c467562599c6333c6728699064e336466f84f32ab2233e15882b319a633543c786cb119e3c1c43894590512589466b94dd0d9a4102aacd559199958ae11f831919c6038402d8165033206946638cd507460a1c064881f067a215466b84531e3d29261568cd50672038402d8ce32c56032466d855f00b6339434b907b0ab2338466f8cdd0f1e13b42df950b14921b2ab16d4c72bda3392b15c05b01c20ce47cb5001a002053ab14c4e509ee13742378cd8ac4f170c0bc814ea57b15a4070805b25793f3634d869919b63f346725625815e032c02d87d5051a0a24668823b199a0acc66a839f0746335c66391171e42156c67295db19b50a3e20681ba801f083402a83a7243e3c9c7968f35001e0a3a90fc0090016487ab11c081047e482289ec315065a0cbc6678cd7047e0e9c14787f123d933de67285550aae154466d8ce119ba33dc3288e90a017154480546bd8d2a16ec667823f19be331c89e8cd7067a1df41078ce12c46)) (q (ReplayFast.packedGroup 6 0x1c444ec4afb8bae214241ec0250202040c22387cf01fe3324104807f063e01b466780570e1e02ec00e854b01922bec670883d01d23e546658f5b19a5378e36c87a70ead2bee603855319b64134b058efa8e1f00740658f3c888f03fc664806d199e00746728447019603242ad855d0ab2336c6708cdd0c2257a438749838d9a035c668470fa296378c47f444799ca03fc664820900da333c02b807f063e1c3c41580bb1e4e22cc79284470b76260c66d869d2aa613224c1c5bb01fe3324012801d0bae338447f860f0c22337481e856d0bc5111e07f8cc900fe0c7c104806d199e015c41587e7116a260c670825d063e4a143668446930701b466780ff199201fc104882b004a40cc66d869d13064a4c66a498380da333c34e805701fe332403f831f04123c9c7988f25130605840b2819d2b8a4d6c640498380da333c34e80ff199201fc18f820924bd20ae08080ff0aae15542a88ce119b6337474a955a8e1f1ddc387444781fe3324104843900da333c02b8101063e008c223470f8d2a339407f8cc9041210e40368ccf00ae040c080831f0046301c3ab8671088f035c668823f081a111c16986cf19ba4954324c10101fe009400e854b0aae15542918ce119b615b474a8ff2888f01fc18f80ed10563c5c3fe87e1037615542a8860f19b63a4466e40d785de480c174406d81ae0a6c06b83cb07a2007403680cb0192157c2ae87b680db03fc66480d7073a0f2c66b83bf19aa1c3c66d844719ca0164104815302b201fc18f801d298e157c66580c908aa03946408187130e260c25f84bd00d9111e02c820900fe0c7c00e80230aaa1f9c05d886d107e22cc22380c901d203ac6658cd31e12115483c82f11f62102c1738cd0888f1554104831f0ab2157466e8ce10c22111c3de86488e1f035c1e581010206301c1e8875702b20094354885109c6159c3db40d7820604040118c070542035c66d83238d521ac43ab40d7980e040c080802305421a9c672869501fe332418f832301ae1c3c640487584161f0e2ae8ce08e1f155407680230ab2157466e8ce119c611b430884f1098657ac43a8cd10ff2220c8f884078a1e102cb0440d799ca155402c84b900fe066420382ad1996334c66a81ff08ba035c3f3883f1ead0c8e00e80c92c3e007406480cb180e040c080802305421a9c67285550d2a03fc664807f063e0c8c90787c28647007406481ff2c190c7e18a8afb064633940118ded063e1c3c15051e3abf2052a7b9d5f902a1215e0b382ad1901204e07480e5199632040b784f11ec50c7e1b8839d0646339418f8cdb15f637b405a80af01da301c4098cd3062e0c6c6688cd70db60f2c1e683bb0eae331c66a810719923dcc64081991996338c0b388569ee705d40a48e7f0f9e1ca69078f6286470c7c66d8ded017202bc18a80230dfe0ca418e8cd719a60c8c66e846d1ee60f2c1dd8cc719aa0aac6408ce302ea1a5c3944f7399b60a841518695080e3334640924b19c50c8e18f8afb1bda0c5401183232a320a82191cafb0646334436f831d19a60ca466b8ded015e301c1ce837107960f341dd8757198e33540838cc905460aac6668c81006205d47b9431f95f637b4603831f19ba493c672832923c6335a927c0250046448c35786d906e2493a8f1c315003a0c7c66e856101922bec6f68025002e008c6038323063a55c46688cd30dbe4b5c8f182a10d620aa41aa8cd505ce4c84497879728ea069c53c51e3863e33742b08afb0646334436f8ded180e0dc41e6947105364faa18fcded016a02bc07691e3073a0dc4a528cd707960eec18f8cc719aa54dc6728323063a33446699135199a0aac6408175104b00c44128148aa6f331c01286af10a21654ae78108a94b0dc457d8ded004a301c194832119ca334435786db249f51c4428431f8816478c1ce8ded016a03b41e583bb198e0c7c64081991996059c0a487ed0ff2493c2b4856719ca338419191f119a2107c664524f9bda0c54012801d019255c403b8ce50d5e1372902c01d01ca3e5a18fd1e31bda0eec66a83cb198e0dc41ce80b5062a03b4012801d02ea052473f87cf063e156c66880c9083e582c084859509b5478e6f683150046448c672831d20d723c46694afb9bda2bec672831d19a6204e4098ce295f7157c57d4f4186e203fc1e58f3295f70c5400e802301922bec177882719a12bee18a801d019237b401280170046301c9d98afb0d4e0a841ad844b2bea334a353c6a729492bee012801d002e4ecc2058ded062a03b401181030b32041c66385291992337457d86950d5e336c7998cb52c353cce9018ea308512bee150844b240a2bea6f6cccf003a11961938ce50abe37b218fc465063e333a791c7af0e961b82604c5650db2451a570c0b5042220a41de8cd688871bfc33a84430efe0a7435a44438cea1bfc0118c0702c6478c3be89030d690d166658201073a032c669816f088633541dd8cd7068a116422388691e620a94570444382de08041ce845d1e3a21b42218b79029239fc3e78f6320d6338a5bcc16f040203b400191111e823cca594cccb19aa050c100905f0292069c66b839d08a224bc3cb8a78964f102c6648f4104492c86667823b19b62054411887d164257dc0b281aa9643155434e95c7098d29161988f3c80cf034c0c48066932b1bfc25c86b688f3208c783887d0f96) (q (ReplayFast.packedGroup 6 0x3364640907719c50a3e19d854b00da009467b8e5d09b63204272825da24e3d8a10ec54b00da331c0768025003a0324074960b240a332c26d927b1901082e15084e3073a16ec8f641038ff63cd411f80ff874e0a1a036c31f01da009460380ff0202040c664807f00da082c10e8ce506620cf419b833b19a6335c6688ccf1f9a103402b828f04ba336c57d8ce1129e33748f8854f1e050976036821d19ca0cec667833719a208fc18f825d0512143e34d8ce284bb01b410e8ce50676333c02b80ff19920cf466b833719a2103411f833119a63f3410580c700fe0c7c076802510363cd478b87f91e4e0b4c0dd854d0d9a0972147c06d043a339419d8ccf066e334411f833119a63f3419e8cd7018e03fc664810302020c7c6038695209a336c147882105110876036821d19a60cac1968cd1199e143c40d86490d2a1f52324c50f103601b410e8cd3065a333c1958cd1047e570c036821d19a603fc19781010dfe031c01284e31d2a4242287c0ff199201b410e8cd3065e335c1958cd1081a0cb4667823f0416031c18f80ed004a3c5c3fc82d303761b34367825d8c1e14a466e421d8a1e336c10e8ccf04ba320402980ff199201b419c8cd7066633447e6820b018e02fc03f831f01da009414c882b09c613747938f0102aa139479881cf19be3d8c0c4822f1995143e10e8ccf04ba320402980ff199201b419c8cd7066633447e6820b017e01fc18f80ed0aaa1f9c780883f039e143c22c8453199640bc66a450f9f9a3d5a12ec0ff199201b410e8ccf0672335c1998cd1081a335c0cc8ccb08b23f3488582a7199908767e6820b00da03fc664807f063e087467085570a1e320412e8fcd246649546668cd1066a335c94996028c273f3434e92332bb63332287c20b080e111e4718ce2880f4ac4671421d9f9a0c7c0128017004608742aa85511056337c66d8cdd0d2a175c7f995092c0a139466c8c8119c641dcaac87cb0fa23c1c41f88d1051a0d1c36586c7073a0bc43c7867d02c233542018280843b015c7e6820b01fe332403f831f0fce20fc10e8cd7080e32040cc890d1995101e105805701fe332403f831f1e4e01b40638025080e336c90795e0880f175c27184db0d2a0e9627287de843b3f347418ce2841701b406380bf01fe332418f801d015a02dc10581ff041233846658cd71ce6066419c8ce51902333c06b8cdb03bf483c6ef40d7919e338a036c01d03be0324b0680d719ba0874672806d074a20ac32483a98ce2561a1d2c0ff199207fc1d280d719ba0874672801d03be0324065806d199e015c03f831f01da009401180bb0fce1ff445a92550e1a33443669018874b0874672806d04ba333a06bc21d19ca00740ef80c9019601b466780ff19920c7c2a880d719b61a740748ccb03fe0e9206bc21d19ca154400e81df0192032c06b8cd700da333c02b80ff1992040c080831f004a301c1d484e309b61a543bb84e50eae19c4671908b0e1607fc4708ccb1e6a0c3414494dd19a50ea610e8ce50aa200740ef80c9019601b4667805701fe332403f8101063e16ec74a8ce10416184405d88b30c990e96ae39556843b00740ef80c90196035c66b806d199e015c07f8cc900fe040c080831f01da00940118c070f521eb43ab8ce10416087466e854f0c2202ec3f387e90ffa22cc778888523e2193420585bb074a0bbc6688ff91f090e9636686710a1e21442368cda843b1b6479241df843a077c668854b0182035c66b806d199e03fc664831f0ab63c842ae8cdb19ca338434e820b24a908760368ccf01fe3324081870f19ca156c2ae855919b633843188cdd0d3a184410e8c8101aa034c6698ccb19be16fc4ca8bbf02aa495a10eccc90ab233742ae8ce10c22156c672819903e61adc0cc8ccb199e156c66d869d140e08745e841df81fe332443a855901fe332403f831f0a9601b4667805701761ff43f4888503be03b40118cdd074a0bbc20591f10f850e9666e8ce50a9601fc18f80570fd222143f388b50d9a0e943088ce10ace336c34e8706874b152c287846d0ab6336a0efc54b01da008c2b4856b0aca336c6708cdd0c2247c4236840681af01b4667805701fe332403f8101063e03b401184390412111c387883d0ffa035c2a585690ad615943f48cdb19c23374442861123e211b420689830a1d035e41e87fd088e1c3c07f8cc9087201b466781030202008c60381df0d2a413466d828f01ae3342147c209063e03b4012823f081a49543ea81bb0a9a206c3078cdd1e2e14a436682d281af1c8406b41df803a032441e87fd088e1c3c07f8cc9041210e40368ccf020604040768025004630247ad81df19ba398c06b8e7719a2183c14741df804a111c7ad870f01fe332418f820900da333c02b8101020600740648c09107a21ac3fe843901da008c6038ded01ae33443d3840d1e02420c3ab81bb088a0ea41d286610c26237c401845b03bd37b602b8c070d9a1e9c3ab86db1bd93d6e223870f01fe332403f831f041201b46678057004a0404081801d019230243f48885107a1ff421c80ed0046301c6708f5b19ba18448f8840d19a2035c36d86cd0eae143c2368cdb0bb221427adccc91cc63c9629485230c6a18aa731c0570d9a1b746f6ce6319a130266038ded19c2154c2a78cdb19ba253e4288c09129d37b657d8cdb1bda153466e4ded8aee) (ReplayFast.packedGroup 6 0x331c103831f0176052c0a28cdb01da008c0a6425f80fe01b46638207063e02ec0a5814519b603b4011833b029b0a841ce814c8297051466d806d198e0074011854b0aaa154c6728ce10676531c7ca82a1019203941a28c80817706cc0368145029606cc05d833904be01b46638207028a336c076801d0abe531c67180c91996204c07287cb19021fac0b791e2860b2e2cb0d425f828a01b4387814a817702ec671420b828a336c0368cc700fe081c076831f029b57e479640bb99ae06cc0a28cdb00da331c00e814b06761c3c05d854b019203a440980eb01ca332c3e58cd319021fac7af816f073a0d0a05dc06d028a06cc0a5833b0e1e1a54663820700fe336c02a831f01da02ec73f8f7300da331c103807f028a336c18f83a119aa0ab47b38c80829752d46a186b30ea204220a2c06d198e01540a58c070d520514667814d1992081c18f807f0d5e339414c86b10d2a00743d7870b0ace21bc06480cb0fd1053608281070645051612f8c810d521a540a6839d00da331c1d3830519ae02b410381451992440466887d51e0e1f2c105430580da331c0a683a719ae0c7c35486950296111c83586a9060a1a943558569063e3f340a5869504be320492a8cd100da331c0a683a719ae111c1ce8025002e00740118c0708a244049908cc909b601fc1d24305863e3f340a586a90d2a4954668806d198e05341d38cd7073a3394182807f2bc9111e197833519a633447e6925484bf05340368cc704be01b46638199199608040a586a9240a1a541978299066a334c6678cd11f9a588a0a5c14b190205340368cc7088e097e66b83a70742097c6674447829632042a586a9004a007407280c9222e0cf467b8e5c829701b4893814b0162082e2238f628297152c07680b700da331c3e587eb029616ec03186a9029a337c2e08ce10e0e334c10580e90cae06a486f8ec72b2a179c2f8899e84171f4441f87cb1e0e02c42a586a9029a007406487df199e1abc19c950d19ca335c6688f570876082a3efc6a90d2a05340368cc7003a0e9c3ea8cd7222e3342383c06d198e007438346a980da331c07680250ab6138c26e85bb0a06320489386a9016e02c40a58ef70e191aa6012855b09ba140c64084ff19b200cc036912709ca138c2dd8cc701da1aa4670820f029639fc3e7806a8d53156c0a6806d198e00743548cd30e0f40540758cd71efa0e9c66746a9804a156c26e85031902338c0368cc7003a3f343548201041a332c66b80e91ce6233c67246a9804a156c26e84e509c616ec0368cc7063e03b4354814b10ee39fc00094f88d5301b48934649863e391c66880811ed908763548cc6829b156c0368cc7063e009400b821d09b613742dd8695029a32040cc920501ca332c03d8201053205948008cce829b19246698fcd004a087426d806d19be449c0a68e7f0f9e3fa4671421d80da139410e8e7f0f9e140c6408707199e143466991271f9a3d8a386c4ff224e338c7ae8cd88e0f140c640821d1cfe1f3c3f98ef109ca0c7c363864919a51b1ea7d8005050d08760368cc70d8e02dc1008207199633240cc8105020e320410e8ccf0e0e05360368cc701da16ec893814c8e0f0c7c0128c0709c61a54826828d2baa339210ec0ad04391b1e0368cc701da0524354d3ad21a119260368cc701da00944788331065a0cbc1958ce5199e335c668864919c61a648f28ef10a061fcc640912720a9192626d84dd0b761a548f0828f8fe2479210ec06d198e03b40128c07041e08041038ce1199633240cc907d020a320419184e309ba16ec272912713f23d8a105c20b19a60874667828f0a1b0d6c7be444980da2924663428f8416334c10e8ccf065a01b4663820d0102015418f80230a96159c2b0856901761f9c6708cdd19ca21ac45a86cf23de0e743868695054108760368cc7041a020402a831f074e0a3c2a585670ad202ec6708ce510d647ba105c06d198e083402a831f01da00941058ccf074e08742a585670ad2453c670850d19c9082e1058cc9020e04140368cc7041a01540118c0706461124063854b0ace15a4150914f19c233941ce850d90da47ba224cc070416332408281070646112466e8081004a008c27186490b7615442868ce5073a448a224c20b1992041c082808100da331c0128023180e15842248ccf0646138c32485bb0a1a0e741d0912319aa33941528557199a3384aeb86cd03dd14360368cc7041a0c7c0768fa323c111262b0828f80da331c106831f01da00941d3821d843a21a4224421d8fde3cd40a88fe123c9082e0368cc7041a10e416180ed036608740dd860f051e082c2868cdd1d221b34433450d81da01b4663820d043a06ec18f80810c1e0a3c1058ccf074e242c670823f004a1aa427185bb1e5a47b42868f468d531a5480591e519ca207cae9886b20f2332a147c5670ac233843088cdc8417020418f806d198e083402a82c303660a3c05d8e7f229e22d401280230416339432486950d52445466e86cf0e0d19260368cc7041a015418f8f271e6203b401284e309ba16ec2728f2d0742335415682a51902413c666420b86761abc105428f80da0094011854b051e448c357837128fe138a147c54b19ca155c2a88ce119ba543c88a87531d2908760368cc7041a0b0c0408055063e00943fd87fd1e621fbc05d8103199e08741478e671cca)))) (q (q (ReplayFast.packedGroup 6 0x51466d8055199e1a740068ce1029a052c0dd806d198e0c7c00e8103040241ec665414d83760154667814519b601b4663831f029a05440b38ce50d3a003c66b833519a21f54411887d2296564466e8e6119b1054606381bb00aa333c0068ce1028a336c0368cc701da02b47e68cd30e0e0cc4195815119ca33443f9869d2a25059e0dd8055199e01b4663831f01da0cf419b8cd719a208341d38f8e829b06ec02a8ccf001a338405d8cc900da331c18f80ed0c4e3374041814d02ce339419e8cd7041a3dda0b3c14d017633240068ce10c4e337430781bb00aa333c0a28cdb00da331c18f869d001e3e0466b86cf066a33420a6c0c703760034670806d198e03b40568fcd19a61c1c198832b02a2339466887ed1106097a02ac00d19c2059c1998cd106763394040831f065a334c7e6806d198e015419c8cd7041a1fa4442825f1e4e1fbc06380ed029a332c147887711d6215a147c5bb0cad097e05d8cc9028a336c3078627120e33720a6c06d198e051466d95f9033232040b3832d19a63f340368cc70672335c106833319a2020418f814c8377051466d806d2bf2331a0b3c00d19c2052c0a28cdb00da331c00e907b0aba332c064820101ca32040b795f9001a338405d8cc9028a336c0368cc7063e03b443b87e3010613ac66e8cd90c4e39820a5c01d01963e4a006c0bb199219040dd800d073a008c0b38ccf06720a846038107020a1a9c8e7400d82ce333c0dd833900da331c107814519b6171405d8cc9020e041418f80ed0046301c43187f510fa052c7968081010600346688cdd0992107c34a92f505421b7c1e687568297051466d870f029506ee0b38ccf028a336c00e8cd704be06ec0658fcd19a62914196814b99ca052c34b8ce28377335c0dd814519b603b40368cc704be218c3fa887d0fde059c667820f0b8a02ec664810500aa0c7c0118f2d079e003466884c906661a54150877b07ad06ee12f814519b603b40368cc710c61fd443e8167199e083c2e2831f055206ec66984c11f9a0034796425f82ce333c0368cc7041e051466d85c5063e0e7422483a119a633547e682ad054a06ec6408ccd006201a43e986491eda21f434a8d7e83770ab4948416784be06ec669814519b6059c672869d051e01b4663820f0b8a0c7c076814b243e3cb212fc3a5199606ec669814519b6059c672869d00da331c18f83a319aa111c069825e888f083c2e28102874b06ec669814519b6059c672869d051e01b46638447074a052c1ce83a708a2335a147c14519b601b466380ed06560cbc6688cd7074e0a3c431444782ce33940dd8cd3017633240a28cdb00da331c076840b037a111c1978cd7074e47bc7b28862888f06ec66980e7028a336c0b38ce50d3a01b4663820f0b8a0c7c00e951519ba23e411781652be50e960a28cdb02ce339434e806d198e083c2e2831f0205059e0dd8cd300da331c107814519b6171405d8cc9063e03b4198870f040e21dc796816702ca0e741d38ccb19ae039c22881bd045d081e05d8cc9004a008c040808319a2081c66e41678376334c198870f00da331c107814519b6171418f80ed10ee05bc0b3825f856a32020ddc06d198e083c0a28cdb0b8a06ec640819919964994671420b8d3a040a0ddcfcd00da331c107814519b6171405d8cc9063e009401181030d3a33940dd80810106334466e8337040f159436e82ef038614a20ddc06d198e0c7c107814519b617140a6c0ed224e21da081d08f2aaa132205dc0bb029a339400e8331020603ac0644103829a157c67240bb829a33942af8cd31f9a01b46638207063e01fc02a820b0fd222dc3f08f170176333c0dd83a719ae0e74081814d19ca1eb4670825f19a202ec667823f028a336c0368cc70b8a081c18f80250c9a183c3088cdd0a521b347dd82d284bf051466d806d198e05346728cd3037602ec66783a719ae1eb467085c51f9a081c18f807f00aa082c3f488b7004a1934307861119ba1b74294420b80da331c05d8ccf03760e9c66b814d19ca051466d85532c3506ee66981030176333c0a28cdb00da331c00e81bb0a96480406480e9190223a466541bb99a63f3410541039f9a053467280bb199e01b46638207028a336c18f80ed004a031c19e833719ae33441d3840d0206082c0dd854d0c1e33743928528829b02ec667806d198e081c0a28cdb063e1a742aa814d074a334c7e6825f074e111c66b43a5829a051466d80bb199e1a740368cc706563344afc913c829b051466d80bb199e1a740368cc701da00740a683a50196052c06483a70aba156466b8ce119ba3eec65a43a5828a336c2aa80bb199e1a740368cc7040e01fc02a831f0fce1fa4778887d04be0e946698613102a320400980050992051c78743a580da331c05d8ccf04be0e8c66a814519b61554103831f00fe01543f38ef10d3a0abc8ff8ccc84bf051466d855500da331c103831f00fe02ec667869d1e2505360a28cdb0aaa02ec667869d00da331c103807f063e0e74789814b828a336c0368cc701da007406580c90aba15646708e8119b902ee0a28cdb00da331c076801d004602ec0a580cb1f9a334c1968f7d148a3e54150855919ca33841ce8cdd19c61a5c740414b8176052c0368cc7040e01fc0a28cdb063e097c672814d0672335c10583a119aa0ab46718c810d2e3d9a0a6c07f00da) (q (ReplayFast.packedGroup 6 0x33441a19621073a334c7e6800d07ea335c22c83cf00c60efc1e083b7198e58045bc915280c7334c1fa8cd708b20d0cb108213073a3f340298063001a3354220834512ea103466481c5039e0894408883f06ed0fd61a196211f9a00341e583bb079a0f146638cd508ba58041ce87cb0fd605242258b78874b0a6c6698cd508ba0d0c1098063074a0fd466b83cb034e261a1fac29b19a60e9448f8293052e335422e83432c42084c029806306360f3c173898705e2069c14f8ee6874b0a4c14b8cd508ba0d0c1ce8fcd074a335c18d83cf05ce0bc4784883b1e62214c7b183f70d86338a1e7c3432c420e747e6800d08160db483c886910da3cc478e960107a2331a1d2ccd508ba0d0cb10839d1f9a00341e583cd078a331c78e883f06ee3344b0087cb0f9e1fac4078f0b14a24a0c664437788ba3f34ab14345853e069a1a1c16f030e57f217ec2fd001a334c1a18cd5047205947cf912684730a9466687d1107e1f2c79b823919ae0ddc66383bf06890dde3e58f370472335c1528ccd0fa220fc3f580c1180e08341a2839d07820edc0a785bb0b86579a1a2ce4719a203a483f8cca847302fc1528ccd07760a8472382391e9a33421a1ccd305fa1f3c42a8063017e0f7c0c68d39073a3c7c18fc45d2c190bf606582d3199a0a9466a818d1ec50b4e01880cb00d10a3e7838f05102a004c884428d86323f340068f311e6a3d8c36381652072449a12fccc7041a3de2120c66b0d2108de02e80631f9a334c05880af019608ac52288f11f2a081c6728cdb19c221ec34b8ef12bd221940028031051233341518cce80233f346698063045623c466d8cc72bf2449c6638fcd19a6018c11588f119b613c405880ad015e08dc6708f9500be333c34d80112be6130a11bd127198e3f346698063045623c466d84f1016208dc1038b8b00be1a6c667423789e221e443e8e7f0fa649dc001806a845732047e68cd301620034198832d065633946678cd10d321f54411887d0456336c278914908f216ec0b2815d224d08ae6408fcd19a60cb4667833119ca1a641958cd10faa207c459886b065e335c0698ccb0456059c0cd81ff19a9059e006815d1f5216ec2eb839d19c247bc47f8e3f0816183c0b3422b998e449c7e68cd3065a333c1978cd7074e0cc46728699065633443ea8f070f96207c73f80ad253e05242dd800300d6139427b929719b107fe64083df03fe0af4667839f1f9a334c05880cb00ba2914672869928b2207c4118f0710aa21f446987cb040e0d3c66f818d0f1e13e403583f50d9211e4015803306f219f466d8cd90502110c733420781963f346698a4519ca23c40648cdb0ab2056c2368cdc83ff3f3466980cb00be0cb415182ab1efa29144788ccd190215646728cdb00623374278846d02b621f43e995ff00d506ee2298f5682cf0734664415b89e2442205dc05f2a1a33443e5887101920cec672855114e5019e67184ff19b232040298061001a333c232806719ba02ec672806d19a60afc83b87cb1e0e059c66b81bb19964b3c6688f85073a0e9c0ad8cc683773f34029800d040605447bc8ce10bae41620b3c06100da334c7e6833d298e332cb0d8151840a450a05dc06719ba01846678465190213fc66c803309ca156c2a880bb019223c406580e9057e01a42038ccb1e62080c102820103fe335c6708cc719920ef43ec40bb99c6333c34c855108d2320401980bf119e335c05d8cd10656334c15f8fcd20ee101c3e5820d1e0e331c146839d105102ee11f87d50d9e206c7838f1711061f2c169890900d6102c206860f224e3ba4664406780c2333c2328c8109fe33640198cdf19c6139428480bb19ca1a640a880bf02ce334c1958cd10faa3c1c3e5806700d6332c0b2823682cf338c667869919020d047e6907705761f2c3e882571e0e21c441f87d505120d1c12082fd105e235436a870482a313fc66c803319c613942ad8061019223c42b680cb19a64d6403486cd0f9621c482040bb88ee01842328ce309fe3364640855b001a301c03680bb19a64c3483b87cb1e6e3c1c0a8856d0a424d648ec86cd0dba334411f87d51f0a0b4c34a839d081621442c8877926a609241bb41519902338c27f8cd900c201b466990770f963c1c7988fcd067a0cdc66b8cd101021f547c28695074e331c57d8ce12282051664080b109fe336401984e500d21f3c42a880f0f963c1c05b80b919be01840068c070aae153c6728cdd00da334c05d8145199e0afc0a5833d066e335c6688f791f0a0e740ad8fa9199605940a6c65b08b208aa0a5c0610aae33940368cd30a9e337405884ff19b200cc27280690f9e203c3e580b719be531c2b68ccb26b2062432d86cd0dba08ac66884591f7a335a0a2cce300c201b46698cdf06761abc15291fd298e33541ce8ccb08ba062c78f40bb88ee018403684ff0ab60aec028833b0d5e00a42b68851049e093455e935280db03ac522401d999632040b7801d24e602c405b805f00ab1aec667401daaee332c6408cd3003a152c0648055199e1eb41a28c81003a05bc1a18ce280ab498c939401d86760cf4667926319ad00366038025028a336c05d8cc9020a041c006854b0aaa154c2a68ce519c233743138de30a5100360368cc7063e03b400e800d19c206ec0a6805519ca081c2b580c901d23e540728ccb19a632040b7927e80ab) (ReplayFast.packedGroup 6 0x33342aa8cdb09fe338c66c81ab20ed06ee02b8c811f9a13940cc8ccd0d9a1b3c66e937f19b200cc03481ab8fa220fcaf782a519a9066601880690fa220fcaf840bb82b60ccc668833b19ca00447e680571902338c05d8ccd03de57c436686cf10763374798937f20ee336205dc01102b6338c05d805719020ce466b833b19ca3f3414c82a521d2335466d81bb09e220fc7bd40bb8486004402b8c8102b60ccc668833b19ca031c02f800d19ba1b3c05d907719b2013c014846f08ea336c37484f10d2e0a645c4415b80be3c6c66e819902b6336a0ccc05f1f2d056e02f815b1f2633820adc0571902483c02f8ce308da15340088fcd00ae3204064855f19ca1a5c18e8f7b02b63c4441f88d110fa06647ab86cb0fa633541f98f6283332b841078cc68023334c0088ce282cf483c3df40f390523352058d617199502b640b87d0802300440568ccf00be14342ad8cdb0d2e06aa056c0110d321a6c6728cdb06623f92008c057190202b402e805f00c2331c0088ccf19b613c405880f3122e0e9c1d18cd719aa0abc666823b006201a43e58f051e0e0a3c1448ce501720c12079c0ad00ae32040308cdb09e202c402f8ccf00ba00441ce83ff127a03cc66682af19aa1e3c66f40f3851600c4b0c40b1815a02c4030805f0d6e1eb48e840b180ae320402f8ccf00ba004466b832504bd02b60368ce500ae32040588167199e1adc0568f7f01923344115832f0faa335c40f8f0710d622cc3e580f300ae238c6404167816201b46728057190200347be816719b613c42ac8cdd08da056c43e87d305360a8c6668031033201ac00881651f51059e19688f08163059c667850d065a0a8c66681f5033202c20fac057190200340698011199608dc472816519aa56fc1e581ff19ad066602b8c81006242042ac8cdc82cf01b4672805719020c9c0568f7f01923344115832f0faa335c40f8f0710d622cc3e5816719b61554057416780ae3204b148057190203ce7b1816502ce449a056c32700ae3204063854b015a02bc058c8f119b502be27887be815b015c640800d0022081c11b887b02ca3bc48028fa880af338c0cc8ccb00b603cc66982b1056a0aac6668cd5199e015c05780ad00da339434c91ff103e21ac05881f511e102c60798cd3056233341558ccf19c6016c02b806d19ca1a648ff881f10d602b405782b519aa066466580b11fc607d61978cd7073e4af2058ccdb01e6334c1588ccd0556333c671805b00ae01b4672869923fe208c43e80b1001a15642ae8cdd19c211b48a588f9098616ec66384e51642057202bc0f319a60aac667805b08ca03cc669805b00ae06ae0368ce480af338c0798cd303563f8c2a582ab199e015c1588ccd0332332c34c91ff1e6a07d479382050f8507d66718ccf0d321bfc041891f19ba158435b41ab81e6334c1558ccf056a3354671819919960c54198832f0656339466b8cd10d32080c92a85550aae336c6708cdf0a06062c0d540f399c60664665805b1f9a03940fa855b0a06032418a822919ca08fc15382b32262333c66a816500ae1a6422e834301e63d5c670883b107e155c79a908d0fcd08fe1148ce500b603940fa855b01920c542818fcd068206646658ccd047e333c156950d05323354668830908ba0d0c04082f303de243c7728701147908fe67183151f9a0664665869904760a247468f3505e620ec668890d066a335a114c05b01ca07d42ad80c91f9a0d040cc8ccb001a0cec19b833d199e334466b84590452333415c82d122163a2c1ce83a71072331a114c1991996016c07281f50ab6032419e8cd70406116419d8ccf066e334411f83150a060034159913119aa05941cf9021050e3bf4664881f039e21ac112c225038907d60728fcd0332332c02d800d19b60f041bb81f519ca157c064833b066e0cf46678cd119ae020411f87d508b2080c904881f1e6a15342a9880f10763374670822920fe073c6669281056633248108cd483eb0ddc66d8ce30332332c18e83cf199a07d43f2850502ca2c840d582cf055a33846638cd5040a0d2c65b8344879f0a9caed8cce86ef336c1e08fcd19c60664665837702ca088c3f28cd909d2119c1e78ce51eae21cc88443cf99c605943f28cd909d20f04072805b0abe032419d8337199e33443ea882310fa4a942f98cde87830394671805b0d361a5c6678ce506763cf21bbccdb059e331c072805b07820ddc0408083123e334466e85590192543419b86b68783039402d800d0a96154c2aa80c919c2339419d83370356333c66884e500f214143ea815d19b2208c2dd887d25490dde0cc8ccb06ee335c18d80591f9a3a2441b834a86ef03946718f2119ca1a5c18e85552b9a0d2a167c0e51f9a338c0cc8ccb00b6080416782b3055a3334667823b08ca1a6c144881f101e0ddc66b95e32c2248221bbc2011f9a003422c8f51164e2072167cfcd0332332c66a845d06ee335c1d083c1054e0b3c66643c199aa335c1d08199199608040a18ce3199e0f4c34d8971122a4a4c94f807909762b221bbccd50332332c10080e51f9a0d04671805b2bc60ddc66782b908ca1a6c1d195db2c1e3c4a1bbc05b01ca578c0cc8ccb067254440648ce10abe0f6c672434b9f9a0664665800d0696243422e8cd719aa067479d43459f9a49721a1c19919960814670900903550896205907880c7))) (q (ReplayFast.packedGroup 6 0x15c6408053000e032c005800d01623c3a057c057190200cc05d400b80d2335c0088cc700ae32040008009001602bc66680bb0f961fac78380ff199e0a9466a817520bd02ee00380cb00ae32040068065016303a405840af800e335cb068057190201fc66480010022331c1068007019600340b7845920b63d840e787cb038a3a14205844480d3335c0038b3700d201fc6648009073a0044663820d000e015c640800d01d2332c0b7845902923d2c3f981cf10da0892034c39d0022331c10680070196015c640805311763c9c40587ef00c30044663820d000e032c02b8c8100a6003407480eb1996334c7af845920e633247c18a5080bb090c8874013843a004600380eb000e015c6408cd319be0044b098ce2802322c4008801319b6175c6708cdf19a60174667831900ae32042dd8007019602fc02980e91996081432d815119ba192c32385570296183c67290e90e423a42009ccd300ba333c18c80110b7601843e58f051e0e571c287828900261312030c0571902001c065800d00c23ea40b2872880c3015c6408cd300ba333c00885bb000e032c05e800d180e1e040308ce10ba2337c27782d300d23d8c666803301ae09248878cd880c30c64003855300c20814b064061800e032c057405d80c2336c02b8c8100ba001c67184f101760bf466f40bb801a0a6c7d4406180ae3204006805d1f520f240088781000e030460385d3208a337c19184dd09ca0bf4671405d99a6004400380bf00ae3204603815700ba336c2e985d90bae337c4818ce10542448c34a8ce519c6155c18e95c92c2501760b280070196015c640805d0f961ca202ec01102ca334c2dd80070196015c6408f0500ba5714152950b19be333466e8f6104721a5426392a50aaa3364672937f2c3a1b74668405d8022055c0038057001a03a48294011800e032c02b8c81001a058c0ae81650022334c02e8ccf07960efc1e883c919ae335418d84530f9a580202ec05d19b6143c0088cd30632015c640805d19b600340b1815d053e001c06587bf2b8a03a466a87dd19950176006816302ba0a7c0b2839d000e032c06080571902301c07480eb199606c466983bf077a0f0c1dc8ccf19ae4fac18c82030d2a577a010c5f10bfa2cf2008c057190200340ae8163000e039c7c6400f88de136a003c021000e336c03080110176333c18c805719023f34029855b001e338c064833719a2020402e8f2724aa3cc434a90771cce336202ec00f000e336c030855b01920cf466b833719a2008405d8ccf02060844104820301e613946708cc919963e1477a95d0801f338c02e800f19ba33940038cdb0ab6008400880bb199e0c6402b8c811f9a014c34c88cf2116040e66b820d0422331c6708ee1200501766728021002202ec667831900ae3204272828d19c6238434c870a801f3394010800719b6004405d8ccf0632015c6408fcd00ba335c007955b21d21394671825f18ea175c1088ce0801f02ec0038cdb00c23c6c008834119ca017419f8cd70042333c18c805719023f340068695001e1394269825f02c6101c3bf95d923d63a42007c0bb000e336c0088ce500ba335c0108ccf0632015c6408fcd1cf216ec0078cc70bae337c670821119c613e463a40d780ae32040068165031a3ea41dc8cd480bb001c66d855b0042015c06b8c808043001c66d8061002202ec667831900ae32047e6854b0042097c8938cd7222e334402e810319ca399c66c803300ca1f2c6718f070d321f52081c00719b6018402e8ce50aa233742a580110176333c18c8fcd00ae3204010825f19ae445c668869519ee1f5473c8f070f961c3202ec05d19c2004405d8ccf06323f3402b8c810042097c66b800719b60184739405d802202ec66783191f9a015c640802104be335c0038cdb00c2155c2a78ce519ba0cf478d4021800e336c03080571902004405d8ccf001a301c0108fa902ba0e742e985d719be33842ab854f19ca337467184771e3613e419b8cd11f0a3c1c3e594fb20ee00ac66c9465194a399a010c0b7000e336c03080571902004405d8ccf1f9a00340b2829f02c6175c66f8ce10aae153c6728cdd19c63c6c27c8f631e420cdc14687cb19ae33444068f071f0a0e7c66a819b029a332a003c00d00ba02dc01080070b76057414f816280bb02ec667850f00220c6402b8c811f9a059a003c02100ba040c2a6800719b9040e00880bb199e0c647e680af8a1e040a003c05719023c6c90780110176333c18c805719023f346ef8ce519c60cdc34d8cd10faa208c783887d0f96131400394fa8043004405d8ccf0632015c6408fcd198e008434a819919ca338c27880af0aa63384afc9273074e38cc40f8f071cfe1f2c8f0800329f5066602b8c81002202ec66783191f9a077a010ccc7002202ec667831900ae32047e680530042339434e85550416247c7778f13117600140a392608043331c00880bb199e0c6402b8c811f9a338c34d84f1123e4ab47888eeb19ba338400e802119a21f5478387cb04b9008696786dd0042249c2b989d882b7187c0e340f3841a331c00880bb199e0c647e6839d073e03ca05dc15b002202ec18a833b19ca0ccc668833919ae06ec2728fcd00ae3204006819903561f2c41b8f632bde243466a8ccb11ca449a0d5c8710e11066619d8ce50666334419c8cd700ae32047e684e50332) (q (ReplayFast.packedGroup 6 0xf161b0838087874b241c143c186720a821d2c1b5043210ec76d90a524490e86119816a86ef142c4d186d086971c4437042418dda09021a3c36311dd0d1632892d88687096c45f8843045b08b4341433d88024562199c63b03fa07cc217949e866305bc0b98c8e864b1cb43d2431f8ea60dc41b791ab22350c760a5867b1d56006409b431986c24942182c49d2af50bf635f8d6c85a7021450d8d6905f235ba168d04509b50b3e00c802302710a7e19c84508533008c01393f113ca12ca147c12f023a4a62146c04d200d0a2e070911685133f543d941fb8096011c0fd4287810632c213cc23504bf02fc22840fd81fa4d0212ec6d322c21042125c4890d824e6c29a423f8dee26ea11dcf6904f602ba11cc04526e908de07c81c68457036c114c0450149089682284de817709ec3cf87a3017643841cc421d8e224182108d3e325da2ada107c6ef2469082e28c9026840f100ca2d42018de20b742168310829f04bc0a741ff8dee09bc57541f5825e002a0f7c7110f6107862c4858d2961077ea6890b51ed246ac9f441bb8e2a403a0d5c43128d20e620cdc68f0d261d4c3d0839883331234340418d894e4a2a0c2c36507f604a41cb41838b124334ac285b10256046c26b8b0883030a6c35b4041809601040d6417586ca0fec76e41678862435a0a8c43104da40d20a7c2790015053692d84208297009400d8136829324b40a486050c162eaa001c0031a4e34641798d20829324b45e3892d0bfe2eba081c1031362267c2f389a6828b0db4a4b4005998200140a28d3b0306327a0a2c17702da325a081c103285a2672081c5fd25d503fe3ad922c81e701f418b82f51dc9017e285852f2af9017602f805c81cf328465540d786c2096cacf82c9257207541c040bd8b12106205dc499095616bca3140b988620dac08e90d6816f18d405ac75f299902ce24d8d5e8163127c2da8751223502be37d86908147100ca6d407f886642aa034c5eb26bd019e12b912c80c70d5c39940618de20b743734057826a2f6400540558a3240b2015c279026a0e6200ec6ef0dfa007a009c0df0145004607c81e0801b18ec04e84a70a9100263a9874b07a9001e37d82711fcd00160c08179031a0612001c0031bd20bdc6e4400385f20bd46e040018022331c0008005199e00740018cd706360e844c98cd2800700146678011198e015c6408009199605bc0008007019602fc006800305463334018882700ca33443e5824b0fd6004c15491111651000e00e839d000a333c0088cc700ae32040048ccb02de000405c80070196334c18e8317000633946688cdb19c6391c35e86950d5a3374838920d2bb900760028ccf0022331c02b8c810012332c0b78001000e032c006805519a60c5c18d800319a2335c66d8ce3049613c47b180130f963efc6644013883e44ec87e81cd0c6e5532002c001000e02f4232400380020c6c66b831719a20c746728319199e02e405a8011198e001c06580c100ae32040068c070d5e393c1dd83c5079a33549f581750b765804b0a87ca8003001c074800100ae004c66e8ccb0056336c0088cc71902001466780030f961fac78380671cf243a42dd8695213223aa009c011198e015c2a8854f0025000e6658005199e00446638057190205bc003801d000200ac66d80cb00ca02bc386800319b2399c94b86950b76537c73f88ea800b00446638057190205bc02a8cd3003a00040158cdb000e032c0028ccd04860a948918cd519c633940308cdf107613e47dc40058022331c02b8c8102de0154669801d000e032c05f8f610f961f4479b883f00c6334483f800519ad018e3e8883f0f9621c402a8cd3003a00040158cdb000e032c7238e4f0d2a33941a382f11d461b34382401d80020e7400e8ccf016e004466380070196015c64091271df100761ce802b19b602dc0088cc7000e032c02b8c8100d2333407480eb199605bc7b088251e3a018c3e59111107e1fac0a785bb00fe3394357801d226e0514670407f800e03ac66980e9199600ac66d8557121a33847c38cd680d3001c15182a52c1a015c64083a500c5018600380cb063e3d5a015c011198e001c02b85550aa603a4009cce5003a3382005c3672a61000600980b1000100260748006800b08f47a6400180160014667800100aa334c0088cc7000e032c02b8c8100a63c3c0158003006600c478a8cd9199a0e7405d40018022331c00380cb017e015c640808100fe02cc000800919a23324032841f0f961fac7fc8148800b004402b8c81224e002c0088cc7000e018403480048163001c0088cc700d30804b06400580aa334c0088cc7000e032c06080571902014c45d8f271e1e49643e58f35000a16ec7b1828909ca12f434a84e119b501860088cc7000e032c02b8c81010201fc0598cd1199249f477c405581d6001a005c011198e001c06580571902335c106800b19a6039c665816f00aa004466380571902001c0058cd301ce332c0b78cd701960a8c66680311cea019400487cb0fd6417c4c9400b800e032c02b8c8100a600446638cd7041a002c79387ef1176202c0348ccf074e0182034c0690022331c66b820d00ae320402980070196002c45d87cb015e3364058802b0062333405dc243000e02fc05e80571902003415086950052521c2378cdd19b63c4467140b180d200446638cd7041a) (ReplayFast.packedGroup 6 0x197644394128c2f01d415b459d88321d44863455f8bde160c3218fc088ab1b04209c8c5110213ea19ec43526e501f633c8254800f10d4003807d0f26437400384350fb21e4c03e87f30d9610c421687a30f3a197458c8bd3036a104c1f692ed13621e0419e8bb527b2044c22a885d10c2225440388ad0b52429c84984830a5a02142849065174111560da8f43087211543d98edb0c824dac40044138f46157c2ce810b082516765e981b51e8a21044248859100e3d0c22d8eda8abf2f4c0da859d0226533c30b884110922bf475f8859100e1e042af465d8f7a01f219ec3fd0fda060a03ec00700fa1e4c5b2407d80fa1f64003879316b901f63d0807d04270d5c13892af0f9e1cca03ec793000e2dac3c9800712461e8403e8b2d0af21de4adb94d480fb1b2c003879316de198c3d1843500fa084c1788e6b036a2d2449187f30d821de481d84830d0222f442c8f4308721ec410e91650dfe2dc47f692b70aee4dba109c79313e101f63f98007086a10c421682f100fa084c4f889df0ee61f7c914930e84271e8c0898ecb1122226c75f8809042639ac19e897522da0ffc5614213836a3b6c32e93f680fb1e4c2ff859d0fe6001c21a843105e239ac4f893d71382262c0da87371e8610e43f4878122ca4fdc45488af108a20243e9807d07be084c40f47e9800e0bc473587f3086a27c40da859d0862270439b8f4308721b2c5b7858115b61dac3bc91651d72198c3338dc32a0a2dc219ec33d0ee6277c40587e922ce3b2a3fdc76b23251fce3c9880c8f9f10d43d08271264e52743f9473790ba218444a8807115a3b2c03e865b27ed1b2e3d0939e8c2f4c2c76787ce8bb31ef458c455f9e864bec21c8bd327b24fea209d0cd1769001e21a93850f72001a0c1c5891025001e3dd881d102e203c3fd87d9086a10c42168b57036a060c36186c516c2001c5af418396ae499c27283610f061e8c3ce86cb0abe4f5c3068985030608447a2884110b2467c209455f8ef2499c3c187a30f3a185c1ef83f125da261414d81570abe51742ec843910223d0c5a0885d112a3b2a30bc3611e8a208442087371d7e216430b94fd08251b2e5b087630d960fc430688208d971e0c4c286cb03923632410c9051e891b2e3bc84e527ae162486685b10236072c1d995850bc2084481886cb1b0e13bc65343b38ef211bc1d984dc902716c4ac28813216d20763dc881c8fdb499c3f6481f80f2550240ec7a124ce1eec59283570af256ba40cc7bb16c1205e21688158f721f5e3dd8b06812302443eb8818902711bca4148118b124334ac2870508de16c2407c783101b10c49a547ed8b12433481d846d09221fb43829465049e3b72405c10b13be29ec08990cd16091ff64f585fd13cd1fee21a84310ff64e143c1811326951fee3d1810b0f0643349a847f984e20d5c4fd8733293a1fd695787f398d20fea3f8c17319211fae3f5868a827f009400d813e8fc3257c3f083ed12f51fb6a3091cd026e1fb4a3247efa90648f23f6c46f2b091fae7b4827d0d251fa6561954514f51f9e131826f00511f8e0ea808c8fc3257c53f47dfa4323b2a3eec7dd2b82043c0868aa88fbb267c4a6811312dd1f6621684350f7d1f4e4e08f4515251f3e21d92248f9b488475781c48f970d848d247c3905a1f0c4e983f313951f0e41683f107da27c23dfc7a30f6f164432890f30ef229b23c7c2ad07b9027e04f81368e5b559c2db472994d62a8c59d83e115cd1c4e84283088e1f16ac8b383c48e1b1c447e8470b8e9e1d243aa929a876719541d947098202058a383c1c50c5d017e321805e8e0b046c09580288dd310b4a7146df8ec633b2325c6eb0e251556011864a811b0824046428b8e8a155202dc05b051502de37e80b6805710c401546dd8c724e5a365c1951d1d1b2637594fe8d8f18cc857422b83d608aa35ec6ed20511aee3bc8a9a8d631bac92646ad9d365152355c44d29891aa6219946c8d4f10bc9e5468f86e251da327c6eb28dd193637b827e8c97005c9e040f1841203c2324d345271d191e00b8fc68c5305b4a4246038ebe52021fbc3f70c05189e9d3895c875b0f941d646138df64de22ecc36f23ad174e06d90848b8b29c49e98ab083c7036c0f145758c4e15d22b6c04b1da515a609b813b009a27420f4c7ef1e6a57ec82a415b81f207a40ad4561866e1b7484d455f8e9a4aaa2aac74b0ea608922a7c131023e4a62222c6630d7e17ac222454b88de3c32297c29f1dc114a609690cc8a1f1944319915b26b242ba286d42f1c85141699b819889fb18dca7a44c98dee4122263c3e708761192262c10f1a9d130e5488ab48983194c81b44bb985e122427e4445888a3a7223cc1b30c5d11b609584a10b69119e1ae88ee88cb0d8c764445da3f205aa229d56d201a16ca224c4910b61111e3bd931906da112c9964445a2be225a221c6630d821a7a220c6c1097a38a2206c3c11c8e10820ecc1130b5503363aa836d06de0714701407d82260762029c07d00a6033491c440b8efa1782064c0c90ca61c8c205879f1e45102e316862920a21d343a893390f6e440437444078c9e147406444018ef62ba21fdc313061210b46be43f787ee17d44cd43f787ee17e43028b7487ef26342f5898e87eb18e42d842d385a6286c67543db87fa0fe409d43d18cd23d221e7c5e101ee4eda1e6c2e504a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x337e37b843526f9337637a8e5699b70d8c665c2c91995336612882ec88fb1c44375847d03dd257621d895c992f474464b8ee099af195c1444cd58e221bac10e81ef1eaa1d3c3a585750845334e332885d10be230441988db0d0a4ae429686d4998f236c66344798a1211e2668c8d522e1333e1649314934706d42c189a2999b0d7c17e4ccb8a16160c0da8ec30c352256264875d0c7622523e7c7cf23a1332637a939e998f511c36349a3934645c2660c7790ca21eca44ac42f112932de4e187ae996b073486d447d88fa1f62658c8bd11aa509a655c6ef102d329e2c48b78994b266c2d94ca1919e464264fd3890fb524d61648934993b4b543834c97a7221142647c0bf046908be060822e8cab19545134c8186c2508a0dcc1b90d8e073263ac1330fd930be099892e9813096c18c4c07aaca12c25e8cc9d1b29058e0b181ac923f10d448f40e3857a038c15c4bbf857a0ae402180e381c601ea5d6d489275507863a881e097570a4c0144b8b859e0e6206ec0dd01512e260458d0e906b499c41a4865a4ce2192416d26710592e1e93392be8b2f499c2cb4083a4ce020a42ad26710a9052693381489057499c4154811a4ce20422b6d2670ad91fa693387e88fcf499c3f34705a4ce1c123f5d2670fd5153e933854e819b499c0664407a4ce101a4a3d267128d26fe93389be8177499c05d431fa4ce0c7a0d5d267035508ee933823a8533499c14c40fda4ce03f25bdd26725312de693393ba851f499c1474b75a4ce54ea0ddd26703752cfe9338f1a966f499c887406da4ce01b2596d2671f852ca693394d4964f499c97c4b21a4ce51e2584d2671ed12bee9339320914b499c4524af9a4ce548a577d2671bc12b8693392ce95bf499c9ea4ac9a4ce531a561d2672a292ad6933952c9537499ca9a4a91a4ce3fb2544d2672981077e93381de8d4f499c3534a73a4ce513a354d2670d5129c6933948684d7499c1354a6da4ce517a535d26728d1294693394649493499c9864a45a4ce4eca51ed267278d28ae9338fa09437499c8d54a19a4ce3dfa503d267227127e693392d693cf499c78c49e5a4ce42224f1d26720f5270e9339014933b499c7ca4029a4ce00a24cdd2671c95265e38882dd0fb21eba4cac67727dd264e98c898faac20f5a4c6c36d0896430a4c1c3670806534a28ccecf1385082e874915a8193499c28c820b12ea0b5c2bb80c892eb1bd438885190416083ca83874b12e30cd40f7496f8e223d543d7874d0e961dec31591010d91257e0d990f292bb0b2412e494f877a058249ec731213d24b67638906921f243c42e841492471d3c3a9836910f307bc75286c88f17096c0898ecb112e226c461884b07020e0c39e878a8c97499c3a1874503de1b243259312848b39643a1835710f246b41228923124f0bbc6be83350f61248e9338e5906ae46b43a2864b05ae3dba48fc6fd01420c4248bc29b075111f619a950708fa3b8a3ecd0270fb21b2248ac905116d243e1b1876711bd2436332850b0b021234417935f2326225c2079346920f241c59687b91649242e93386eb0e2222dc79186e1202a1d2c0f749078f7a1eec5c24905a4ce1dec3ed90150f5d23fe011941888fb1d3423e8623205523e63b486630e8123ae3dd89e291d312ac8ef85b68c5b18b420f90868c5b1bbc28c87ad0dc9015685e92cd0ea218d428c80552ae618b2472cb7b14262e1a471c44b145523863ab88d3a4ce3eb2459c11911a1053e0a788b291a3499c5d648cfa4ce099498686770b2d22ee11a85148aeb15d437047d98cee54922f9c5f30fb122de3759500916b04b486f48b3a4ce4b1c85d82d9010522c639091ce845712541fa41eb845607ac09b8fcb027522be933812f28d522a637a881680ff04cc03f87552a5d2256875801e910b18fc3d248818c66436243ec42f248d21ee099886890f310d405088778dfa0c4a43ac133086654bc3aa839490e7042c6a240b58dee02d241ac75501060b9421340d7917a231c42c88351096035a1bdc48901160dea2b2c5650f5d21c637086e7066e55d2437c3350e1521b637c84a50c7249aa083c10727e521ae0e1843690d318ec2dc4867821e3512432c75d01f616b42b648638ef20ecc2f0485787fa430a42ac779139e1ccc7ca87ae90a70d844218f3f11de095c3308d24907b112c0f7483ba5ea0c2a046c1d3011920e63ae8b7d18f520de0f9801f0399188e311856308f920be2858a18905b392c2db4149a63e2a22081c149020520ae38285b48213072408445998b062cfa2cbc757010716642cb8028810302040418dfa905312f42f48e228a8f151c84243a780c215948514349956e0f1458c431ba08e1ed20f4c3a706920c6c0f4883a904f1bc433c82db0dc510a621682dd1f3105360a68428904b394c77683d49047070c40fc5990211107620e9220903b2b7c57c84bd15dd205e3ae8fde9027030c363480f9c5e37d43678e2a8fdf1fbc737480d87960f02405c5910bbd202670f8e131bb120060008d5705ea3562069cd530001019601780d302f601923f9c43104da0e6a2f9c5bb27722e142f989968fd71bec3f5949d23551fb61fc91028fd31d542c6858f261a01fa3efc48d146e06623ecd3b9134e2dfc3048bc68fa7160c0da837680c71e8403147cfa0ea195a109c7a104251dce39b86631de51cde3608663185d) (ReplayFast.packedGroup 6 0xc2a361c11314950ef649683bd0d8620624a8d5b70541036e06d830e928f0d8c1648ebc91d738ac86f43bd877a24b2428c4031d99205e37e88168feb469c2858d328e3309d410346bd8eba329a2a9d1f9057515362c486390456136638290cc8793142c164808b1a390ef6ac58d6c87731ee45af439d821e0002190d34514ea0fa4546426796f61ad2077c71909b21ada002cd530eb61dec00280ef0cd61bb435e9457095629443ab90b5133503be077820d9e022eca077c0051aa603bc13886fb120a13241ab87f4829b126453640ef9aa6001474682671e0a1dec3ad87830de6562ca55890528ae42d47478a510052266c38e88510eae29b40a6868915220394077414d8de6106478090b505d21dec4fd814d041a16cc3d18ea70cae1ecc1de8108841b16bc07c918d1f1610da0a6c63321be03e4aa840f388960532002c9151aa600141fc82751dde1e841e440cbaac22b42040c43501fd00166a98efd04ce254413b82711e0a1e0c081877b0eb61bcc780890521361c7418f80050f5a2a444df80cb0af213844b6894721ca039404083b5207e03be65e89068103386c7008e111bd6367c6948553040a016407940059e022ecc6a9877b04ce254413b8efd04e23c0484d86f3120a1c7418f9495000a0a9404090e50f66278c1598f050f06040c27080ef03e65584078cc99244d03be782878302061dec6a9875b1d2a0ee40ae8cf7207e32f447540818eb6449477380fa800b1dec7828783020602046a9831f0de6241438e8f0104ee09c43ad839d1e322ecc270897d039e25b46f58e0d1ab6385c708832101e215346c4956107a635cc54882a701de083406580051e2925b64b18f1b0d8625b44c3497d8f06040c11980ab12fa3c6c6ad8e83127e0ac468f4f1ba972258a78cd12501f603dca544f17aaba03640fe4ecfa6ce0aea74ac783020608cc64c897c92a3354c37989050e3a254454889bf01ca0eea4a8cd530de624144ac89509d0315e481149598af22a42309c2130c2525466a986f31a4a0f243bd8753120a42d44fd8f050f06099c0818efd0eb60c7c9d486ad1d36010c024815d07ba254415483fb1d1125466a986f31a4a0f243a989051e021dec1ee82a90612345c5648c9912b21b0c4a843c9920a4f7c548431f9e0239ca133c3fd1aa60f24740827704ce1dec379831f1d9e054c70183d69d033c5c6a943c99aa60ff43bd86f3120a3c5c13b83c91612054c43e94a9054e251c0d743c99e2e09dc37989050e3a42d41fe877b0eb6446c74a8e81166e0f2478c4e9586e23a5278cc71d152226fca5043c9854e0f247b581ae9e2f1bcc482871d1e020ff4789d3df144d3c46a818fa51e1f1c8c2904f0d81f604e2023c047009607f2785c2331931241648287329e132a049c243bb85820eec15d4f059e0a3c1e35d8f011aad3c1677e87830f761ee448386c316c12efe328863323810ef61de83cb177d3c0e2ca8e8a9e03113c38f87da894b12949824efdab16354a77cc65120d13a3613a859d1d193bde4cd85b09d43127c03c8fd30cda16347504ef594a200a40a98117037d3bce3d081de9de319849974eef84ea40d2746ce8d0f4240d2775c27704ce00a2774c66d0cde34ea773c7530e962c2407b83dc9dcb0edc1e481ac8feb52743fa86929db71d6c3359460972f17f42f58b969da728e40458b3299ef558467b4ecf94362c243454ec3893e4b4a010c021169a17ac5a04e9582a60f6415380fb03593a3e6a986f3216a1e0c4c893b928ae52ac4cd8e8b00513a3685a83f906ca09d4734868d072e19b469d94ca9d171e04a5d40c393b2030a310c621061d3a26174832b017e4ffa742c4ab161125f64be86c30f76261a4bec7bb12f93a0e65c8d5b02f6367a20cc4a521e21062740c029161239fe24b911a9cef19bc3824e758cda1fba739c5770ade289a735c0c10469399e33386149cc73aac07d496d87e60fbc4b64d539aa6288272bc6d10dfe1f6a48ac7111229354e35f8d5310331ee440c4e4f9d565182725c9bf0575349e86f8d2713a1390e2488a6c9c7f2d842f88b508ac74a742b18e2a9c67541c3724e2f910255ac94e4e2b8b1618cc714c70701f218ba6e1cdc307b1388e4cd87569c3f519c83393229c07113c5d94dfb8eba162c3ab4df58d6a1adc3a886750ce634ec6fa407180e212842834df589fe16d26f6cf29160d2ece2b88d56915722ac5d94de9889e289a6f1c2d9061537863d087329bb301141894dc9aac24a9a6e1c365077a057407b8394945735bc5154d958ea219cc2d98d3b826a34ea24ac6391b2a16cc2d884950e09365631c858d13361c1425385b8931f0db495a898f1e65361e35b86b50ace535a6bfc7510b9e1aca6b7d57f0b65354e6a9892d1adb1b145104d698f3e1cca4b4c7e50575259e4b489670bf22a924b4c5eb0c0a25a26acc71909a21ada26dc29b0efe1c5c8e88ee1089e1ad435b86730ace136c6abc579144d2f662c58bd885a3156c1684d539dc2113c2bc8181144d350e07c81ca9a7704840144d2789221c1243ec371296d207e225887c837f06fc40f4bd98eba2f647ee4ca18ef6112c65084468e4f2dec2cb418189a21c9c0c04ab395662d7a67bc0f7150133b607b83d88d1f1a3c5744ceb8526099415e418584e60612559c3ef15652de62c98b7899cb03e409c4ce38fd216ca670c51f0dc1)) (q (ReplayFast.packedGroup 6 0x120c59984851c464e1411983e32696379451c825901164a846888cf3042a085c0af80ed1dfd388e31d887b1bbe2a2a1dec357077937962b98e8c897f199c38084bf0d3d0a1633387030509250e18583131c8e552a247c783091e250a6efc8fd108623ec9a189fc9b2b431c7749268805710c48d9823b015e1d4c01548b386ce22ca6bfc6691ce933ae1fc8cea87670ecc90b4cbf848632fa1f1c3e3230534f6018926e8aab00942aa4b758cda39fa437c41b10dd1c261e387088dbb163436e42878f022dd2066c3710199016602c82868533006414c4cbf8032457253bc6f11a790c9e1938dde926303a4498497994ee546a135c26b12f128a65a3921d13112426aa38bac9107247c9d1944c90ab027440dc7830812189c00a8e1c8fd3013480947d58cca15fca769402813b564c04e40998dfa0264973477d89021d3435c45639c56148c0a085628e5b3dd425ac04d0969102e3bb8e22813b027413a9212813b102c04e42678e2e099a205c36507f21dfc14d83d90e2e474478086b7197e159c7408d86813b102c201809d06ce22cca258673003600940138eb6813b102c201809c8a5f1d542c7858d14920e5a234c6390b6e1b7423445118fd21b742ee44699e2a120c9438396813b1c5c3bb91d10a5e144478f8d8680a30274028440b8e5a11a400f840b0f06474432087b90f764e149a89227169a45cc569440b8e5a11a421583670ebe1df43c184690816007c119871723a2273c6bf8fd122a2522411b92272a223262205c01f0206102c4c844698d2a005442a87170eee474478f8c970a5e3b2435b86530c1e361c6f28dff099a38f42b987d50a4613fc40d8e391c5a220c234890890ab1e0c78f81028e5b1cb400a816110aa1ee43dd9227169a2b4c0a38d7890ab1ddc3af93b9145221541b3939f235e1d5c3cf8d9490ab1ddc64b852f0a22130431989d1137e3c744b4472d8b121df43af87171fa23c7c2158367003e454442a840b115208dc0e3879f0e593c7e38b8ee10a5e114435b939f017e134c37a8ff09c472dec7114f1d84ca09cc1c78ca49e3710cca1d4ce38266338a146c3670ebe401c146827300153c663d693889e2b0da469d818d14d53b2675182ed05d619d4773473f828e1cfc7644f05889a289a75bc42b06ce39f474c875f0eee165c0e345998b322cf2083c4d30efa16241e790ce81f71e7c3ab80fb020d244614a8eb6892724442494efd8c764252779c40319253b9e3bb95a29d9f0d8cace4ebd84ea347c201839707260464779495f8c6e257a2decb7b1bf50ebe2de83ae9167100c21588b3125d3ade16c82549d2b41b489545eb8bfa17ac5554e8f81be188270dc49f29c1027e24d86390dfa3b7c05990ef0b1a163c04f93308d5f127c4fd44498a5a44621fdc3bd2b12391c19d8309054200648a64071933601c409b8029092220b2038c5b308921c12031c3570dee20ecac48063052a1abc1fd80a520da01c420482c0877b5624723830a813710d404d81fe802b0ef42bc83bd0ae2386c00a4e8d86ae1bdc2188e8d236d20ee41d95889d1b391c1368ece9cbb006413194e49c371bdc4f38a910e65385eadb8a269beb08dc8a84d399a720afa67ec08b036a33f200ac3bd002a37b637985712b6e355a6b9d11b0ea217926b6ca9120c1356e3338d598a16278a00ac0150d7d354e32882889a6715c44df48aba71a22aa35fc7bb0f72288435f8b6090331d8c40c4d1f8ea60da41b58a1b22352b5e2c09176951f4d649bf8506875b100c1d64a7794ee0f941f48a8e94ef2b5c1f78a769a3b070c75b482386ea208a20ec41d199f05041ca4ca7826610cc43a8b8b872a2c4e250849114d52bc63be84d30b120f3c86645dd92f209cc13285dc95b31644a1e92ee802b00541de8005003e33243bb939f0e2e3b8429785110f3e10e46ac86b70d6a0f7c4df84d3099a397464b82bb2a52155412b81b314921e0c3dd87b91bda4d2a56ac0251597164c9db49d58eaa0dac9db49798866410c1cd812f14d5177621988af14d60e52078c7bb0041005600a83bd000a4e7c3d085dd080603c43bb8789939e2eca078c005077a1c5c2bc8235273e1bd43cf87770f0614bc35a86b70ea219cc26993591cba37d464b81611c52040c07845dd8af21ddc2888367139e39f44978a271d32130411b45119dc21c5c3bb852f08a21ad435b832f0ce6134c72e82be891f0fac1f989d488d715fc8c7440b8efa134c9b88e972912102c83185dc875b01e4096823503610c5e1b3842b1cfa426c21042ff962617e44bc40f586d22e2a00ad58b269a4e143c48cc90d2a0ef43c18acb0ece0f941af939f1dc21e7c21c8a290f761ee4510934f166628e412d94110cca022c2888a531cda2104235848f1062213495c82ff075a0ebc163831701ea0052565c00514eb1eec7a94a29a3a246642c4858b09a2195a3c4c78912731e0c9a84789a69a4e1466483bd000a1e0c3c483e52a8a21044268777273e1c5c77091d10f3e15e421c83ad0506356435a86b7137e289c3a8867509a64d64ac4844d0502195c00b87068f1333240028a290f12044c3dd8ad915aa24e45654a298f7228a2525c7511c51278e1b18cce92fb09d43548d250ea64cfa4b6c4310dee46dc13683571c8e0c4c15d82b9080647e240cc7650ece2bc21cec08b0739106637c84188ff31bdc3fc46218c42) (q (ReplayFast.packedGroup 6 0x42c37b876700e200a42d78d690a0e1bfc25c84cd1c7e199c34f88cb108653ac398481b802a1e0c3dc8a212696372c51c4485804e0d5c3f386f7085a378a224c037021601fc3b380150f2223f445f88430e62199434084e502ca005403c8cc504722a3c2428d371c720bc42244731a3022a3232cc5f5154102e6449857f1d3a3bc4477407f8ece01fc05c87b907be00dc00a878316822d34108857f024a10cc1ca839b013a1c641ae825716c22d7c3338658817301fc0108767002a1e4447e873101721ee45a08b4d0afe206c00f8b07068e199cac58b6090372d343b3879111fa224c592891b29362cca05cc73100fe00843dc8b41169a15fc00a87670f2223f444988fb1d3a3514241810b2b16446c5b0866113fa0d1c5458b07003e02be13d80b902ce1d4c1b48a1b015d1cc603f87b9002a1d9c010879111fa235c45f8b41169a2d7c49e857f0cca471c8bf8b33068e120c12b8b071106007a288ca8521f22a1a12ccb310e622cf204fc069151901fe01b8015024e01fc72090a910d23b0c2be84830ece1ee451088950cca2c1c1b195b280ff18ec01b8127002a1e0c03f83df0f720844219887504b20e5476687f30a22436c2418b5f06ba2c1c51c81b3238e0b2485088bc80ff005401b8767013e01fc00a87b9169a2c943b38791120221fc31d918d2b1610cc5b08a8b0cce377c27dc48309f50b162c5947b253901fe00a87670f2223f446b8843117e00dc04f87b9164a2d7c33291c722fe29a42418257166601fc4418866813f1e0c04f88fd0f221ee41ef8ca70421027e96984831b8e22fc45391c7283e3b0c59a8b5f169e462c5ac4037813e0b1401b860b0f76027c5b147c78f762b4a04fc7bb0f8e027c1f580368f8f1eec04f80370f1318143058b40813f027c91342c7802a28e45928b4d058e404431d8633166627ac5ab808b0a1653cc35d92a1267a34d204fc7bb006e183449685f90c161d7404f8015169a1de435d858920222ccc2878b570a4a142c3c48a39160e33641648dfc8f131de43c4409f813e489a1f1c94b0be2252204fc0370c0a1e0c9a887bb006e182c30685f9013e0f8c5a68b252022189e37b939f1d19027e91380370c0a1e0c9a880370c1618342fc87830812189c1f187bb002a2d34592809f1666143c35d8b570a4a142c70c47398c76338a1f1c7bb006e0f8c26483eb930217f44c243e3806e181430584c916810b1e5a68fa716490b163dd898884d70df439c879084b321d424c826a842f039c91342158262047c584414f8dee02fc1ac870b061503b6421835f284901a65438a8300d22a1201bc03714e901667559352806f00dc981403b9cc604e201bc7bb04b2206c0a7827513f6120c01b80150ece1e0c9a89385244e043c1f587c70b5500de04e83e304ea349437990b513f600eca5587b91b2a02ac357866d0de6005435d83b3270208cc9c292271d1228e4599808b161234ec68c8d111a4234d469880ed000200dc10b8215058a0b1c02c43e387c625b212cc14f0de625f440d414f9442053c00a87bb0ece09643c8893d11fa22fc489892d0f7221ee2b98b3290e71eec3dc8b3290cf2a2ca088a38829f053c49c4855a2b643a477c46a986ae1bdc96894e8829f206c3dd814e8b931de43af83671be9053e12c814f013a1d9c01d80150b921aa451080150ece1e4447e885b117e1ee44969385147229a45998639115221542158b57128e2c1a42ac779177e522487946a9802a1d9c3c888fd117e21ec24191c7144117263c888fd117e288477e9011238e120c86781350156121669b87b91da64e120a7c09d007610c4136848507be534c3f98135050a053a242c767144200543c888fd117e00ec04e91c7090621ec4b690111d190a163a789d5099629aa0a7c3570dee250a01dc285297e0a143548485029e005404e8819050a17243c888fb113a23f4449803b173e1eec13a809d237e2db44c48cff10ce12f44f78b2b0866347c43983988d531eec5a9414f890a027440c82850b9200ec0a78b9f0f7600542e4879111fa224c5b6898916a62da433188670afe27bc1a3801f161517261f483eb1311053e242826d013a2064142803b002a1e443dd88fb113a23f44498819168e46fc5b6898916a62da433188670afe27bc1a385c916161904005814f02163b2c5ad4485850a00eca5f84c30c4e00543b3835f0f2223f43dd8a28850b1eec142430584ea0c12196c32d05410a163dc8ad304b200543c18485013a0a12242c7b9169a00549d8879111f600ec3c1848526a223f44498e9d09061fac35492268fd71bcc73446a996ce23ec47e889310ce15fc1a386a90faa2882354c4330856277a242c0150f061024354857f090a261c4ff89608d5310242428980897f4cfc3544485828e05846ba43e38ff202e43f5403b802a1eec01d91bf02c235e201dc7b90f7600ec569825987d6489a01dc7b90f762b4c01d801510aa20643c888fd10861ee43dd878304b21bcca2b84df120e2d349fa8b60850b102470e42598f721eec24f86f30d5e39a412b9395151500ee3dc87bb15a6005442a88190f2200ec47d889d11fa22fc3dc87bb0f06241c5108985169a2d848e38a69028e12f42418b330b9615f41fa403b90321e4448088cd11fa210c45f87b90f7620643c18a21130a2d3448e891916c245fc33291c7028e12fc142803b0ae6) (ReplayFast.packedGroup 6 0x14443dc938526a24d2c5108b5702260d7c8c086650b023f5a163c199002a0084015807f000e1bd43c18511270a4d449a58a211fa2044c8c083570dfe53a44234199804200ac04fc007115101fe3bc8245139e39ca015c7bb002a00dc010807f0056027c3b3878303321ff44dc93d70f722d04599808b058e0ef40768d6a877b199463b848d117a2314464888d0a66142c5ab915b1fa2396c25c86ff0d3e2d82163c78d1666022c54585992a8a562c423884116c2222c33389fd0b3e14d20ccc02b013e005401b80210f7227ac51c8b330116143c35d8b570a4a142c0cc812d219e469c69a4199806e008401580150f721de42c4875d0b76166416384e5033219bc1248d248333562c2c48199219e1264255886302aa00a20ccc6f328ae1c1204fc7bb00fe00ac00f803700423b443b380150f0626e43dc8b4116662c1c1b182c9013e066438c8d6a833312347a7802f0dfe16047e88b56813f00ac00f8015006e01fc0108ed10f722c1c5998b410f0626e43b385990d765254ac5951d16c22d5c33385811ab100ae3dd809f004201fc01b802b0f06018e03193d6805700dc096802b21be433c24180150f722ccc5af8b57015f1994340850b2371027e3dd807f0f1a027c05787b90ff22d7a057c09f0042001c00a878326961bdc1af91a504ae0d5c9cf830b1d2a0c4a04fc7bb006e027c09280211da201fc00a878327ae02bc6b587b926a22ccc3bc80b5091a18dc9d08b56813f1eec03f803700423b44003878326961bdc9cf809f06be1bdc3c193d70332008400380151ad6469412b83bc83331e0c10885fd125501fe3dd807e813f1bec13883bd033101fe01b807f01da105403f8021002a1e0c3dc934b1666084435d809f292a143c5ab850b1c71105603f80370e3200dc0108ed100fe1d9c00a87830f724d2c9a882112b161aec3c88b61292a23ec33389fd2a3a1052234c6fb0eb6486a20ac58116ad081e4f3959b144d066613883ac80ff008401b846900fe28843b380150f06199410387b9270a28e459986bb011610549a881990fbe24f452e88bd02160f7c2c088d5125e2d5c583917b1fa110565998589025a143c2da8b570a4a1fd2103c0150f06007c768820722fe1ee49a888bd14722ccc58393cd10b20d8c1648b5712be1052103c257040d01fe2348037002a1e0c3dc8a21166619942f593510fbe042c03f45eb825a01fa234c01508d216663c187b914424d2c51c82111b9514463c184fb8f720842234c021000e1d9c00a87830f72288410887910d522402010c7bb0041112620190d4805704b401543fb8e9e35f443787b087632e442f88b8e875b1bcc04d93a8873f17ac55285f1154d0966093842d10ce1c12051cb4b0b3100be33295b2804300dc0178021014603b400a87830f72288449693510cb22d32051c02f006e028c076cab504ea02ee3a98d248147028c1ef8037005e3b3409680211c821d9c00a892d0f7228845a68b070cca02743f9836316c228e425e82c90176227c46586a307460e7c2e585cd0822160c320885f198e2d5a05dc12d117e03b4534857d08d22cca051c021005e00dc00a80bb0145059e241823a81771d9c7208791120223343c187b9120e2d34ac58b610cce12f4351869f080635c4709402b817609ec01581671b8a12ac53540a3802a1d9c0108e410f2223f445f878301462884496891326a1028e00a8767004239043c888fd117e00bc01b812d0f72288449680ed238e29a42be848325162cca03fc4030fe50086017807f006e008475e8037002a1e0c3dc878d14422d3405193510afe297443d40a38af20eb2031c0790145008601780371d7a00bc03f8767002a1e0c3dc8a21169a1994031802126a21e442bf88fd11f60d1c3ea842b160d018e3328767006e04b445a80b316ae2ccc2c1850b0c4e28e44f1806281db19943b3834700c72144583402f8f0601ac017807f002a1d9c720879111fa210c3c1806301734d449c295452695018e03180150ece39043c8890110fe23f442188fb0f061ee49a5890723022d34ac5810b16c2199c4fe858316ae13ec4404063802a1d9c720879111fa1e0c0318783269600543b38e41017218e43c888fd117e288433291c7090603b205cc79111fa22fc3dc8a21125a29a4599402f8f0600bc035c3e5269500be03f8037002a00bc035876700421e4447e86f30f064d2c42180210ece1e0c1af9351017255144f4409f802a1d9c3c888fd10861e0c9c2954526a101ae8de8ea0805f15cc017406380c64d2c3b3835f077222fc3c18665238e23bc2d0935080c7224c9208511151500be03f8767006e005440d8063005e00843c888fd1126027c3b3835f077200843c888fd0cca0964477857f0f722d02017d0df0dee0bc427281650f0601e41ab802f10ea220c1af806b028650fc735865723a24694399825707f501ae3b3878306be01ac42783b1050656241a6c257234901ae33288bf11de471c034c57d234500be6ae8cc51c1600bc03580d50fa220fc1a640638ece0054085806300421e4447e884311261cc48c0806880c7018c2244883951617c4543487596be17c45a7486786e60b6441dc237084d018e01b812b023601fc40d878306ae20ec3d1842d1bc2018c131807080c715e41ab86f700c60fea41dc357006e01e4095811b0dee01fc00a878310ce098c242883a90cf)))) (q (q (ReplayFast.packedGroup 6 0x1ede31987b68d7f0fe4010840307be1e0c3af82170dd64e7c35f893d08fb1c443bc870d08f92056388847d88fa1eba35fc3f900421e0c10b84030ae626447978815004225d4375939f07be1eec28d881901461ee435f8ad316c21e441b18663247d146e35d8b24842f10ac66a844d0a3639f44978bb30a2a3b3444a890f23a608cc10b45158856335422686eb1cfa2ecc496892f0ebe43ac739939f06ce1454a2585dd132a35c45904515925a1bac31f8ed90e1a35c459089490a292c8625691d30b3d146e2158b2b00161bac3888b21236604d446987310dc20b9428d8d3a96570abc45b4b218dd62c84388811d025e234c39886e105ca22bc28dc51b164b26fc45b4b2188561d7c8758cd5089a39cc375939f0c7e1c3420183df127b1eec40c81031e5e4d443dc86bf127a2cca359c6770eee1c8482286b2906b1a840e088350ead2c2e15283a88447088c10c8a0c8437086c553822314192b3e08789c8959732647028da708c6262a129c83b04a62ad22ead0e90d8e520c2ea9104956b08dc74b4aa79316086c4f8433193160cc45204aa5971a2dcc2858b8095432c6c4d98aff08ca2f22488c67512212a3e0878a54879b0f344574a8d892234ea1e6c67107992a0e8748fdb0dc10b4e169816919110f3614a83cc94eb3fcc2cf4a6b93662ee45ea8b1b14223b145b54331866232cc17c8bd094d326cc245899e9287250c4a64a5d8b6643343a693ec946f08d46494a018bd2280244fd0e9113e009c449494985622522514c2751a4a1d4c1cb4a1b872e0da419649ff8ebe2cdc1cb4453825a433422981ac93e704d477b45b78a5e16da4f7c275255d27a658d82c914c5278e978954f1c5d268e4d18b0e93ab411473d93ea8317289c4df8077058105c60b88da102e635d20bcc17102f2062c6b348ef995223bc6cc47d195b6262c52087d116a926e603b835b1a71268e59d8ae7149a39245d4469f8cc61a7c87b8682893b2ef424e8b10912719dc449477d8ce61df24c4c57b1ed6261e03a81b093032e0c4f98c6492fb147c240496d836a425a4a5d2db0615121e4a5848717712586139913e865b0b0419682bc92bf1d2c449494f929650548968be4890f121c2458ba4929712242458b94929301d49ff46478c8e057a313c62b0c4e18c210dc21b04322d920b8cd7902e238724a3c3570dee4da24a1c9b1043e262a487c6471f51240645389f691f7008444548ef89d6366a453cb0f15ce2e6c1d28b3a913f137477d90e9018e38ca449c6eb0c9f193c370488b936e25344d389a912f626cc4cc89a312b5220e01284cb159521fe28f8e2a8e471de4391922a8db31d7c3288fd101064c8c28f86d914d64d4a43dd1d525821b4243ac4910996141a0b8c1711b5d219e82285e090bf0094781485396121d5a428ce91276e00949f0484fa75e0094293459f997a491465d859e8fc7382c6c68dff1c4a35743f18d369037326c64881d71905074e6458c8509d633e4000881b03a6350241fcdbd16f200a240dcd4909d6352a3fec02509651fd62d8879f0d21092e045824a866333c41988d0e8fd32c2469246a98d5213823eac52527b640da3e8c14705a517ce73c9137217d16662cc85f28aa729ac2a94599a772166234bc6970d321a6c70a46979bae1a5c6ed4789895a29c481647718dd618f43704767929e3722398c8d30dc505be6d78cc502de35e238cc04d1e191aa62b390368cb30134259463d8a72528a2feced50bf9189e29c92ca81ab03547db45fda99206b2130c025003604e2056c0ad04c117de3af83670b2d17ae1b2877f1b8517268d8917e8b3f491466145998b3218242f789a68b3326c42fb8bc68aa734ec1ca4529828e2bfa233c4671c1d14462458a37239112761648a5488cf32e42758e1084f7485413d87e9073510563b884050f29082e105951c87d72c2452891cc8373163c0dc43bd804a07121dcc58b058a11c4317433ba21a2dec59041ab8dee06aa11dc7630eca2d420d5c3570536154c18941998ef60a6c8e887171b0d059e599848d1681053e3c483ea817b44bc16340b9829e0294326406b86761ec2031c113070500de1f78ace8043008453a402b89161112010d3030f76008401b80ed00d5008605e8063006e0084015806b01721d7c0b383b903561efc0cc41ab8dea06aa0ccc7830cca1ee49c2935114722c1c5ab8363059206620d5c9390f724e145108a39160e19941b182c90f4a18d45ab81998b0206d4487416780d602f40318037004200ac37a842b0ebe1e9431a842b080622cc49785930b9102f60358cdd0055018e01b8021005601ac05c8015000e018c13d80bd0252046411d849714d60e4c1ef849d0ece1e0c9eb879111fa224c0b38938817b09ec37e8399017a1d4c9f34167821604a408c81670b5502f613d839903561d4c97240b7a0ba333a031c037004200ac035806307be260ca6991b706d20fea031c0b9000e1d9c00a87830f724d4451080b716ae1604031879111fa19942339402817318e4294407f8b120fd2035c02b004200540cc80bd00d615cc3c193d709f61d9c3c1879111fa210c05c406b804200ac0cc80bd00fe1e0c2b9801f27ae0b1c0358767002a1e0c3c888fd0f724d449a58b57160e160442942c78ef2354a0ccc07f002a166203fc02b0042001c03f863d0ff101fe0cc8021005601fc3b38783058e) (ReplayFast.packedGroup 6 0x25f693c8d24873b29044f88b3b073a2d22294c5291791131e4ee8a05098e27824bac00b10462922454d5bd16dd227e9cc80dd0f8a02a405582bb017e0064150487f948227c459d8b5d161a06d40458d0083e302d437b81f1062521e65dc85ff17b5214e43387ee8fa329044f88adb16e22cec5aa8b5d0116051c2858cee84631de43af82311f520dac02c47198f7a26c2372cfeb1eea19ea2e8ce551dda1ec22d6c991193112be68b8d3f0fa10fdea288cd681c7057c07140ad815a262a1d2cb1915fa131c5e34305948228c44ad8a2d13920e9452d423d8dc61b9433b8520846316542e88f3b0f6504e6045821919cd038e0818c98815b25ec21d8972813b00a407e80f70bbd004e0098151004202d438883571ad100d653b8045040100c6378894b0dce1b8c00d8f0e8027004c01889ef013900c600987eb002609d443c83f921961e0c00280ad095e39f41b2877b104a00c408c8497009a2c24a5380288063125c13a83f9219601341b2877b1b2a0c14821875f0e3204e407185ad04ea3654182852b0cfa0fdc6ea8dff047a00c415591f91c1600d469b40319c3a09d46ea867d06f20b046628231006236ba257c013095e1faa2d6c7511d1512be43c877b002609d41fc90cb06ca1d7c0268f750b5a04b475e84ae8b5b21e41b280130ebe1dec7ba827507f2432c02685ad095e1f9469982c08b5b1d7c02681210b5a214a056c9ef002500c669e8031015921e600982750fbf4abc01047a78b5e1e9235fc0d31aa114467ba927487b31e9ca9286e08027004c04e81758dd64e7a009c01302ea1afc9ee417582ea0c7c00943918ebe432c7278a4883970d943af90350f4616c47ba867b052626fc15c41758d7e004c0ba81cb072254ac3db875f1c9e071435d85250f0614449cc83d88a231afc009817503961d7c1c88e4f2a5607143db86bb0a4a1e0c865959707b31ee43dd9385269e2ccc5838a3919fa2d5a0e5c0130ebe1afc1b2839107b2194c149877b104a05d4a9580050a2209cc59e899b0eae3aac0e5868f8f761ee43c19385269e2c1c51c8d8516ad1446009875f0d7e0d941c883d90ca60a4c3bd8175219640d43d189f287b3004c35f817507220d9409690cb0ef6099476a87a3030a20b20bac391002600140ba91c30fda042c0a787830f721eec9a793511e5e2ccc33287de82eb1d7c1c88013088a393c1ec82730d7e4e640e2887902ea04e43c189910d1d05d60ba82a702ae24b4002887f0216144223dc47b0bb521fe76c81a690f30834009414f8f76053a347c2331e1111163c187b90f764d447978b4d02ce11145b046538ef61004755868e8c9f3b640d843d980261afc78083d90adf1aec78945118f0631143c1848fa69e4d442888f2e87b31d7c00983650d7e432c3bd872d20860e441ec82cf0076098400b803f0cf61d5c2cd84c109c6141c2cf892c87b31afc009836521961dec24783d9032a0af2247c0130d7e0d9482190350f420a4c2b793df27fe0aac247456f8ebe0d9486581190ef606144ea872d2869123e2478ed90fb60f2c0d7456184ca34ec33b8a8d0ade0afc2d88d690ac2140c240456f8dd60ac4283872f2ab61b8228dc08312f9145e53885b0891f1cbc160446791a633840144391922a004a10bc71103de1ebc4e188b68057432c3bd81ef0e223c049ee86eb06ca1d7c0c2812d02321cc43278e531dc6541c0138edd0c2e166a009c7830042085c0108711005609cc13286bf0ebe0e54009899b10f222a42b783910ef241849458ee31cc2409a009c6bf0042146c01583950e221bac13982650f06187466e85170ae615bc2bb801304662924259892d113e44c44c887790b2a119c1e781c903a6123a30ec39504ca1d7c43c43958e221d7c1ca839121d614bc36490270e9618743d7452f8dd656dc899439592460e5428ec7a30a5d00ae28d80210dd61c4435f875f1cfa248c1cb904307261e8c015813502421cc44698e530dc2147459085730a2626fc8e982b68a3b1bac38881350242234c37087311cfa21fc28e8d3b05c226fc51380e5056d00ae01087110056418423e829f08a215cc8e992c48057098416780210a5e00ac4af452f92de194c592451b80421afc28d89751d9a04b429789232a420e5228dc51b004125d65a880210d7e1e0c10b889384ca1d7c28f856f10f320544af874b11262c84364456f8e2215bc43c86c90e96195c3d748799d4a195c7aa451f84ca21e487a89751536147c4494a9b84e609945248a9b02321e8c4b786531db23bcc4c4495f902a397c4af4b5180421bac38886bf1cfa2d3c00c8023004e19e439886e11ca60b8430b831b005715cc49687830f721eec9a88f2f169a00ac5b0431baa4a0c6a30bc51d137e185c5134b4f9cfa1bac3888879072e04a408c87311697524445b48798e9e1d4c43c49f3824204d43af80291eea27ca5a3c77b089e0a5c1ea464f91a600a48f3864e93ff1e8c866482d8a5e20b471d8eab13fd2cf6319858b1bf62cf48ed8e28967b37ec4408eab166d032e3bd94012632112c4ca80ca8bfb39f421583650ebe3282229c12d00f2114c3d185fc8d7f0fe401086bf0f06085c487c90f07f21bac388875f166a22a431c838d0b7216cc253874d0b1e266c39881ef05c2114259ac6eb0e2220543a58b318d921b84590c8b7292224f60138e5e921f1bac4dd838d21bd)) (q (ReplayFast.packedGroup 6 0xe744c541b9a6a21ef40dc8a0c814703d41fc80110ef2100c3af85890f6e1aec59a823101460e3c1c38121026a4d4c0e9923d10ce00a40efc9bf049e140c15d41d38b124d4c3bc88528147004c1fc8405080603d400887b70ebe2cd43bc81c90d761624119889f01460994159838526a619ec7ba904510ea24b40ef81d313e1028e1fc840301ea00443af87b7166a101400980a3071a2c4c867438d8f6e3cbc0e486bb113e24b40ef8b6f0d8221fa0efd28d0f6e14940e4823303bd0c9e3de82218d822f720efc22326de4a3c9a787bd0a1628346a68d8081eb004420180f507f21bcc13a8d252b6e27ec3a886f30d7608847d481df10c508866ab8e9a81eb09d469287530ea227ec1fc877908061abc1d983cf04ea028e4ff83988023004421980f5071e051c00880f501460474097801f11a622dc485817d03e30d6c59f40a3802203d41c784330146051e1ab81f08147004407a813302160fe420184050026040c0518637028e03140c8818f15b62dbc5aa8b49161a11041b1876b0cc611aa0c8c50112e5063e9b68b39091a16ac44887bd109a0e920a3c4332319028e202801101ea04cc20181030026042c1fc83df0ebe051c59a80a2828f004407a8387071e1bcc25f40a3814612d44fa85a7112e224444d88c311b6213442c889d0fee268c294818f08b62a840a38363071a11945e68bc122e229620a3c97b163a2c5458b8b1f04421cdc3b581470a161cfc0c883ab064e21ea294cac715fe28b457a91711605063e0c789b30a0325ec1b1838c831f063c2948147179a2f0452c9171162912d65768bb1175e2eec5dc8b11095e271c1b188f88147290456d8b6f16762c340518b5d16e21dac6ad44af95da2ef452a8e49162111065aa9175169103d6008843301ea09b40058399045f0d5c37b91b7116e56dc38540f5802203d431b840308660fe45d68405002608bc1598385037e1ce4837890e845f004407a8637080610cc1fc83990e9e0da478b84c100b6392a07ac011045e03d4595801e81eb100c1178013080a09d412b875f018a03d40818b3507ee108e9b7848d26a10fde947935117464d3a1e0c685225a198c5f2422f880a004c008843307f2100c005839906ba1d3c3a9836906d6057c39c81031a4a031449183f705da08bc1c6c973133226d44d3899f05c71dac331857f232908be64c82b501b212ba0b0cd171a7d03d639c8011802201ae1fc8e8c80b70a841e0806a8023100c3af874102c20e3c1c6838713de004407a8261096a016c74b8ce5007e08667e98a751259016e45b890b21d60ad41ad955b0a0e18f2008c01113de05841c3838d002610143a083f9113e100c3af863321d6086402d928c843318cc2c592cb004e28ac74b405b80260fe420284032a9204e4319858b071e18bc0d9805a827308cc52089f115b62a6c59d405b846643749b782232a92016c69f808b045e042c402401193de05841c3838d071e100c00880f504c22ad472f890a8023100c0b0838f071a0e1c4f783f91076391c0089549002610143a0889f024204d41718ab5004e149c09c928d0fa2088c69f90dd26de016c045821913e508be681867f1a21086604588231a1a343c67385012162170c6854139804e149c49684df1fd604e44ad8999136a26cc4a6808b0d82122469641398fa204e45d289f7174e55a410c86c11acd04e602d8489027228542208a04827308646d28d091ac642c404593bc80b7284453185290271004641d822f0022108c4fc805b05750b8e3af8711116e43ac46982e306b62ecc3b849ef87f20584aa4838d071e004c2028741113e100c3af89ef159e098425a8a8e959f18cc71590eb0ac611c4547c0c5251a4dbc1198a8f148227c456d8a9b96aa2a9c04590ec951f43741118d3f011627ce6888d090cfe340a263c9f5091a16a4448884d098e08648d449ef80260fe42028403113e1d040b0810b1a861d7c59a88fb91f625f418288a7920208cc86e8223011633d494787bd036a2c62411c2190116339c64381771a1d05863a083f9113e1014009840302c210ac1b3800b0ece0acc59588a1114e208c119890f81c64a32453ce990366095c4538999134e267c4d989a9136e15fc24693a4914f040c78548a188560d9c0058e990566100c3b384050026437c94681b3080610141fc8013038e009429387d10466088c453890f13e6022c4ee8a05141a2284504490f97422b9c5cc88a11735229e5168a5914b6228452f4161802610141fc889f080605840818233251a206e1ce936d21ba088c6878d4f01162a3a12ac74b0d9106e60878001060a022c453416180261014201928d07f2100c0b0801307f21014201890f113e06e415990df046625f411190dd193233a464a8629103506e686f8403046610140dc87a307321d542da8b1313dd06e62dc801307f21014487897d21ba100c11992f113de16cc589874d0ba212842d98751133606e412a8a81055a33a464249f38002321c0b48ce693df16643f28c9892fb29044f88adb16762d545868b5d19b62dc23a0c40304ea1bcc4fd95b70e820e348c685af176653623a0c3f904ea349420187530cc24abc44f84050026002c1cc87a312fa27bc4ad8973131626d44d3899f136e25ec3b5857f06c61d0472449efa55e349433786f32b6e0ba41ce81030466088c6a78d0f1b1e364424e82f7159d) (q (ReplayFast.packedGroup 6 0x3d616b80e388a207ba015c0a30022038c07a851f005503d607180a301b2046409480110e221bac449873108ce234c72382e10c2e1b82071c75f01ea028c06c8129023200443af88150e221bac449874b0e6243fc3da83d9004e2d3a06cc0a30022004c3af87f301c603641b2877b168e20940c290cb089209ec45a879704ae1dec5d98225925a08945be9007090e0734148427b802203641b28b471766028c07180d906ca1dec0c280112196099476a87a304f6095c3f98449104a004c3af8225200e1e5c496848705222df41fb427b8892004441640d980221e5c051801104f603620fac423039b0f04462935111323a74ad340d98022028c07180d9039a22d400987f3125a12b42438b7d05b2095ca458df3093a0c144a788bd118a4dbc42c88991d3a07d45aa430593d22f8a16cc0a300220e5c3a784c1131107d6257891b179a07d4579429197c62c6c5318bc917c20b2425e8dee839b09d4224839b0eaa1d3c3a9836b0f421e8c348870708e2148caa7856481b3038c00887f30146004c7608a2901b2073413dc07904a715e445d41cd839a25f425a892d142608c619381c483eb29647248b14839b2e945f18b1b14222bfc5ea8a6319b62f2206cc01301c600443f98ec112fa28a4051845301b224b40e6825703bf4e4c0e283c10d8222f458e8be517ae2e9c6688a64839b004c00887f312fa0e5c1cd835d0f4616dc24181c50d822c745f28a1517962f5c5d38ccb14c907169b7928f269e1ef4285939d14be022c506415d8a3600a2071c01101461fcc4918893072d03665d28b1b14222bfc5ed8bd514c6022c4b640b98dce1b843929132814700443cb80e30ebe028c05c80d906ca1dec0e28261059e08cc0088013251a130429181cd0ca600ec00b803f02ba203407341cd84ea3bbc69287a3149507162b191e71c55038e05c80a301b21dec1b280110ebe432c76a826504ea09cc3d185972a523aac0e240d980221e5c06c80110026038c08181cd04da10c44a341cd8466551cacb810fa51a4dbc09c8d3f21ba088c5c440e381b202e4051858b0ac6048409a86331c56009c28b40d980221e5c00887f30172004c11990df02060364062819110361f14055801701c503660088a28817300443cb80d901721dec051801106ca2d1c3af810f059e098473887570cf609d44fd93df29b215c4513410f8026028c05c815101b2565c3bd801106ca2094119875f024204d4200829313aa34ec4cd91e71eea1204336888b02ba20347018599021e039c52082a70556345a0aec77b02ba0f5a087c2230b32369c6d68d0f0a5a4db206cc01101720d943bd81510466028c009875f219609d432982a70f2e222c0b583cb0fb64f0c3d940b98146004406c80b90f2e042c0098103021e03140ef818f0321043e6a1810b0022004c0e6959712fa0c1445387188173036405180110f2e04d40088013021e07d4136843129a60da405c41f59a86042cacb88fa821f04d409082750fd10366051801103ea1e5c00887f3002625f4514888b01b212d408790dc83eb0044051879700221fcc119801312fa34fc118888b21ba088c9b6808b03ea4e64a458d071a0a0f9c58182c9158d08c6008827503eb0e5c1cd87552a41079602281fe81b30364445897d060a240426384b4839b10c413d41799e2211c47d240a3814600440e6838b0712251c0f2417182f205c20f2c9230145073605180110fe6248a051c0110146534c1ca80a3002214741c940a38022534c3af80a3039a0b3c130895e839b0044a69875f00d6028c090813511a60044a6983930f421c4459841479e1e1b9a07ac77b102903665e489b314d617b45dc40a38022534c1cb80110c3901ae40a852f04a900463af83f9080600443bc80a304da10c406c836700163eac03581f501ea22bc07e886681eb1de416c842708420794226830905520d544f392070caa250206cc0a3045e01ac051826d0862051c1cc406b80d6028e1fc80110ef2100c3af80a308560d9c06c86510b2203d48a89489101503d6008870d01b3028c1b3842b0022100c3af80d901ea007c0cdc253277e0b3c55a40f581460d9c008875f132a1aec290890a81b3028c1b3842b00221d7c005827501b2028c595800a81b3007c74c8059038d028e1fc80110ef2100c3af80a301b20e1c097811d01ea19442c8951d15b24d4c469935881eb0fe407a819b0806101400981cd03bf2dac4c58adb16de2cec5a48b0d16ba2d9424686630ed60d8c2c085ff2325073600883f90d761d7c23e8525014603643bc85d10806066c118838701ea1cb4097838f080a004c0e687510522264491e886703be22ba148c3850f7a4f620e6c6bb08fa1de42e8872d26a64fbc07e9207055a0a445d981cc870b4dbc9479351269e3cbc3de84230a1620bc3328bdd15fa2c646f8840f0ff5073649684dd0b3d036605183f9002202f40cd83f900221de4201875f08fa08c406c838500b229240dcc59310cd01662ca805881b30fe4201875f002211f40cd8231014610cc3bc83990eaa0da41b5805b039a06e406c82bb06a60d6c88f41b9a0de07ca0cdc0a307f2004413a819b023a04bc3f4419b8866066c1cc875306d61a343cf80bd196903d639c80a387f200443bc8403080a004c3af889f01ea028c35d847d058e06e41c782cf0076016c01f8e4a8373074c38c81b903a7) (ReplayFast.packedGroup 6 0x1ddc054802b00e613049cf87510ce61e7c3d09231016e18ba054c011015206648e881810cad02a664b801081470f5436585ea805700ac66e83f9002202a4015843300220fe4051826d024a0e62051c02b086600441fc877708061d7c0518637121204b41cc81bf04ca09cc39340a3802600ac219801107f21ddc20181190206028c07d80c5025a0e6412b8b0b07ee03d4246936c825b0fe40158011024b0a3c03940fb886600443af82751fce19a49fe933f01f6144208cc739005503d656d8b3b16aa2c345ae8b7128662d243b6890c81531d4c039c7771dc21c5c14f86b4805700441fc87770806004c11991d11dc21c5c14f86b50d6e11441d48d870ea219cc26880bf06a6564c2b989d90cae02a46b488eb00e600ac0e94011802203b637a80d9ab6e39ca065c44d1ce502ee2c8935281472ce45a44083968e39ca035d28f15c64d3a01dc5d112e2038a015c1030e322ce411184c521b90046008803b06ce534c015801f005600ec1b3944b0ebe0044a6985dd086639f40658e7d04ea30bc28a403b8022020c0088797002200ec1b28b47176600ac219803b206a099412b801318ea1fb4097806b00220d943bd88250ebe3bbc39691c3006226441128df304160c142ee80fd208a04b201dc01300d600ac00880bb04ae099413a803b0ef2028c35d80bd00b6036449680ed00f226fc15f40ed802202ec00982750146095c035803b005602f406c892d0ef2220c2ee40d99e5e253c08c88bd10b223544d1934f0f7a14a458c8e4914bd028e051803b817609d412b802b0022036487a812506d600ec03c8162807702ec13a8257002601ac01d80bb04ea00ac008825701b243d43aa81250f090366009806b0056004406280d9194e040c0fa40d98056004c2cc87390062073205dc06b005610cc008801307360e4ca2d8f1b021604bc06c80bb050a24b44c8829081b3004c008802b1e3610cc1c9835d0736042ca2d8103017603140c8818f15b62dbc59d8b5505c62d2205dc02b002210cc05d839281473bf4015406b805610cc008875f0dd6486c041892300d6410a041c22f29a500ae008802b1cfa09cc13280a3010609d41b3875f01b24d4c3bc865101da11ec33d40ed8ef209cc13283670ebe233c0e186d881b300443cb80ed002200ac1b394d31cfa09cc13a826504ae24bc215801301ea500474c840d220e339406c844d027201e44dc88ba827312b40188b7d1bba383c6bb81cd07462bfa06cc02b002224bc0768e7d06ce10aca6980f5280209cc74c8ce5062e036405f88bb00f22dda07ac0ed002200ac73e827506ce534c9ee851481db028c008802b1cfa09cc132836708561d7c31985531d8203b43bc91e91df103b6008802b125e3b341b394d31cfa09cc09085fd1f560994051939900261d7c946813901da088c11985990baa367c6d583e70f7a2072076ca8d13a10366a618316814700440158e7d04ca24bc13980a301fa0d9ca69842b156a20ec3af899526a6154c36b8884814700443cb80a30c7e00ac0088e7d04ca0d9ca69892f08562ad413980d9133620ec223840d0ac1039e15383d281b3028c31f8013002200ac1b394d31cfa09d4497842b1d9a08cc94684470c8e474c07340a38ebe00ac1b380111cfa0994a69892f085643ac55a40739c5227640a0862a807700c45be81cd1e5d00c624388e4805700ac01d8151058e004401d94d306d200c41fd91b68063004401d94d30ea610c4136815100561de407a8030807700ac3bc80110ebe1aec23e803b0ca216443df87b3083a4c8c8a3847f0c060a2201dc01100760d945a38bb30056004c3af847d1d8200ec00883650ef201cc05180d90e5a393c797892d090e04640768edd030a055c14980fd10ce00a2076c23313224a341118da6807701cc051802b00261d7c23e8ec101b21aec3bc801101da24b401d8079137e15e45d982bf067235b201dc75f00760b3c139803f065901ce009875f005611f476080a301b23cbc3bc801100e60d945a390cb0722095c2c99045176604b649691b5129e190445e8ebf26de4a3c9a88ad7269d01ce051802b00261d7c23e8ec101b20044076892d00e6324c51b8c8f137101ce3bc875f00e609cc14280591492411456a4073872e286c039828481db3cbc2438119038a1b045f28bbb17ae2e9c9fc8bdc814700440768365168e028c094cbb31259028e07683650056028c096823300263b043af847d251a048406c8f2f0d7614943bc81190396099459b812883971d7c015847d01b203b41b291cd00221aec2c48779039504a6111936f251e4d3c244850b1b4903b600980a3025a3b043af802b08fa042c94681350242036479785890ef2004448080ed125a4edc14284cb14921aec1c987a127be385a076c0ed091208c2051c02b00261d7c23e8ec101b20044051892d1e5e04a412b89ff073504a60ef8a4113e22dbc59d86c106f504669b780eda51e4d3c5b7850b237503663bc801104ea28a43f586f31a4a013423a93df2b6e42d432a809c8147162486685b50f462e2a015c0110f2e028c06c812d00560464094810b0ebe09ec03c825306ca1dec67589d501da1cb42834253814603640858129025a00ac13d80790022094a13dc01316fa09ec49682919e5e123c36088a884f709d437993a88057028c06c8129002200ac0a8826d0862534c378874f1296))))) (q (q (q (ReplayFast.packedGroup 6 0x90433586ed0ef61d6c78082070e2207bc37087af089614fc31180812ae9053e3ef814f02f20f7c0ef800b0f06094c11987c303963494a5589fb0ff209b458491a719ee05c4913425380161abc4b1860d0c0e563c4b541df829e1f7c00581cb0de6094c9578f0103be07243fc93330d1d077e31981de84a7053c35787df04a606420e9ce4107de074a0efc6f30ff210dc971417982f20a440a786af03bd05e60bc814f0fbe002c0e582c7053e162c31990df04aa27446b7828f026d0b1e439814f02f21f7c3c182910d5e064437982c70d220a2c4e8923703924e143dd87b9269e241c5a68b6116ae2c1c25e8d8a858f053c14886af0ff2485c3c191a7270a1ee43dd8907111e022c5a68b61097a34ba114c44b085a2c9c11441918ef61d6c1b6844b26ca1f6c2b586570b163e6c9bd8191095627420bcc7df0ef6053c3ad82410cd612ac24c8a510eae37ec4cd817905ca0b6c40a429185221f7c0a787830d5e094c913860d120d073602281cc85231f7c0a782910016072c3578253052a0a7e43987830f721eec913934f26964e145b08b57021a1d8c333850b10421e4458388fd0896235c72b42958f6e1944409429184823b6c130428f8c660a360e183b8850b1624415427b8afe1f0213ac5830f8108c61e385e484530ff4223414f8ff209d4114800b0f06053c118896707de50ca118c00b045227ec8d39445255e1f7c0e58f0105d208c213ac7df029e0f7c136cf010add053e00582290396053c1364229845209ce10687de84cf1e0ca39422983961e0c133822916fa1ee448387bb169a2d8425e8d711c6d08a61ef86bb0451099e00581cb0f0609cc5be826684e71f7c0ab8d7f1a4909b63c18267a6964e1410f935084531bcc4df822884771d943b1823b07de2ab210ac751042a54ba132c58909323a2c130c4ab09320faa12ac8eb21be2744238856284a7162485b958502ae520c6bf84990fe908c609d8dff1baa34dc6ae82f7127d07ee0fd8880845f16248668d6f02963a2c09b422985824ea40218692844b055c0d69583008647d2111c43508d1087e089916b26521e42105d47d0051081e388950284031bec18941fb8296158a0e9c1d30c0e2a5a0fac8e7203907963d1831283c729dc024820083bf1eec72041d3955617d454c41cd929608a405f82ee83974abc00a41c5812a4cea0dfc581251d06f67ba8124833723fc48141919612165a0c7c6351f91061638b86b480af015c91141618cee1c4418d902682b726a4285899882a324b481e859e8283393499585de827341b40f181a8826b32c48bf413385ba09544cb412f96762dc42858b5c825b480c0ad87b2824b0924825412183f64fca08ec6f7040d0466045850b1475043e128892681f71bdc05f8351066a18842a2830e8147028c17f409987c6182c04c401380262e8207ac7bd16dd03169b08bb8816b087c55340a98bb22c32051c60b0be225da04cc5f9140501ce0398af30ed22c02039c76b0eda2f2a02bc0570c1617c44aa405792ae17e452b402b8e221bac81386e10e9600ea009c5e7173100465e285f9135d002e008802b00160fe4298400b80221054039802b06ce00443af80571d52026400980a304da2444457800a81471d7c008802b06ce01cc02b8ea90132004c051800b079a007a051c02b0bba0d9c215801114922c2c9e740998ebe0044015836700e6015c754842b0ca202642139323252a4514a93409980e6015c3af802b06ce16449a98651291239ba009c75f002200ac1b3807300ae3aa421580131f5620ec051826d12220b5469d80a91cde195404c863f016902de5da848d174102a64888ea90eee079457d40a380560d9c215875f002201cc3bb819b0ce21c843ab935d0b9e22c2009c75f002200ac1b3807300ae3aa43bb842b002624bc00582b3055e0a94132826d04ea09cc5248b0b1d3220fc2ca9489014608cc7378f190d6e134c146892d132216b45348aca814700ac497801100160abc38b8d69219901ce008877700560d9c215875f0806260c459944b12c224bc01386730d6617dc55a405780221ddc015836708561d7c0398057051e04bc05188350b2e0994488801e81471d7c01580110eee0d9c0398057051e1d5c08e81330b36564c051801f0055028e015836700221d7c35940578022564c03980110eee028c02b82cf00560d9c21580b704e602a46728e96816f004c008877700e6028c02b9547020608cc167802b06ce10ac0548e9719ca011401f89ab098226fc1748161066102a600980110eee01cc0518057020608cc1679547005619c439085f7041e0114087405780560d9c0088057024216f2051c07300221ddc015836708561d7c0518261059e39c43ab86712b262ad2051c07300221ddc01583670ebe048409a840b052a099a039c0110eee00ac1b3842b0ebe24bc005876704ca09b458582a51d32028c03981bd14922cdc82291e70ef9028e015800b04e6099400885f70ce625d2039c02b0016004c49782b30ece01cc119810319324a32039c02b0856002c1368367125e00445858e991c9a3fdc015800b04da24bc9cc88a0805701cc015801106ca1d7c1fc829b13ae23b40ac86cb11a101ce0088f1f0057004420a802b00221ddc039829b0146061443e8266814700ac039836500220a6c3bb80a280e7004401580a90bba19cc03940a98022) (ReplayFast.packedGroup 6 0x2c09042318dfe110a114c2c91bf104860908573125a05940cc878d0f721eec3c3802d000a1e0c9a5888f16c22d3412d877b0cc612f487d869f117a1bfc42c889d11921f6c3d786a30872112c3208b070b9a171c7a18fc5082106063cf939e82430484005802d000a19f41ef822900f208c47ce87bb0f7211140b388e303021c5c0ba92dd283644d4291880f260508c6114867d07be0c6c22242298cfa0664222412180160e5409041ad824e06c40d685710619048601687830cfa0f7c1148199047608c4090877b125a1eec3dc887326962f645b08b4d0e6e111c5ab8663117a09d45834121824e18ec09081b30c761d743c187bb0f7221cc9a5888f21d622549818b0704c70b24167959e8463066401680dd0c761d743c187bb0f7221cc9a5888f125a43ac44a8b61169a2d8c583877b04b612242e884bd059236ec1d98db884531b2c1c8402d801600b209fc75d0b723b9402e402d84ce00b41ef829b06ae0ae4137828707be00b414d8357057e01e40cc4095852e0d3c15f402d863e0e3c09f867d0dee3b440e7878102ca0bc400283df1e0209b45d98b29129212b41148095005908a64968231072504fe18f83df071e098c06e826f06ae1bdc0ab80070f023c0435d88b7165201d406f85791ed60afc0d3830f027e08a497a4263a16e060c06e826306ae20446b487ad1db20e720c1d0110c72060a1ced45d054e55021c7c39503a624b47808e73071d0e6e21689bb088d0e3e3dd838e82130dc40a9811b02110e561ef80792b4a2eca1c9c39309160e521cbd11d0c9d0e561f78a9c8727122c2448b2e87231e0c9a583ef03a624b41c7c7b910e62d845a6848908aa1cda1c6c44b2569099e3dc825384a6099a172c02306de0a4c57440c99c862be2050c05501920284010835708520912064c00b019100ee3a6875100750b1e64093c8856f0b9435340558f06015400584fa807700ec364405580160152107c2c31b7d015615b8021041e015421680cb03c5015615b802100aa1c44107864b01f60b1c9a687b910320adc01086ef158a1eec5838ad313d62d5c5b08b4d036a198c2c188f31d7222b4320861b0a123c8a07dc007043a43ac07d84508717032c10e420f856e032601086ef273e223c3c1934b0f761ee412d8ad3199a2d8202ac7110192083c3a8874b00aa07ba172c2e515bd0e262b9892c856f002c15b4387804a071a06bc0d722fd0ade3dd82b6862f120c86742b78f0613ec9a6802101ba095c3dc8ad306be1bac17e939f16c107666b7828081bb03740408a20839b001c21b4129839a09fa06ec87300161eec1c3812907be0d9c00287830f1a4d2c9c281d9056e46841ab80dd062e223a15bc7b9169a0d9c002892d033212245b08413245d076678087b9000a1aec51389bf00ea468415b892d05060a6c2448b61245e22f446288c911321b7c0ec84b92b0a2d021c3c00b0f7604a43dc826784ce2a2a1c2c48d0b5104a6094887284e7112c7708e4f038d04a6005836701021e0c094836d0ef6112c139875d0f761ee49b287db0ad60e149a593851dc20e1c32b916900b2071c95943878eba18cc2c58dfb215a54a451c81b30116096ca1488031a4607721c2c36706f7112c3bd81ee825b112c3bd836d20760dec09690ce86f71d74225877b06da162481d87a3193d09ce094836708961dec00280810f061eec3dc93650c823b840f79351269e11143e4865116ad04a63dd837b0eba0d9c3bd934d04e600143dc93030cca2c1c1b09423111e1bdc9cf835716c21d8c09491c72b6622f4463857d1096043c7a2830b02161e8c1c2412986ce3c042448128870b1f042be85b286f71eec9a6827306ce00143c1837b269e1ee43c1938502ce4d448e39185299d09ce3dd836904e50dee3dc8b0684e70d9c21b82730ef60dae3ae86eb13762052139c273160a2a1451a836104b60bf40ba8b4484e70d9c002848d0f7209cc1b58a8b000a044c929888e86d7272c60489bc84e729ec517827313bd05860b086c886cf1e0c00584fb00421bac1b387bb0f722b4c9cf835f16c20bf412d888f06d30d5c45b436780164d3201bc36707ca00da1b3ca8707d229ba198c6eb23110c9e3ae87790b12043a18dc29b00f20af218bc25b01163462182c63307710b1631982c485ff1d749df422b8b1a08aa176c00b2b110bae35d8a2685c7002c7ee42d98eba0c8a167c25b19a50b1e37587ce83d701140f540558c5a015214fc75910710a4615483dc83c70b7437492ba806b29dc0f18035002e006c44082910ea6071c860429180c20e9c2904011802217c430589a484e7044c9294231891224b20a7d1cb0b2208c2040d213010105362178ea6810302040a6814e84cf0fc44c2425387de0fcc4b5414d8de652ac4fd90b5029902064fd8081029e1f7c129814f075a02061398080839710bca004081a7e24abc040814f0016072c00f82ed04ce1e0c3dc87bb269e223c58382c91bfd094e21a8f010ae20472040c7df041a0202120cf01144d077e227829728b905e624c84ab14a215545848dfa8103053c04084c9075905c69da8b8681031bcc0a7808102e2085434841718102053c37990b5093212ac536408180161f7c3bd81cb010227ec3c189910eb61ab49a89227269604446ae408193f602040a7801f0fbe3c0417586f30396223c9d483fd009234aa040c14f0fbe)) (q (ReplayFast.packedGroup 6 0xaf65ba870510d90ade5b583ed13650a760938ca485170a2c90b868a842b3a1410a42978d161a340278148850f125c2548a5084eb10b498c4273a6ee1a1a133c8590dfe44a47fd422b91022ed2112ca5502262722069c00101a60be46aa41e1836a2ac2064c1b51e8502d60a586dc80fb032409884a12a5d00b61b782930492094403e400d801a1dd4988400d801a002c01683df035a02d409f81e106da08ac3c0934b0f7a4d94225805103de262c32086511e6617fc088822503662b92115c00d07be1dec22581ef01f90786016800b001a02d409f81e1046206b41ef822b04ce06149a587bd1e021aec4c589bf144e17fc088827327a215cc03b896514860b02139c67d0d82123a133c1fb045600b4005800d016a04fc0f082310cc64f444c886c109163c0438682251ce64a242828964845700b4005800d031602d409f81e10462198c0d6823b0ed215fc9a587bd0f82262c4489210816b0034005867d07be1d7405a836d0ef6112c028889503de3ccc07e829504e5061e5208a25144502d6016800b001a078411880b50f023c040c38bb327a1061e00581ad0f7a39cc4c586090d82198c4b28737237612ec4628509030e22e432f86410d8e1ebc388812e83171f8458640b5805a002c00681e10462198c0d6867d07be08ec3b4877b1e020b9405a81fb0ae6002c9a587bd161a0d840c5928f025e39120fdc77b1c0607ba0c5c75d0016162c0c581fb0f9a0c120c5c4c1001613245ec818a816b08ec11881ad27a21b0405a8965044312242868736816b08ec11893d1097a16640d68639044208ac11987c309be02d46d5423b955e269c1f68b54846326d45b783ed157d089655889a907da2d72110c22b14da129c09885b883c30f7c26d80ef853603bc8e88f01137e1954072941a835b2d944d883ed156d061626189b707da2dc209fc99f16920fb455441219fee12c42da40f586e203dc11d40d784b6035a057c0df165101ae2bf85e9153d00361ca83ff001a002c016867d07be03d40c180af02423c04496898d0d76122c4df813f0dee001c18f84ad269622a49b78737117a231442c889900d62d9458c846108be115c1b084111b260b0c4f2830e80d7122c2fd87bd00d64a243868b5c827f24b424583df131a3c0401682e7027e4d2c9a788a90d82471c45e885900d62d9452f8b1908ae52ba035c8a90d8217ec1a2806a827f39cc38681608243055c3c0829b29de061207ac3ff01ea02bc245890681eb00341ff8b7d005a025c0cc877b125a03d45ee8121178d03d63bd802d01ea1504090c4bd0ed23a7475a88970c82233411887ae81eb00b407a40af801a025e1ff9350812b39e494b8548810719dc3f7405d956e4b8455440518ef60e32006c3df0106003403c8095176500764228348801b0c7c1ef8083001a00740168369125a0ffc02883690dee0e6c12a404784a2252a00ec3df012e00341ef813f063e0f7c041812100ba003437b839b06ae00b43cb892d0ef622dc00e888100a1007633e892d0906559c0d680af003a1ef402341ad8c66162c2608c9c82430d5c37b877f053621f415c941b0fce01d436e93fe810700341ef80830ef618e43ae800b1f9210dc22581212569020e006802d07be0834041413f80f2193a041c797125a04fc3ae80830172014602880af1259020e005867d0f2e020c3bd8bd9035a1dec260836d08960f5c4df8195058106b6496936f09124d2c2c5863302161d7421b836b1c52158c9a791e706ba4e0c6b2413f8106025e0cc81832b0a135c3824083925a1e5c005808300a21d7433e892d012e02e4057d36f251e02bc9a740b98ef620f440a40af891202ba04bc77b0eba22047f5809706da112c7ba82671bf5025e44095670b1618cc21b836b13c61c1a041c199273e1e7c866405d83061624867885f04490036264800c808f2d5459d8b7100be2d72006c02d07be00343bd83ff024e18ec02390a90eaa163c5a3805d00f204fc0d682be80bb24b40f080518d820142023c04700f242a496982bd0b1e16342508baa808f0ffc49686c1008e01465b787bd0039011e093863b0536297200ec2211709003601683df0f2e35943bd812704ea1b7431d867d07be01440418755168e0174217801f0896007415b80471586003202ec3df0cfa049c13a877b00a2020c3aa8b470f2e507c768809710d200b4005858f0eaa15f412b875d07be120c02e86871c6222f421c885901722c6455b94af261102e634388bd00164d2c0cc934f0f7a19945aa8b6f161a1da43e04097a2661d4409386ef0172444c28981bb14e6025c19940838eba06341714051824e1b740288a5101050146093806f094e014213ac02d07be1e5c6b2802d07be1e5c6e3877b1da21d740058895102a4a3c9b7934b269e096c285917f0b9222f437f8ebf11aa1ebc8b886412afa2c52133c1ef0cf508ee14d89d683bf2e5c1d8412380960a02090c293092900b6005802d04cd03f63bd844b131d01063bd836d085e112c4c9402d80161e343dc87bb07be19f4016812100821e0c9a8934b111e096c07e89eb0f160d145ab40fd8f06077c35d8a2700ea1ee43dd898d160e060c9a880fd14e624b40d8848b02161c3a07ec1570f0252f408b8123005203f426585e083070dbc1498edc808301040c1854d06de0a7476e40418b123b443ae81570f02037402082e28243) (q (ReplayFast.packedGroup 6 0x8ae01184848427127c1324211830e1e22104c0092959047621a811c8407508443c41f584e207d404041dd8de642d413894e1042631a413f41d584624aba044c009042101f62c4807c810f142c0da8ead218a3d1410188471082212446d8ebf10b2201c7288619213a077439d85850b0e0b2c1668089010e1b442ab8efe811f042c089822a8073096c332836105923cfc98d8a53108e210401c883311b6216495c82fb0da61b547fd80d103aa14b419485510412023a133c2c900123d14129826710810e968bc919d291d0e6e6ae8e0b198a34dc712839b1b5d0e7e26e83b30cda446a1cec7d71d8e2c621cdc1d725510e5e6018c7309d631ba088c95b1446044452a439594463ca451843938d261a2c3368eea8723285c504850b13ed056e0ad89b6825f008409785c50e52142c26183e116050e3e3d987090ead0e36a46868c86d710dc8c642318dd608c4a81435d804634721a7c69710110d263ad83d0868b345c6b24333838218dc85686a10e921304a7b81c51e090c860b28ab90453002c114431ba3f207e2172cabd05c90a06013801b05010c4676393508403001c100406d80da1b82186c00b026d0b962f185da80bb0e7c02e42d381ee00fc0ca82d285af005445442d3801604f2168cc270f490b166468f3e83eb526c3fc416982d207d215ec5810226283a15cc581281d0ade1b68856853b0cd47394291801224aa139c11304e50a360048320806f002401b8aaf15e60f845aa428b8aba289a00ec583003909de005934a81a70b4c06986be844b0894511426d96461eec7638b7e84a70b246f38f44811b38047068deb1a52367c0468d8884771d2c3a982912951004e0098b9481fb1f8c540800501fa2722118d1350e6507e60fe81f901f2557a0bbc17302ee32b2114c00914f108560048978840f1c4448588b701d6156450c86c90e9632dc0f741d385920bec864942680c343043a980608397096c80f41ad8a7214ea0bfcc9919d206b4314817f193506b667487f11929066616b831083230b442cf418ba76a2dda0c3c0170ff905e64cd85b482bb1cbc4524153829604dc5288cec829f0dc4757413f8046005c14040098016002208bc14b23ed036e06d86208213092402340efab0a132c382404190de0c3a016c7e7061100260ae80092b1a19bca7086f706ae084c1388313009219b401492af07be0ae430992f51e82112ca54401d8c861852006c6f329e602c4a2b8e76801308340048ab9120d002600e8009001a0f7c1298ab30de63c0408b800d003a002455986f3216a053cac5800509ca0f7c0e9828b008200b422581cb26ca1f6c2b58ed91c6e26fc6d184bd16c100b6004801d008213940068ab32b161bcc14581d3216a053c78082e9000a38dc6ff84bd0059010655583ef169900b653e83ef143d00763dc8009957200341ef800917b6297c3798f012b162f7485a802d035a053c35d826d02ae26345ef8a27137e095c58c866700ea1ccc1648ac90dfe1b4c0d388d902160072016c009157200345ed958b17ba2f1c25e8f010ef6297c37984e507be42d45b281ad0516053c1748041098200b45da813f08c2115c22f8dab105227e47044041801a2f6cac58bdd09ca1bcc14583df16ca42d45e384bd00822ed409f846108ae117c4828dab1052382438e89f880832f4c5ef958b0de60a2ca2b82bd03222e842938b190a1637da004cab900124d2a016c6f3216a18cca559457083226ec4e88029051a05e421b400980121dec27283df098200b42c8865101de46d49b290e909ba54741de9322805b00b4780877b0982139455c83df03322df40ae86f3216a053c0848637103e46340208a7302a65254239862f144e47744c341538de642d4a598b751de90426780802d02ba1bcc85a814f05d20f7c272877b098206642708ab90212061c1b6844b07ae289c0a98075072e4f7a0c3c4e516fa35942a087bd11524d3c58684bd0451053e3bd81ef040e112c752402d8ef6139455c800d07be1d74319802d0ca203bc3868ef926c642dc40991c10f6e43a40a782b702b20852016c6330ef613940ae86f32956463420c802d28ae42d416289d1005205e4435415d95720b92016c6330b161d6c3bd86ed0cd6245c0168dfb11d217cc1b8836d14a205742388870830b3a5c3d1862e8213264408440fd8fba04ec400400995724d2c2728ab907be0b94004813f01fa4a3a09fc6f31e0226445be81178d76055c4df8a270e6601d456481ae80132ae49478ab907be0b9437990b51e021d6c07e813f030a002435d826d144e29cc12b827700ea06c4085811700522c249f7835d0702212444c8ecb26a10026ac584e50de60a2c3de88a926a22d543b484bd0c863ad471a8483120a1eb44fd911b0b3e0a9c00441859e0206144c686bb039a289c8c685770c7d0616ac589ed0f7a22a49a88b551382190c76b8eb31d9504fe1ef86f3216a3c04ac584e51572042402086bb10be09b44df912504ee3bac45b873316ea43945648836808308c40c386f31e0213941ef823b0516010425e818b05ce081c6fc82c90309042609f82330f861f7409d92f3154e353a07ec3df0de642d4ac5875b0ef61394a559457133600a452887570cc219ac18680fd0322042431d829c81fb0f7c118823b01fa157c1b0818a861b1dec35d826d02b226fc26e8ad121a61cca172c00d1e5d) (ReplayFast.packedGroup 6 0x252c0dc82510e09011e00b8045216e56142b38157028a010400385891fd6559c23788110e0a00a4a41879f05b20124021926d062627e40d44017808a055c2c4901100fe3fdc2538016808b132402280ff0b12011c2d88d6f0251011e02280ff2022020c3c080070b121d743cf85af025a011a0a9c00b063903fe80881450082020c3c080070b121d748668153219e47343c2879f094203fc35e80e68263433c2508028808b011400381aa808b001c02080450732051404187810b121d7437b83570616393c2648295021e071c13a40458dee04c402091cd000e05140418045035619ea022c0450082473409886750fdd04c602080450f021d740dc401780821e042c485e1238a11bca4185890eba473419d854f002d01160a280410f0216243ae8159008a01347ba84b10052094448f8129801604c2023c04702510116a1580070106274411b814d0032011413a827e829b056418641459c3652ac02091cd0cda16241a4885f07d504c600b813681cf19ec09280478032011a020c145029a0dbc1b68083000e16240c3813102ae3b4403f83fd2a8216c41dc879f0252039c1588040826306240c3813106de051457c419985760edc1604189830e0d941b8836f06da020c00381371d2601143264187a19e0516003875d0dee1e9c37b8007137605340038145030e18ec0fb418798d2020c1b680070dee1e042c4875d06ae0c3c780929a829b1bdc003881706da020c8248c8f1cd61c2c50380da81071bc4005808306de0dc40a68187033200a423b95850311066637880830ea60d2a0c4d049026d039e15980e6830f05340bcc045000e07fa0a6c6f1000e26ec0bc8083029a1d4c2c4818d0de2178c86784a1249a2a0a0bcc14d04de05340bc8049219d051e0a386e282f31bc40038199062616244ce91b482ef1bc4824416fa3f223ba0a9c491219d0536041836f02f2020c1b783710ea61bc4538834a82930df4a0e411f800e1d74a294083823e473433b8679000e433c0418159005201240ff4083823e162486791cd0f021d7404180ff0942238208fc7810016473433c8677023e0d5c00385890eba1c1447081310291047e0ac91cd0b12471408f80170f02547c2b3866b024e08ec1978355144d0526378814b0ada376409b412782b20dc42c487812a3e16c48e6812710be1a946b4412786e216242d891cd02b21e048e280070eba3ce47278d690f5a1b6c5688fce802f03fc00b40f18436250a00bc0f1024e05643c0951f10be005cae5800b027616541b8834905c6027cab3412781e2002c09d85af0fca002c09d822f02b21e04a8f8025002e008c04e85670536392a04cc16f02ee0262078c023004a1c1407f8e9b030e03c437c8fe710bd03c600b802301e103fe0ac878109fe547a078c75b050e1a240a440d3a83a3cfc1ce40b39e0e1dec35d86f32b1626fc1cf873301a6446c4fd83930ea605640598ad081a70eac35d89bf01d2037c07286f30e661bfc45b90b507fe0c7c783877b0eb603fc97b812706da112c9b2814d1d4e3dd414b92b30c8219443d180f10cc21a240d9823726562044040818901a6054c526418983122662093d58b0426049a0c4c9b7256e26a20a9ca67256e296a093c1271e0e562c379831f08e6218a093c77b1e0e1aecac5839f137e22dc379831f2716049c1d580df01fe03a4005815702b209840799499106d049e3288e1f29e103fe3bd875b000e080407f82692b021a2414b836d124d03ce005863f06d503c60058e9b299620dc31f918d01e610da06bc66d278902ce3d68d728163071c12340a38ace23da04ccca30312359a043c4ad0966012443b40578046005c7558afa80230c2497a82ba801b03c401087bb1c8215cc3c1934f00161ee4a0e800900ae042c008812701ba095c1c188411d7e211c461801522fe021c04c800d1785021e00887b90016507400480570216049c06e82570706211c461801522fe028c420885904aa0e74961800d1266282c0438bce814700345ce409981ba1eec3dc87830146026416540a38eba162c693877b049102669b286412afa2d5a02bc78321be015c3dc87bb08964d3c7208b4d16ae1f6c9b18ee10166160c37f864116c2399c165405780ae1ee41ce800b283a0d84005941d0f76002400a8783269e390405880b31e5e0d3406e40578012132400580150f061ee43dd934f2696223c1ce8e4101620d84a118f2e8023002c00883c72772124c1d3849f29e602c485987510e9619b40258fd30b620a9c159863b02a60082008c011078e026426480990f0608a400a801f00ae028c00582c681331e0c01081c1002a0264005877b27920c1402b80d70146112c8f9430580164f249dc8783045205c40518361234a095c2b980dc82e31dec216844b1d4e4d940b887b083830f1c3c1859913a2127c24989d121be0f2c18280f90906042c00880150f06471c11488c71096002c2b493c903823d1405143cb8f060f1c8778598878f1e0c081404f809e0b8a1a8c3512b690f063e38afc877b130c00a917e8773125483643b386be3dc21d8c555086d0eb6005840887571aec12043a98b163b7c12a43a78b3a0202194c2570101030e07680c283331bc40cc40838ce2020a110c6c10441071621a81c4859b002439442cb90e64dba138c0090c9109963c18228846303a45bb418387fa060a039c81900e5)))) (q (q (ReplayFast.packedGroup 6 0x12e02287b90016507412d81cf00aa001400482f10cfa120ca9c831924a60a4c1ce810d00a20ff49134045839e01543dc800b283a096c0048005068623f402487bb0f060374022848304e6494c188810b093648ec47a4049800a00243c8826b0e6a461a022c1cf01ba002ca0e8055000a002402283110c0a012408983c2809300244d683fd1b990116005941d000a00241fa8d5f0b12042c0068383108e245c46190fb16c100d64c88e8280530a341388aba803700a40bb801a8053006c00b80290eba03ea014c01b000e32ac00d86f120921d743bc8589003600d412480290c66550c5158ef88053006c16e86f10ef2001c39181e3047a1eb40a082e500c1006e763801700421324022805900fa1254287801b06b21de400385890d561954a8b8a268037011402c807d092a143c0248779000e162400d80750052177c025865480531de400381550052012c32a8a2709aa176a025c44d05aa012a03ac6f70ef20114024805900fa006c049815500520294237875d1eea125428780c10a4a027c76c8041002e001c189830f0f4a0b0c20d85af00ea1ec482986ff054a020c57788a8814b011404980bf002e162486785b1032e06543cf939f1a71027e03e801b02aa00a43bc80070df62c2424c80d7061e0bfc2eb92e881270114024805900fa006c24a8779008216243ae85e1012611bc5228afb09620d243f740938b1201143bc85e100b201f406080490082001c3ae85b110561e7cac081b909ae0c4c161841b11521ec437f839f0107095c496807f9e5e1b0409a934e8037001c2c4801b1ade0a143cf93068093011402c807d00fe006c024828480ff011402c807d092a4dd203ec7790082162400c8023004e4dec1b9812104b21af4319885480b301143bc80070b121d7402c807d0032205c084407d802e0c9c03e849500fe08e4867407f892a0ee43bc800b0eba559402485d30e0a082a03ec059000e4d5a02cc6fd0ef2002c02080170b121d743cf86fb1ade301c2d8404b95be0e1c21240458ef2005c0038589075a08cc0259489013e1bdc02c89bb01f2072442789cf008a2ca4072816a80b3001c37b80579376071a025c0f10466005c1d682290ef2002c2c495431af6012c0bc8d47031a015c42780451b3a0e44086807e808f001c37b86bb008d015e025954301e208cc00b83ad04521de42c4818d109e36744e783911652024c4a2404baa8603c41198017075a08a43bc800b008216243ae804b0ea655e402b8a4506ea02d442780451b3a0e447d4845d1289015e0058017075a012caa180f1045208cc6bd80411a8e015c8fc805900fe0434056807c80ff078453f407d802e001c6cb825f102e029202cc3ad129a05ac0808fa880af25149b9404b8eba16249a99543002e1de40058041000e564c02586391f91012e0788233075a08a4003884f1b3a1bdc55283910ff21b9418e80e7128a41140b74041802e0104025818115e1012e3c98057093e3cbc26490110f26012c02c8057093e001c37b8041002e0eb411484a1092216243ae823301e2367c03f85af1a8e01f43bc80fb10a2043c022894b02da09240de8d61020200a203ec6f7000e29143bc813301ce4d4a02cc007047d012e00386f72022005c3ae8055004218ec03e82db104e1c5402583252886101a02bc00b219e1624020942b0296005c81d8793075a0d5c0838fef2b02391c1808e650ef20f3a022c3ad045208cc010815b01e23672020c07910ea010481d90110b123b44003879f219e046c236875d050a1f9c022404b804e012a020d0110922010402b8633009616bc2c4846d00520554a1f84910b1211b4808804100ae18cc025802902aa3b4400b875d1cd61ffc02c82dd01f5016637880071ffe08f406d8a891cdd012e37886790095015e08f804080970b6c0a3404592961de412840419da2404402280410b1211b4003875d0ef2094437b894a808b124426c8041008a12442c4846d1da24044003879f0b5e252c098815500ae012c735943e80af1e7c13f82ef017e151a025c155000e16242368ed1202228f409c804793ce0c4a020c0450922127c2c4846d1da2001c3ae8047147a2914593932b00823ce402c40478922127c2c4846d20221d740238249005205542a5951e808f3b441d4804702aa046c0e494b4808f12443f34045808a127c2c4875d0ef2092403c84911da2005c3f3870502aa3ce40d4805704f1011676890110a1e124424f858908da005c3ae8045099e134c023825f210a289c19783350611011e3bc8057038e011a022ced12022143c3bc84910b1211b42f0815526560114023c029148a3a1a022c7790b123b4480880170eba043c12f91210e2501060588028802f011c0418041028a005c022804b0f0216243ae8249037a3ce40ac8b368097433ca15804b239a054c2c4814d1e71011e0778017028a162431d8bb70eba1e0402082490106011c0de8af881df011c0228017028a010404187810b121d7409281bd0016045a023c01704de001c40b804700ff1d740039248808f1624020875d221a05142588045002e18ec023830d01ea0abc09340478b1201043ae910d028a12c48674045808201fc02295850b121d741918eb0808b42dcac285670eba482c26e4017808a005c023807f81fe060c0774017802e0114768815700821e0400385890eba433c2d8812b0f3e) (q (ReplayFast.packedGroup 6 0x3c043868637098203c40e28a2682135074083cffb0739012e02e837b017e012a069c601062102de37b843528862ca2059c4350666112c15b817080bb017402288fd117e00143c187b90f764d449a780b31442244c8e389070ae6059a059c7b9008a23f44218009001602cca4d832901a5017602f804b911e012c510400d8ef600341b3876f1e5e00343bd804900410036076876f0ef6003457e876f0ef656e2006c76f0ef2041c5e383110eee22a43a5800d17b6446c024848317be199c086400d8ede041c3bc8bc7062201741af87771152003433180b7280d041e083876f26a1041e083805d0ede1ddc454800d0e96042488d80491a4a120c12b8e9d1136212c4e2810d0cce2dc2084c10702121dbc3bb88a90cc6108c086c57f00ba0d7c0068761232504263b78f2e820f1dbc3bc854080bb002c3b7934a80270d445d9400d8ef21dec009800d06ce012445540138ede1de400987bd012e179c5aa40138ef21dbc5be80131bda2f6a009c3110ede1de45e3857f0ef62bf43bb88a916fa002c02e8573002602dc33189fd117a221c4488685039614d41c2825714be021408986f7067a2baa009c1df002504060cd805a810f237404340fd9d1e0c3a07dc76904f503e605e81dc81e7030c05ec42d0df602f4ac6874b0cda4f9407780f30f663c144f380df264903ce216875b215a1bec1a8949d0f5a2ecc4f386571ce6006ca49863f062609f435340ef81f21cca066c6211cba35f205ec2230ff102ce05980ee812f025c052c0bd16860d9c05240bd814a02a60fa804900be0082052cec716910236024805f004222a4add804900be0084052808d017a09dc6b280a900924d3a054c0490de6120c349825713b6210488d866d0cc21d44052805f004227f42d08581251e3f4432883930dfe189c12981c3015102f637980a5011a120c88d86610d26095c005804900be00849a589db108227f42bf95a6814b00749a8408d8092017c010827706be02349a78667280e569a046c04900be008413b835f0d86023405e934f06be1dac33381bf23250236024805f00424dca041d3e5144e2a44399832f0f61017e1ff805e8103223c6b2405f8de61dec9f280810092174400e80b3041a2df4780800b0eb626fc51387331ce64e2c7b580df01ca11cc02f875303320dc4345838d01064ed407988370f660e3c89283b5035d020e04680cd2442020c318408d86e2512431b921b0f5a18bc0f390572ac205fc94680150735017e379801d041a3c043bd93e5137e39cc2398a2701ca037c02480810ba202cc5be875b0eae19b402f8e9b0211020e00487ad0c3e02341fe83db01f9020600e80b3041a2df4780877b00921bcc005875b014a4d94225836d0fb62a449da80ed216a0d6c23982e90eae061406f866d0386017e77580810689007602f80b30de6007485a95b705d60d6c072953c803b017c00e958b01661bccadb94570f263bac175835b0e662b240728d39075a020ca3e405f8de6040406b8419003a012437994572596017c319858b137618bc2c58633001627446b785b301f6079c041813680bf0404379841927fe0394399871f003a062c3d9805f1a4a19bc1dd953c80bf0404379841903164ffc072801d28ae017c3ad94ab216a266c08387570d1204260c88906820f294452282888203007407fc72f01f303ac3d887af065e0a2a041d4570e0a19bc69288650d15017e75d801d8eee1dbc024877b004222a43a594f300161bcc25294570d161a3481e848301fe4bc4adb91fd003a1ccc60582af025e020a00ec7770ede1dec3bc87a9004222a437f871d0e5e3dac947801d17322f34a0990b922f90076010801d269e12f433382cb12fe017c49b858306ee18443228e071c4203e46d4401d84da2e34333801c81ff1d2c37994570d1a1a2c2528049001626ec77580fb851e0ec2024d4e7116e15644df4045800a00243dd87b900163c04a0e80fb01661aec5af80451472006c18880ff0092087c12b811d270903fe3dc87bb01662d7c0228a3900363c043c18bb327ad03ee3dc800500121eec5a687650f2200340fd8e40809f1d74124804f024616d2041c2a30e5e0d3a01cc083007103e60418e9e816302c463040f582d6069c94640f1886a1bc431b921b25be1d142ba87ae81df10b48c6809302e1039e2bd8b772639036e21d83b2819f128c06740d792b21cca067cec7251d030e37993350c2502fe38881d481731ef41ce40b5816a0bdc17c8c4e816b30e417a8c3a8163045460f406582f6033c0eb8205044e0192056c02909160a42045caa313a6022c511409f89862a8c4e98ab114fe0f24511401d96e62e045c6801d1709020e04187bb013d02965c980c2813f24743dc808281274c6430f936481073b1c49287bd127501f629e90e480eb223443040618096132444740598096223a028c78300161ee4044404b8f720116005941d04b61e0c044804500421b341e0835f05fa0162022c00b283a096c3c18089008a1dec3dd9385009607bc375837b08720e7479f836110820bf442c8b61041e1042025c919123a002ca0e82f1003e2d8c1ce86650072099a022c1cf00aa002ca0e825b001200141a188fd00920bc4022804b00a20e0c42388c322fe43ec02cc7b90f761e0c5b08175269d01460e780550ef6002ca0e867d0216044c188875d17b2357c86780b90019) (ReplayFast.packedGroup 6 0x9400780310f361e743ac875d0ebe0acc8fc831b0fba01bc1568969015101ee0788025001e00c43ce87590eba1e643af80e1034a0acc0cf807b23f2006402183130152044404a833703760ba2054c79900621e74189879b0eb61d641688c1b183a3084000867f05f2298a048c03118ce316422c8c34810f009400787430e921eb43c78fd880df003c3ae875f034604ea014c75b0eba4092012c087004a1d643ae875f04120094004875b0eb21d7c0378367005101be012808700de24b43ad875d015a4094636406f80620094087800f010e01bc496875b0e8a1d0c3ce87590eba1e643af8c1701220c4c1538c7b015a00a463686c11f661ae445440918062316401280090122310417c810c8123021c49680250eb61d743af8281096602b46364087804a00dc0874025804a003c03c8c61001e1d0c3ac875d0ebe1d1c08185bb0162557c07b85030bc100de03c800e804b318c4968037125a01940128c5c80cb003c3ad875d0e3500de62f84ed18c100962798c60801f003c2bc87990e86020a007c743006e1d743ac8b7d0e8e0094496806509de021c2f084f9001d021e089875d0eb226445be875f0bae308c0cb820918bd019601b87590eba1d7c0328beb020e044c5f4819704122fda032c037125a050c0328bf90eb61d643ae898109160c42032c0370eb61d0c3ac875d0e8e2df408985e101522fa201bcbff004a00c43ad875d00ca021c62c8c6d095a2bdc2378ffd0a56305c32c88dd1856309401b8c40810f0484496406598e224b42788c7a804b1d0c3ac875d0e8e009408d892d00ca176c5be8c7109e20a7a032c025023624b40928127023e046c01280310eb61e743ae84ad0a8611bcab7852b0cb223740438129009a305c612809100ca0c544988c34825331040898c1a824f046c49680250062316427c8c5a823f31e408d892d004a13e463e411b8e861ecc2b8857900621e64596873282271d643ae8b7d0b760452062c5e9022902b63ad87590eba1d7c056403785f205a2012c7430e8e30040128beb17fe177c2e0811517d2034c3ad87590eba031401b81a117da196c5e383fd06cd00de3ac875f006e2fda012c02517fe041e0188bf50f3a1d643ae87990ebe034c2dd811517d203dca04912517ce0c4c5f782f912a5034e3ac875d020500960128c010eb21d740cb8bff17d2045418885bb0b7e168c5be8bfb09fe2fe2012cc010eb21d7c5fb810f17fe00942dd811517d2064c5f6865b011100965fb8009180200948068be8804b2ffc6268bf70012043c0188799021604540d881630b7e03a40128bfb144e568427140b58eb61d643ae8acd177101f63ad87590ebe01f45b54095806202d46088c0d05e6303a031c1a103d50136496875d01a6291a007c55b0f361e743cc892d024e003c03185bb009a0454168407d84b62a4a036c69b1151018e3ad875d09fe3eca018c72f012a01f4699892d0eba018c15182ab055200c46018bf70236002414c832c80c7025469981070e861aa404a806d1a6624b43ad875900c6311c1ab88a90d8a2982031c063056a02543ac875f18e631fc6258c630d3a0852031c0f1012a01f469981070eb222a46b88062812b1d143a186b503b600c63cc8745020e34cc73c86e100fa1e6c3ad87590eba0aac1518c0518062fbc00a8113012a12b40188bf88227005403e81071a6639e45fe875b0eb22bdc1818bf917e619fc3678be280fb01f4699879b020e1e640898095010a0d5c09541138eb61d7469984ad025101f6699892d00fa31cc2778c7a80fb34cc49684f909e231c2036cd33125a041c3ad87450e861d743af82f100da0a0415888dd05464d5426f811e80db0bc4083806d00fa044cab7812b17f234cc4968c0309e62ffa095cd33020e044cab78129925a0496092812789f213d4637412598da048627b8c7a822701f4699892d02263ed408fc3970237046c9388bfa823713a42788bf88227306460a84f117cd01f63a2874305560ad408986b9023601f460c8c130eb21d7c3978c47042901f601e807c82371d0c3a286b90eb21e6408d872f188e1b8416b411b9a6624b460c8c731f6a047a089c2ab1a66041c3a287431ae21cbc35a406d85e2044c08d81251a6624b4090806d18d613cc6384125823631cc090c32b1a66041c7f98e791ae2009c35882e8823734cc496811b00da047e63784e718f5046e699892d09da13a4636806d865634cc3ad87450eba1e6425682990a6e01b41744113810a34cc49681070f361d6c3a287430eb21d743cc8113095a025408d811f09e20a6409082ab00861ae4108801511521cbc623412197e60bdc5f74113810a34cc49681070f361e640898121012a046c274811e824334cc3ad87590eba045a08fcc4305ee315a08dcc3f05ee314a08bc04b0061044e61e82f718a1031645580c4821f0c843ac8265251904363ac875f14463e4452041078e861d1c1a989bf11e256b2078c75d009502a60268fb280c72fc45fd869d1809012e3c1804b269e012c02e89390042011447e88bf002a1e0c4898c77120e15cc439405d81522882025c04b0092018c025800b063e0172031c0551441017606e8257008a23f442180090f064d2c9c2806326a1012e025836700420124510404b8f060034005804511fa216c02e8f0103de0dec21c804b048a03c40b082c326961ee408340f18e22))) (q (ReplayFast.packedGroup 6 0x505436088bd118a469442c88d51132002404483a50f7a2734040801b01490106005934b002624b43868fd10ca233049a786ff0e2e01bc21c812d00ce505436088bd0b9221642848f430366455a009c01300164d2c05b812d0cc60104067870d1fa21944660934f0dfe10e4037806706c2097416480810dee006c0039351015a01ec1658a33270d01be9a7800b269601bc0768813026a4e1a020c57300824d4405b812d0cc61de400982cb024e1a1445e88d5015e02e610b934e815f02bc2d2917c80831de410b857305961de42c4800b008219f4027860f00264d3c3ea850b1ba225643bc85890016010433e804f0026374c83080b7025a1a646d8857906720baa05bc7171dc250e419c8bb2815f360ca068ad68027002c9a5825b01021bdc00940858b761a5412d867d05e20de40768085125a045c2568b7d097a373c713828109bd0216272866304b64d4407d88bd0d0a0e240934075839e0b2c37b84c9024a03840069351019e1604010934f015e142c078843900ea03cc79740758016022437b80372696019c1b082cb024e294c12b8357018a0c2c04282c30a6601d408440af8f7a13249a881cf01c2033c2c0800b26960b2c9a79593025a199c05780f301ba3cbc4fe81270cb902be9a781cf01c2033c9fc892d0b0213240068e0301e1019e05c811280c7018c033842d102e132421686f706ae03f2033c0cb00c610b437b804d089a0034057863f0982019a057c357016d019e4f380fc800b0c442c0848b0572505c002934a80c70d5c14e82cb01ae24b416e800b017a3cbc2448067269e107c19a82c3085a018c37b81411376003405741418dee0c4c12b912d117a2354a1386ff233644b44628899269626ec7e89351262e28fc028406785ba4d3c06b80bd1e5e199449682c3085a1bdc06782cb22de12240a088d9010a230403341418cca142c8b78489096d035e37b80d680c70d5c031413b8752033a09cc5c9026f142c1654135824e28fc9a8406381d208d421a86f70992018c006830f066a2ca2087d1c7118a223444c9413021e2734a05406780ce0c4a002c00525fd03c600280f081c30014070409f800a027a045c005011503d600280f482630014946412f800a0e52047c005011d04b600288a8825700145604129800a2682093c00508450496002833c82430014490411f800a2bca08dc005162904560028bc6822700145864111800a2d92087c005172904360028ae6820f001459d4103800a24a2080c005141903de00289c881bb001456d40a1800a2bb204ac005161d024e0028a3080c30014563405d800a2c4202cc00513e1015600289e080a30014502404b800a2772022c77b08964d8c770836d085a480c05e804d20c6024c04a81c6800b001402e40218e2203ba00ac1b32646033a002c05100960284002806101b9001612b801500b2012c0bb825700aa001402288fd117e1a0c39e88430016052200ac00b002a008402288fd117e210c07b40a1863e028207bc22d077903c677087b30f6222a432086ff1ccd038619e86f700f5034e2c09196818b1e7c0f240bb891617a4a0240b59d8e02c680b8b548003000408040ad8002063a054c001035902760008190812b00040a74091800202ea043c001102901f6000847c80f7000490d40778002393a037c00109f901b600090ea80cb0004aba4063800207b2026c001215901260008902808700047ba403d80021d5a01bc0010f4900c638887ae8053000472c402580022872007c04901f20072000c00100621e643994001801e009415980f1004a003c01e8001055a00da000c0010052003c03c81150b76034a01ec0290a06003a000c02901e200940078001055a140c01bcc4918f61d143a1875918e21ae40364001801e00c43cd879d0eb21d743cc875f006e00f41898001027607e40218a4f15c20252021c029001e1e743af875d00ee557c0119349007e1e6401883130e861d6404e8b87012a254a000c79900621e7401e8313006e1d643ae800112a500f63ac80f1006e4a343ad875d00860134031803d183619fc101403d801e00f43a187590eba1d7c9a4955f05a6008c043809d0205018e0078029004a1e6c3ce875d0f321d7c168806305a630dc0b98c2c809b003c01480250eba1d7c610806305a630cc0b98c2880871f940074037806e00a6012800f0f361e743cc892d00de068c0148c2505a213b42798c2300ca3082014c025009a1e64018879d00860c4c078807b02261d743ac875b1772310463d867f005101ee0378025001e01343cc80310f3a010c1fe82ad06160bc40d1819d02ca01ec49680f10eb21d743af80c5186a31646158c4903d2319c8808f5908c62702026c2b3001d010e007802500de068c49680f10eb61d643ae8043009a298c52a848b00fa0314014c02918d901f60148c20809b01ec007802500de068c3cd879d00861f140fb83fd01e204a403e804d0062316404882f322023152021c00f004a01bc0d1819d00f624b4078879b0f3a1d643ae81fd0086025400080a91862303462081d714020452054c79d001e009403781a300f61e6c0fe80f1016a0674021892d0eb21d743af825b07fa2aa44e98a9303a244040628090800300c460d8c1d05f20002021c92d001e1d6c3a187590eba1d7c3a38a6314aa08942458c25184217a40218fb30bc22962037c07b01e2) (q (ReplayFast.packedGroup 6 0x3b1c003934f0dd600a4002802b0e960082015c6c916961bac38886e10d9203b405f82e1005607bc0068bb321c500ae36482e10dd61c4437080ed00561eac3118064805700c4006863312dd00160148007269e1c44375800500fa021c3a586c90dc224f41738ea527223d52002c029000e4d3c01580bf1e5e002c73080a9086e00140148007269e00ec8fd800d01c64e440184029800e0da49a7401384b63cfc423884111b621641b083a4800f011c03382770026001c001812d01023cbc0148121005a001404280b0805b3cbc12d876b06c2199c01680cf005e211446088df078a072c0858068805f00a412d82c906c220c442e88d925720bec767948f284e24d406881b7087a3caa016c25b06c2162c3198e6d10ba23647678479126900a628c8e488027019c003800b2696007437980470102000c096876b06c2003433382c926a203bc37f895d04ba1b4c21c88d911be16042bf80cf198202d2003c06700161b340618f2f000604b433386f706ae00b449685730e6615e400982ed04ae00bc0038125005210d437f934b059628cc3e9813b26a100be3668075019900b636680c31e5e0014001812d005e00b425e8028805f000c03986cd01863cbc09686c10dee00dc019806706c600e43b9802f09160b2c31c935080731bdc0148f2f000604b4360806b0b06033c4dd831080671b041e0811f044201ac0868639014100b600180730d9a030c0148067008e002c9a58f2f000604b4360866706c602ec092800b005a27f4a189441068e00bc420885d1146232c24186a300720dfc0198111011e10ec06480ce80670d8c333855f0f7a00cc067858b012d00e604483a30bde172a016cf2f000604b4360866706c602ec3d1800b0afa00e404482910bde00b201cc57d0cce0d8c05d87a300660444188843b1fea1b0434088bd08aa21341d740338f461b0433385ef0f7a025c016c5b1090611543404029816a1ef408a40198006391c364874b0cf2016a009c00b2696004c375934f0dea1bdc00a8f2f0506002c001812d003200a40338361059200cc167802d291e0f0421d81108067040c0868107059a00e43b580da805b0b241b080151e5e096c0018e47025a0b3ca478439005a37046d986c1125a012c6db8165234201e41ef8caf0f7a294c01980d4809708a41d68db4805b000c005953f23fa090c3d887b520c2048ca9c800d11024e42014c6f701010066375934f0dea1bdc00580151e5e000c723812d06820d4c15182ab05420064183802c8027002c00a8f2f0006391c09695b7054247f400c824f0d924d3c06c801319be00a41a0835b0556029c9a5802d8102096c0168095059a0b12016c02d008f01ec1e0402d80ce0d7c12d82c9058a074c1678d13195e0c843818701291e10fc0294029800656dc06c801505421ccc5488027804e000c2bc80e51fd60542009c0d9000656dc150802700460064723801306ae4dd4016401381b2000c0058013001a00a4000863f039a00da020c1170d82043a014c00b0006391c00a8f2f2b6e0a8412786c901b200640558013197e010400680490afa03bc9a7824d050602440398028808304ac094808b1a3500a6014809500aa024c02e825b146500a637f8003025a198c1b08f890d8225644964013800656dc150824f049a0bfc0138023001610dc01b801305520aac10c85af02c604c40af83a08027000c72395b70542093c36480151e5e093417f800b086e26ec067812d0cc6036400c80ab004e149c04f8013269e1ccc37f8029012a0184980811a80530d840da91630101005600186f3216a2542001c717002a00a400186f70e6500a63798732800700546648ee1087247443bb871700160cc49cf879f00820f7c0018bb3139e0ce49518ee72872140c26680a327220aec797934f2a52095c0d9812f05964d2c131806680071c5c3bb91d10006361c7d7801a80073ebc00a83311992010475182a523a22ddc06f8029125a0204644800309f2345a020c01519923b848e8800b0f2e0104118802928360b0415f813f0486048c82980f480832ecc19c9533254500a680d9510803700147974015a3a2270c770401380b20144025943701ed0016009892d00161de49a5800504ae096c040801b26a2122c023934f008245548e887af0872018c09686ff00ce1b0491790e7117a142442c8029002a3d0a020c6f7000e010401b40478dee001c01b877900620106a498046800b00143758013125a01b49cf8889025a2304a0a400580de01040678013125a4d3c33280050dee1bd4040801f05964e1c2448118800b4d3c0378041019e1de435d8013125a26fc9cf812d282a1b04463884b009e1ec437f8139004a001418f8639014a042c866404fa69e1de403789cf0082033c00586bb002624b433e844b00c6020400f80050b12029408590cf009e48ec7f587ff234e0b2c1748d14814b002c9a5838107060d7c044807b8f7a0372002c00b000901b63bc806f139e010406786bb002624b4375821d00620e2c099939f0caa0b2c3ec80811ed6037c0968489082e107c67d941500da4e1c462863b03e62264069935080df1de405c80670082033c005934b002624b4332806f025a3b8421c802910ba211446083c525fa1a14085831726a100a6005934b00ce0d84064948f270e0204014807480df002c9a583610082033c3bc8013125a) (ReplayFast.packedGroup 5 0x800507fe081c00080050ef600249a780151e5e000c13b806700260202001c001000a002c9b18001000a1dec9f280151e5e081c9a78003025a001c0678f011ce62ecc32b892d002e0102005c001000a0024006877b27ca081c9a780151e5e002c001812d1bd2380c06f80e5125a1b040078257002100560008005040e03cc02f400f80ce1f2c9a5400d800200143bd80fe800f0004002877b0982001c00789bf0019003e002805f0446003a006c001000a001c48a8f011ce600342648254801b00040028007002a1dec001800b17b20ffc0968f2f0af203a407293df125a0aec1fe86c1077e02640984007801a1bcc37a8001000a005400c8651000615e4003401980020014006877b248500563bd84c10481003600080050ef60084006805f044603e2006c001000a00341ff801a801b0004002877b1e02000c7398bb30106001e072892d1ae212b42cf4001800600ac00080070ef63c0402f844b06da24549b28f33003e00a4312828b17663304024803d01ca24b433d80430139001e000802b0006391c00c800d139e016c0038373002a0074001805b002a020c7398026803b007c00187a10e56109c3d7862500510036000802b0006391c3a7800d003a008c3cf87a1081a1084226802c804700ac00c80031c8e1d3c000800d003a007cadb82a1004600943d1802d976639cc7f5802c804b015c21340018056000c21680010e9e1dec115840c8003000437b8351085a00ac001802101de01143978e4723fa0c2a000c6f706a2013401580030016009405e8637112a04cc00693e501de00040418bb3023a2b2407282a52a7e026c3ca8009016601dc09e8035026100060068171000100b63a685b1001900ae005802b018e1c7c4e7844d0e9a1d2c3bc800d0f6a05f432b889501da18cc80d804d0b660d4c6f0833f005a0d7416f803f00e100b64e7874b001a53cc319804d0e9a1c7c226800b067e0b7c0ec82ba8057000c5d98e73125a00b401586f7017a013401793ff0e66037c37f95ab018a0b0c12b8ec700fe04b2017c99d0e5e057403187b4805b22dc0f8890a80573b1c0154029838e393408280288057002c017801f176624b47398003025a4d3c333802d018203ac018801d00560e7c54a93d716fa4d448ad85fb019e0404019805f15b900ce3b582bc80633cbc040938704960b2a016d34f1ce6000c0968bb300162a4459f8b771fe2302c3d7802d001900be7398bb30006002c0728a91167e2ddc7f880e70f5e04b49a7800d181600b64098137019d00ae0018ec72b620232014ceab0079001e024805a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38365 : (runProg 6 (evenMask 217) (s38365,get4 s38365 0) p38365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h64 h69 h79 h84 h96 h104 h108 h112 h116 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38365 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z5019,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1430,Z6018,Z1430,Z1430⟩,⟨Z2256,(R Z7693 u108 108),Z2256,Z2256⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3658,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,(R Z5340 u96 96),Z915,Z915⟩,⟨Z1706,Z6713,Z1706,Z1706⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨(R u65 Z427 65),Z3862,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1103,Z5501,Z1103,Z1103⟩,⟨Z1848,(R Z6930 u116 116),Z1848,Z1848⟩,Z2837⟩,⟨⟨Z560,(R Z4828 u96 96),Z560,Z560⟩,⟨(R (R Z1313 u30 30) u58 58),Z5685,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),Z7301,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z775,Z5204,Z775,Z775⟩,⟨(R Z1495 u125 125),Z6138,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2326,Z7776,Z2326,Z2326⟩⟩,⟨⟨Z293,Z3719,Z293,Z293⟩,⟨Z969,Z5369,Z969,Z969⟩,⟨Z1753,(R Z6760 u108 108),Z1753,Z1753⟩,Z2635⟩,⟨⟨Z476,(R Z4461 u96 96),Z476,Z476⟩,⟨(R u7 Z1143 7),(R Z5588 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1919 u69 69),(R Z6980 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u127 Z2862 127)⟩,⟨⟨Z584,(R Z4869 u112 112),Z584,Z584⟩,⟨Z1347,(R Z5736 u112 112),Z1347,Z1347⟩,⟨Z2145,(R Z7451 u116 116),Z2145,Z2145⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z827 1),(R Z5245 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1574,(R Z6386 u108 108),Z1574,Z1574⟩,Z2401⟩,⟨⟨(R u71 Z322 71),Z3778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5413,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1787,(R Z6865 u108 108),Z1787,Z1787⟩,Z2669⟩,⟨⟨Z492,Z4735,Z492,Z492⟩,⟨Z1182,(R (R Z5610 u96 96) u112 112),Z1182,Z1182⟩,⟨Z1957,Z7060,Z1957,Z1957⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z635,Z4927,Z635,Z635⟩,⟨Z1376,Z5794,Z1376,Z1376⟩,⟨Z2196,(R Z7510 u116 116),Z2196,Z2196⟩,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3595,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z888 u20 20),Z5298,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u64 Z1625 64),(R Z6554 u108 108),(R u64 Z1625 64),(R u64 Z1625 64)⟩,Z2507⟩,⟨⟨(R u71 Z365 71),Z3821,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1062,Z5452,Z1062,Z1062⟩,⟨Z1816,Z6898,Z1816,Z1816⟩,(R Z2766 u125 125)⟩,⟨⟨(R Z544 u79 79),(R Z4786 u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u57 Z1242 57),(R (R Z5633 u96 96) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),Z7192,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3018⟩,⟨⟨Z679,Z4977,Z679,Z679⟩,⟨Z1395,Z5855,Z1395,Z1395⟩,⟨(R Z2239 u108 108),(R Z7621 u116 116),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),Z5034,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1443 u96 96),Z6038,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2260,(R Z7714 u108 108),Z2260,Z2260⟩⟩,⟨⟨Z265,Z3674,Z265,Z265⟩,⟨(R Z940 u20 20),(R Z5344 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1724,Z6717,Z1724,Z1724⟩,Z2596⟩,⟨⟨Z436,Z3868,Z436,Z436⟩,⟨Z1123,(R Z5516 u96 96),Z1123,Z1123⟩,⟨Z1871,Z6938,Z1871,Z1871⟩,(R (R Z2849 u56 56) u63 63)⟩,⟨⟨Z564,(R Z4834 u96 96),Z564,Z564⟩,⟨Z1320,Z5698,Z1320,Z1320⟩,⟨(R u121 Z2112 121),(R Z7358 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3088 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z782,(R Z5215 u112 112),Z782,Z782⟩,⟨(R Z1499 u125 125),Z6202,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2342 u125 125),(R Z7801 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R Z297 u69 69),Z3737,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1001 84),Z5380,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,Z6783,Z1757,Z1757⟩,Z2655⟩,⟨⟨Z480,Z4545,Z480,Z480⟩,⟨(R u7 Z1149 7),(R Z5593 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1923 u69 69),(R Z6997 u108 108),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u127 Z2869 127)⟩,⟨⟨(R Z594 u108 108),Z4881,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1359,Z5748,Z1359,Z1359⟩,⟨(R (R Z2161 u46 46) u58 58),Z7468,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3569,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z847 65),Z5258,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1579 u63 63),(R Z6434 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R Z2425 u63 63)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3784,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1032,(R Z5431 u96 96),Z1032,Z1032⟩,⟨Z1791,Z6885,Z1791,Z1791⟩,(R Z2690 u20 20)⟩,⟨⟨Z514,Z4742,Z514,Z514⟩,⟨(R Z1206 u56 56),(R Z5615 u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1975,Z7074,Z1975,Z1975⟩,(R u121 Z2953 121)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4935,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1381,Z5805,Z1381,Z1381⟩,⟨Z2212,(R Z7520 u116 116),Z2212,Z2212⟩,Z3341⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3609,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z897,(R Z5314 u96 96),Z897,Z897⟩,⟨(R u1 Z1666 1),(R Z6594 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2535 121)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z3825,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1072 u69 69),(R Z5466 u112 112),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1821,Z6903,Z1821,Z1821⟩,(R Z2771 u125 125)⟩,⟨⟨Z548,Z4790,Z548,Z548⟩,⟨(R u121 Z1270 121),(R Z5639 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2022 71),Z7203,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z685,(R Z4982 u96 96),Z685,Z685⟩,⟨Z1401,Z5958,Z1401,Z1401⟩,⟨Z2244,(R Z7641 u116 116),Z2244,Z2244⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3473,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z5045,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6058,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,(R Z7750 u108 108),Z2310,Z2310⟩⟩,⟨⟨Z270,Z3707,Z270,Z270⟩,⟨(R u84 Z944 84),(R Z5348 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1740,Z6731,Z1740,Z1740⟩,Z2611⟩,⟨⟨Z456,(R Z4226 u112 112),Z456,Z456⟩,⟨Z1127,Z5549,Z1127,Z1127⟩,⟨Z1899,(R Z6944 u116 116),Z1899,Z1899⟩,(R u127 (R u120 Z2853 120) 127)⟩,⟨⟨Z570,(R Z4842 u112 112),Z570,Z570⟩,⟨Z1331,(R Z5710 u112 112),Z1331,Z1331⟩,⟨(R u121 Z2121 121),(R Z7430 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3095 u58 58)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z806 u79 79) u112 112),Z5233,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R u126 Z1544 126),Z6294,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2347 u125 125),(R Z7821 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z3750,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1008 84),Z5395,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1761,Z6795,Z1761,Z1761⟩,Z2659⟩,⟨⟨Z484,Z4614,Z484,Z484⟩,⟨(R u71 Z1165 71),(R Z5599 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7020 u116 116),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u120 (R u104 Z2920 104) 120)⟩,⟨⟨(R Z598 u108 108),(R Z4887 u112 112),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1365,Z5766,Z1365,Z1365⟩,⟨(R Z2183 u108 108),Z7495,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨Z87,Z3581,Z87,Z87⟩,⟨(R u65 Z854 65),(R Z5270 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6462,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u127 Z2439 127)⟩,⟨⟨(R u7 Z337 7),Z3799,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,(R Z5435 u96 96),Z1046,Z1046⟩,⟨Z1797,Z6889,Z1797,Z1797⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z519,Z4772,Z519,Z519⟩,⟨(R u120 Z1212 120),(R Z5620 u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1993 7),Z7083,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z653,Z4948,Z653,Z653⟩,⟨Z1387,(R Z5818 u112 112),Z1387,Z1387⟩,⟨Z2228,(R Z7555 u116 116),Z2228,Z2228⟩,Z3357⟩⟩,⟨⟨⟨Z182,Z3620,Z182,Z182⟩,⟨(R u84 Z903 84),Z5319,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1692 65),(R Z6638 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2544 121)⟩,⟨⟨(R u1 Z392 1),Z3837,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,Z5476,Z1076,Z1076⟩,⟨Z1828,(R Z6913 u108 108),Z1828,Z1828⟩,(R u126 Z2807 126)⟩,⟨⟨Z552,(R Z4800 u96 96),Z552,Z552⟩,⟨(R u121 Z1277 121),(R Z5648 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z7244 u108 108),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,(R u121 Z3046 121)⟩,⟨⟨Z696,(R Z4989 u96 96),Z696,Z696⟩,⟨Z1410,Z5978,Z1410,Z1410⟩,⟨Z2248,Z7661,Z2248,Z2248⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z770,(R Z5195 u96 96),Z770,Z770⟩,⟨Z1476,(R Z6094 u116 116),Z1476,Z1476⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7757 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨Z289,Z3713,Z289,Z289⟩,⟨(R u84 Z950 84),(R Z5356 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1746,(R Z6744 u108 108),Z1746,Z1746⟩,Z2620⟩,⟨⟨Z469,(R (R Z4441 u96 96) u112 112),Z469,Z469⟩,⟨(R u7 Z1135 7),(R Z5570 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1905,(R Z6957 u116 116),Z1905,Z1905⟩,(R u120 Z2857 120)⟩,⟨⟨Z577,Z4857,Z577,Z577⟩,⟨Z1339,Z5723,Z1339,Z1339⟩,⟨(R u121 Z2128 121),Z7445,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z811,(R (R Z5240 u96 96) u112 112),Z811,Z811⟩,⟨Z1553,Z6354,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R (R Z7838 u108 108) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3762,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5404,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1765,(R Z6844 u108 108),Z1765,Z1765⟩,(R Z2663 u116 116)⟩,⟨⟨Z488,(R Z4666 u112 112),Z488,Z488⟩,⟨(R u71 Z1172 71),(R Z5604 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z1952 104),Z7038,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u57 Z2941 57)⟩,⟨⟨Z620,Z4921,Z620,Z620⟩,⟨Z1370,Z5777,Z1370,Z1370⟩,⟨(R Z2188 u108 108),Z7504,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z871,Z5283,Z871,Z871⟩,⟨Z1614,(R Z6518 u108 108),Z1614,Z1614⟩,(R u64 Z2460 64)⟩,⟨⟨(R u71 Z361 71),Z3805,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1054,(R Z5439 u96 96),Z1054,Z1054⟩,⟨Z1808,Z6893,Z1808,Z1808⟩,Z2757⟩,⟨⟨Z535,Z4779,Z535,Z535⟩,⟨(R u120 Z1224 120),(R Z5626 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7124 u108 108),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4956,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1391,(R Z5839 u112 112),Z1391,Z1391⟩,⟨Z2235,(R Z7595 u116 116),Z2235,Z2235⟩,Z3375⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3647,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z907,Z5325,Z907,Z907⟩,⟨(R u65 Z1700 65),(R Z6690 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u65 Z418 65),Z3854,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,(R Z5489 u112 112),Z1088,Z1088⟩,⟨Z1838,Z6924,Z1838,Z1838⟩,(R u126 Z2815 126)⟩,⟨⟨Z556,(R Z4819 u112 112),Z556,Z556⟩,⟨Z1288,Z5666,Z1288,Z1288⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z7288 u108 108) u116 116),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z702,(R Z5014 u112 112),Z702,Z702⟩,⟨(R u84 Z1422 84),Z5998,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2252,(R Z7669 u108 108),Z2252,Z2252⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3454,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R Z5022 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1434 84),(R Z6022 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2257,(R Z7701 u108 108),Z2257,Z2257⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,(R Z5341 u96 96),Z917,Z917⟩,⟨Z1712,Z6714,Z1712,Z1712⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨(R u65 Z428 65),Z3863,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1105,Z5504,Z1105,Z1105⟩,⟨(R u104 Z1851 104),Z6932,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2838⟩,⟨⟨Z561,(R Z4829 u96 96),Z561,Z561⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5687 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R Z7303 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z777,Z5206,Z777,Z777⟩,⟨(R Z1496 u125 125),Z6142,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,(R Z7778 u108 108),Z2332,Z2332⟩⟩,⟨⟨(R Z294 u69 69),Z3722,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z997 84),Z5371,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1754,(R Z6762 u116 116),Z1754,Z1754⟩,Z2637⟩,⟨⟨Z477,(R Z4462 u96 96),Z477,Z477⟩,⟨(R u7 Z1145 7),(R Z5589 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1920 u69 69),Z6985,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u127 Z2865 127)⟩,⟨⟨Z586,Z4870,Z586,Z586⟩,⟨Z1349,Z5738,Z1349,Z1349⟩,⟨Z2151,(R Z7457 u108 108),Z2151,Z2151⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R Z5251 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1576 u63 63),(R Z6394 u116 116),(R Z1576 u63 63),(R Z1576 u63 63)⟩,Z2402⟩,⟨⟨(R u71 Z328 71),Z3780,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,(R Z5418 u96 96),Z1023,Z1023⟩,⟨Z1788,(R Z6867 u116 116),Z1788,Z1788⟩,Z2674⟩,⟨⟨Z493,Z4736,Z493,Z493⟩,⟨(R Z1203 u20 20),(R Z5611 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 Z1963 104),Z7061,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2949 121)⟩,⟨⟨Z644,Z4928,Z644,Z644⟩,⟨Z1377,(R Z5796 u112 112),Z1377,Z1377⟩,⟨Z2198,Z7513,Z2198,Z2198⟩,Z3322⟩⟩,⟨⟨⟨Z141,Z3596,Z141,Z141⟩,⟨(R u84 Z891 84),Z5301,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u64 Z1626 64),(R Z6562 u116 116),(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z366 71),Z3822,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1064,Z5454,Z1064,Z1064⟩,⟨Z1817,(R Z6899 u116 116),Z1817,Z1817⟩,(R Z2767 u125 125)⟩,⟨⟨(R Z545 u79 79),Z4787,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z5634 u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),Z7194,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z680,(R Z4979 u96 96),Z680,Z680⟩,⟨Z1397,Z5858,Z1397,Z1397⟩,⟨(R Z2240 u108 108),Z7622,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R Z5036 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1447,Z6042,Z1447,Z1447⟩,⟨Z2261,(R (R Z7728 u108 108) u116 116),Z2261,Z2261⟩⟩,⟨⟨Z267,Z3675,Z267,Z267⟩,⟨(R Z941 u20 20),(R (R Z5345 u96 96) u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1726,Z6719,Z1726,Z1726⟩,(R Z2607 u116 116)⟩,⟨⟨Z440,Z3875,Z440,Z440⟩,⟨Z1124,(R Z5517 u96 96),Z1124,Z1124⟩,⟨Z1879,Z6939,Z1879,Z1879⟩,(R (R Z2850 u56 56) u63 63)⟩,⟨⟨Z565,(R Z4836 u96 96),Z565,Z565⟩,⟨Z1322,Z5700,Z1322,Z1322⟩,⟨(R u121 Z2115 121),Z7377,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 Z3089 64)⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z783,Z5216,Z783,Z783⟩,⟨(R u126 Z1533 126),(R Z6218 u108 108),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2344 u125 125),(R Z7806 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R Z298 u69 69),Z3738,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1002 84),(R Z5383 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1758,(R Z6789 u108 108),Z1758,Z1758⟩,Z2656⟩,⟨⟨Z481,Z4554,Z481,Z481⟩,⟨(R u71 Z1158 71),(R Z5594 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1924,(R Z6999 u116 116),Z1924,Z1924⟩,(R u120 (R u104 Z2907 104) 120)⟩,⟨⟨(R Z595 u108 108),(R Z4883 u112 112),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1362,(R Z5754 u112 112),Z1362,Z1362⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7470 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),(R Z5261 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u127 Z1592 127),(R Z6442 u116 116),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2426 u63 63)⟩,⟨⟨Z334,Z3786,Z334,Z334⟩,⟨Z1038,(R Z5432 u96 96),Z1038,Z1038⟩,⟨Z1793,Z6886,Z1793,Z1793⟩,(R (R Z2691 u20 20) u56 56)⟩,⟨⟨Z515,(R Z4744 u112 112),Z515,Z515⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5617 u96 96),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1977,Z7075,Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z650 u69 69),(R Z4939 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1384,Z5809,Z1384,Z1384⟩,⟨Z2213,Z7525,Z2213,Z2213⟩,Z3351⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3610,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z899,Z5316,Z899,Z899⟩,⟨(R u1 Z1668 1),Z6602,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2538 121)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z3830,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1073 u69 69),Z5469,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1822,Z6905,Z1822,Z1822⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨Z549,(R Z4792 u112 112),Z549,Z549⟩,⟨(R u121 Z1271 121),(R Z5641 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2023 71),Z7204,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨Z689,(R (R Z4984 u96 96) u112 112),Z689,Z689⟩,⟨Z1404,Z5962,Z1404,Z1404⟩,⟨Z2245,(R Z7648 u108 108),Z2245,Z2245⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,Z5047,Z758,Z758⟩,⟨(R (R Z1470 u30 30) u61 61),Z6062,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2313,(R Z7752 u116 116),Z2313,Z2313⟩⟩,⟨⟨Z285,Z3708,Z285,Z285⟩,⟨(R u84 Z945 84),(R Z5350 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1741,Z6732,Z1741,Z1741⟩,(R Z2612 u116 116)⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨Z1128,(R Z5552 u112 112),Z1128,Z1128⟩,⟨Z1900,Z6947,Z1900,Z1900⟩,(R u120 Z2854 120)⟩,⟨⟨Z573,Z4843,Z573,Z573⟩,⟨Z1336,Z5713,Z1336,Z1336⟩,⟨(R u121 Z2123 121),Z7436,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z807 u79 79) u96 96) u112 112),(R Z5236 u96 96),(R (R (R Z807 u79 79) u96 96) u112 112),(R (R (R Z807 u79 79) u96 96) u112 112)⟩,⟨(R u126 Z1545 126),Z6318,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2380 126),Z7822,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u7 Z308 7),Z3754,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1010 84),(R Z5397 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1762,(R Z6802 u108 108),Z1762,Z1762⟩,(R Z2660 u116 116)⟩,⟨⟨Z485,(R Z4649 u112 112),Z485,Z485⟩,⟨(R u71 Z1167 71),(R (R Z5601 u96 96) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7023 u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨⟨Z599,Z4892,Z599,Z599⟩,⟨Z1366,(R Z5768 u112 112),Z1366,Z1366⟩,⟨(R Z2185 u108 108),Z7501,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3583,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z856 65),Z5273,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1611,Z6466,Z1611,Z1611⟩,(R u127 Z2441 127)⟩,⟨⟨(R u7 Z339 7),Z3800,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1049,(R (R Z5436 u96 96) u112 112),Z1049,Z1049⟩,⟨Z1799,Z6890,Z1799,Z1799⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z522,Z4774,Z522,Z522⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5621 u96 96),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1995 7),Z7084,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z654,Z4950,Z654,Z654⟩,⟨Z1388,(R Z5821 u112 112),Z1388,Z1388⟩,⟨Z2230,Z7556,Z2230,Z2230⟩,Z3359⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3642,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z904 84),(R Z5320 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1694 65),(R Z6646 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u1 Z398 1),Z3839,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1077,Z5479,Z1077,Z1077⟩,⟨Z1832,(R Z6915 u116 116),Z1832,Z1832⟩,(R u126 (R u120 Z2809 120) 126)⟩,⟨⟨Z553,Z4811,Z553,Z553⟩,⟨(R u121 Z1279 121),Z5661,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z7253 u108 108),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R u121 Z3047 121)⟩,⟨⟨Z699,Z5000,Z699,Z699⟩,⟨Z1413,Z5982,Z1413,Z1413⟩,⟨Z2249,(R Z7663 u108 108),Z2249,Z2249⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z771,Z5198,Z771,Z771⟩,⟨Z1484,Z6114,Z1484,Z1484⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7763 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z290,Z3715,Z290,Z290⟩,⟨(R u84 Z952 84),Z5361,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1749,Z6749,Z1749,Z1749⟩,Z2623⟩,⟨⟨Z470,(R (R Z4442 u96 96) u112 112),Z470,Z470⟩,⟨(R u7 Z1137 7),Z5575,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1909,Z6974,Z1909,Z1909⟩,(R u120 Z2858 120)⟩,⟨⟨Z578,Z4859,Z578,Z578⟩,⟨Z1340,Z5730,Z1340,Z1340⟩,⟨Z2131,Z7446,Z2131,Z2131⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),(R Z5241 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1554,Z6358,Z1554,Z1554⟩,⟨(R u126 Z2393 126),(R Z7842 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3763,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5406,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1770,Z6856,Z1770,Z1770⟩,(R Z2664 u116 116)⟩,⟨⟨Z489,(R Z4667 u112 112),Z489,Z489⟩,⟨(R u71 Z1174 71),(R Z5606 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z1953 104),Z7043,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u57 Z2945 57)⟩,⟨⟨Z625,Z4922,Z625,Z625⟩,⟨Z1372,Z5781,Z1372,Z1372⟩,⟨Z2189,Z7505,Z2189,Z2189⟩,(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z5290,Z882,Z882⟩,⟨(R u64 Z1616 64),(R Z6526 u116 116),(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2461⟩,⟨⟨(R u71 Z362 71),Z3806,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1056,(R Z5441 u96 96),Z1056,Z1056⟩,⟨Z1813,Z6894,Z1813,Z1813⟩,Z2758⟩,⟨⟨(R Z540 u79 79),Z4782,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5628 u96 96),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7133 u108 108),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4962,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1392,(R Z5841 u112 112),Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z7596,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3376⟩⟩,⟨⟨⟨Z189,Z3649,Z189,Z189⟩,⟨Z908,(R Z5327 u96 96),Z908,Z908⟩,⟨(R u65 Z1701 65),(R (R Z6694 u108 108) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2556⟩,⟨⟨(R u65 Z421 65),Z3858,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5490 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1839 u40 40),Z6925,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u126 Z2816 126)⟩,⟨⟨Z557,Z4824,Z557,Z557⟩,⟨Z1302,Z5670,Z1302,Z1302⟩,⟨(R (R u104 Z2078 104) u112 112),Z7297,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z703,Z5015,Z703,Z703⟩,⟨Z1423,Z6002,Z1423,Z1423⟩,⟨Z2253,(R Z7674 u108 108),Z2253,Z2253⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3455,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),Z5027,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1435 84),Z6026,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2258,(R Z7708 u108 108),Z2258,Z2258⟩⟩,⟨⟨Z247,Z3670,Z247,Z247⟩,⟨Z935,(R Z5342 u96 96),Z935,Z935⟩,⟨Z1718,Z6715,Z1718,Z1718⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u65 Z430 65),Z3864,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1107,(R Z5511 u96 96),Z1107,Z1107⟩,⟨(R u104 Z1857 104),Z6934,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R (R Z2847 u56 56) u63 63)⟩,⟨⟨Z562,(R (R Z4831 u96 96) u112 112),Z562,Z562⟩,⟨Z1316,(R Z5691 u112 112),Z1316,Z1316⟩,⟨(R u57 Z2100 57),(R Z7341 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 Z3077 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z779,(R Z5209 u96 96),Z779,Z779⟩,⟨(R Z1497 u125 125),(R Z6154 u108 108),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,(R (R Z7792 u108 108) u116 116),Z2334,Z2334⟩⟩,⟨⟨(R Z295 u69 69),Z3733,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z998 84),Z5373,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1755,Z6764,Z1755,Z1755⟩,Z2651⟩,⟨⟨Z478,(R Z4463 u96 96),Z478,Z478⟩,⟨(R u7 Z1146 7),(R (R Z5591 u96 96) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1921 u69 69),(R Z6988 u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u127 Z2866 127)⟩,⟨⟨Z589,Z4872,Z589,Z589⟩,⟨Z1352,Z5741,Z1352,Z1352⟩,⟨(R (R Z2157 u46 46) u58 58),Z7462,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),Z5253,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1577 u63 63),Z6418,(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2412⟩,⟨⟨(R u71 Z329 71),Z3782,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1027,(R Z5424 u112 112),Z1027,Z1027⟩,⟨Z1789,(R (R Z6879 u108 108) u116 116),Z1789,Z1789⟩,Z2680⟩,⟨⟨Z499,(R Z4738 u96 96),Z499,Z499⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5612 u96 96),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u104 Z1965 104),(R Z7064 u108 108),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2951 121)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4932,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1378,(R Z5798 u112 112),Z1378,Z1378⟩,⟨Z2207,Z7516,Z2207,Z2207⟩,Z3326⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3606,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z892 84),Z5305,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1659,Z6570,Z1659,Z1659⟩,(R u57 Z2512 57)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z3823,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1067,Z5458,Z1067,Z1067⟩,⟨Z1818,Z6900,Z1818,Z1818⟩,(R Z2769 u125 125)⟩,⟨⟨Z546,Z4788,Z546,Z546⟩,⟨(R u121 Z1265 121),(R (R Z5636 u96 96) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2019 71),(R Z7198 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z683,(R Z4980 u96 96),Z683,Z683⟩,⟨Z1398,Z5864,Z1398,Z1398⟩,⟨Z2241,(R (R Z7628 u108 108) u116 116),Z2241,Z2241⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),(R Z5040 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,Z6046,Z1461,Z1461⟩,⟨Z2262,(R Z7737 u108 108),Z2262,Z2262⟩⟩,⟨⟨Z268,Z3677,Z268,Z268⟩,⟨(R Z942 u20 20),(R Z5346 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1729,Z6720,Z1729,Z1729⟩,(R Z2608 u116 116)⟩,⟨⟨Z452,Z3881,Z452,Z452⟩,⟨Z1125,(R Z5519 u96 96),Z1125,Z1125⟩,⟨Z1885,Z6940,Z1885,Z1885⟩,(R Z2851 u63 63)⟩,⟨⟨Z566,Z4839,Z566,Z566⟩,⟨Z1326,Z5703,Z1326,Z1326⟩,⟨(R u121 Z2117 121),(R (R Z7393 u108 108) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3090 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z795,Z5220,Z795,Z795⟩,⟨(R u126 Z1535 126),(R Z6226 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2345 u125 125),(R (R Z7813 u108 108) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z3739,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1004 84),Z5385,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1759,(R Z6791 u116 116),Z1759,Z1759⟩,Z2657⟩,⟨⟨Z482,(R Z4562 u112 112),Z482,Z482⟩,⟨(R u71 Z1161 71),(R Z5596 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,(R Z7014 u116 116),Z1931,Z1931⟩,(R u120 Z2908 120)⟩,⟨⟨(R Z596 u108 108),(R Z4884 u112 112),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1363,Z5755,Z1363,Z1363⟩,⟨Z2171,(R Z7475 u108 108),Z2171,Z2171⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z851 65),Z5266,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1594 127),Z6446,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2427 u63 63)⟩,⟨⟨(R u7 Z335 7),Z3789,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1041,(R Z5433 u96 96),Z1041,Z1041⟩,⟨Z1794,Z6887,Z1794,Z1794⟩,Z2719⟩,⟨⟨Z517,Z4749,Z517,Z517⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5618 u96 96) u112 112),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u7 Z1990 7),Z7076,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4942,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1385,Z5812,Z1385,Z1385⟩,⟨Z2214,(R Z7529 u116 116),Z2214,Z2214⟩,Z3353⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3611,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z901 84),Z5317,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),(R Z6614 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2541 121)⟩,⟨⟨Z387,Z3833,Z387,Z387⟩,⟨(R Z1074 u69 69),Z5471,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1826,Z6906,Z1826,Z1826⟩,(R u126 Z2803 126)⟩,⟨⟨Z550,Z4794,Z550,Z550⟩,⟨(R u121 Z1274 121),(R Z5643 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2057 104),(R Z7211 u108 108),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u57 Z3034 57)⟩,⟨⟨Z692,(R Z4985 u96 96),Z692,Z692⟩,⟨Z1406,Z5970,Z1406,Z1406⟩,⟨Z2246,(R Z7650 u116 116),Z2246,Z2246⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z759,Z5049,Z759,Z759⟩,⟨(R (R Z1472 u30 30) u61 61),Z6074,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7753,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z287,Z3710,Z287,Z287⟩,⟨(R u84 Z947 84),Z5353,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1743,Z6733,Z1743,Z1743⟩,Z2613⟩,⟨⟨Z460,(R Z4319 u96 96),Z460,Z460⟩,⟨Z1129,Z5557,Z1129,Z1129⟩,⟨Z1902,Z6953,Z1902,Z1902⟩,(R u120 Z2855 120)⟩,⟨⟨Z574,Z4844,Z574,Z574⟩,⟨Z1337,Z5715,Z1337,Z1337⟩,⟨(R u121 Z2125 121),(R Z7440 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3534,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z5237 u96 96),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R u126 Z1546 126),(R Z6334 u108 108),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),(R Z7827 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3756,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),(R Z5399 u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1763,Z6818,Z1763,Z1763⟩,(R Z2661 u116 116)⟩,⟨⟨Z486,(R Z4655 u112 112),Z486,Z486⟩,⟨(R u71 Z1169 71),(R Z5602 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7025 u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u57 Z2939 57)⟩,⟨⟨Z609,Z4896,Z609,Z609⟩,⟨Z1368,(R Z5772 u112 112),Z1368,Z1368⟩,⟨(R Z2186 u108 108),Z7502,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3585,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,Z5275,Z859,Z859⟩,⟨Z1612,(R Z6478 u108 108),Z1612,Z1612⟩,(R u127 Z2444 127)⟩,⟨⟨(R u7 Z340 7),Z3801,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1051,(R Z5437 u96 96),Z1051,Z1051⟩,⟨Z1802,Z6891,Z1802,Z1802⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z523,Z4775,Z523,Z523⟩,⟨(R u84 Z1220 84),(R Z5623 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1996 7),Z7107,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z657,(R Z4953 u96 96),Z657,Z657⟩,⟨Z1389,Z5826,Z1389,Z1389⟩,⟨Z2232,(R (R Z7562 u108 108) u116 116),Z2232,Z2232⟩,Z3372⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3644,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z905 84),Z5321,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1695 65),Z6650,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u1 Z402 1),Z3840,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1079,Z5486,Z1079,Z1079⟩,⟨Z1833,Z6917,Z1833,Z1833⟩,(R u126 (R u120 Z2812 120) 126)⟩,⟨⟨Z554,(R Z4813 u96 96),Z554,Z554⟩,⟨(R u121 Z1280 121),Z5663,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2069 104),(R Z7255 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u121 Z3048 121)⟩,⟨⟨Z700,Z5008,Z700,Z700⟩,⟨(R Z1418 u20 20),Z5986,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2250,(R Z7665 u116 116),Z2250,Z2250⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z773,(R Z5201 u112 112),Z773,Z773⟩,⟨Z1485,Z6126,Z1485,Z1485⟩,⟨Z2323,(R (R Z7764 u108 108) u116 116),Z2323,Z2323⟩⟩,⟨⟨Z291,Z3716,Z291,Z291⟩,⟨Z958,Z5363,Z958,Z958⟩,⟨Z1750,Z6753,Z1750,Z1750⟩,Z2632⟩,⟨⟨Z472,(R (R Z4443 u96 96) u112 112),Z472,Z472⟩,⟨(R u7 Z1139 7),Z5579,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1911,Z6976,Z1911,Z1911⟩,(R u127 (R u120 Z2859 120) 127)⟩,⟨⟨Z580,(R Z4861 u112 112),Z580,Z580⟩,⟨Z1341,(R Z5732 u112 112),Z1341,Z1341⟩,⟨Z2136,Z7447,Z2136,Z2136⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3548,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R Z5242 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1564,Z6370,Z1564,Z1564⟩,⟨(R u126 Z2394 126),(R (R Z7851 u108 108) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3775,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5408,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1773,(R Z6859 u108 108),Z1773,Z1773⟩,Z2665⟩,⟨⟨Z490,Z4702,Z490,Z490⟩,⟨(R u71 Z1175 71),(R Z5608 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z1954 104),(R Z7049 u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z2946 57)⟩,⟨⟨Z631,(R Z4924 u96 96),Z631,Z631⟩,⟨Z1373,Z5784,Z1373,Z1373⟩,⟨Z2193,Z7506,Z2193,Z2193⟩,(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3593,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),(R Z5294 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1623,Z6538,Z1623,Z1623⟩,(R u64 Z2464 64)⟩,⟨⟨(R u71 Z363 71),Z3808,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1058,Z5444,Z1058,Z1058⟩,⟨Z1814,Z6895,Z1814,Z1814⟩,Z2761⟩,⟨⟨(R Z541 u79 79),Z4784,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1235,(R Z5630 u96 96),Z1235,Z1235⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z7168 u108 108) u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4964,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1393,(R Z5845 u112 112),Z1393,Z1393⟩,⟨(R Z2237 u108 108),(R Z7608 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,Z5335,Z909,Z909⟩,⟨(R u65 Z1703 65),(R Z6702 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2560⟩,⟨⟨(R u65 Z422 65),Z3859,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5492 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1844 u40 40),Z6926,(R Z1844 u40 40),(R Z1844 u40 40)⟩,(R u126 Z2818 126)⟩,⟨⟨Z558,(R Z4826 u96 96),Z558,Z558⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5673 u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2083,Z7299,Z2083,Z2083⟩,(R u121 Z3058 121)⟩,⟨⟨Z704,Z5016,Z704,Z704⟩,⟨(R u84 Z1428 84),Z6006,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2254,(R Z7676 u116 116),Z2254,Z2254⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z716 7),Z5031,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1440 84),Z6030,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2259,Z7712,Z2259,Z2259⟩⟩,⟨⟨Z262,Z3671,Z262,Z262⟩,⟨(R Z938 u20 20),(R Z5343 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1723,Z6716,Z1723,Z1723⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R u65 Z431 65),Z3866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1118,(R (R Z5514 u96 96) u112 112),Z1118,Z1118⟩,⟨(R (R Z1868 u108 108) u116 116),Z6936,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R Z2848 u56 56)⟩,⟨⟨Z563,(R Z4833 u96 96),Z563,Z563⟩,⟨Z1317,Z5696,Z1317,Z1317⟩,⟨(R u57 Z2102 57),Z7355,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u64 Z3078 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z780,Z5213,Z780,Z780⟩,⟨(R Z1498 u125 125),(R Z6162 u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,(R Z7799 u108 108),Z2336,Z2336⟩⟩,⟨⟨(R Z296 u69 69),Z3735,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z999 84),(R Z5375 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1756,Z6769,Z1756,Z1756⟩,Z2652⟩,⟨⟨Z479,Z4494,Z479,Z479⟩,⟨(R u7 Z1148 7),(R Z5592 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1922 u69 69),(R Z6990 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u127 Z2868 127)⟩,⟨⟨Z593,Z4874,Z593,Z593⟩,⟨Z1358,Z5745,Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7464 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3568,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),Z5256,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1578 u63 63),Z6422,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2424 u63 63)⟩,⟨⟨(R u71 Z332 71),Z3783,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1030,Z5429,Z1030,Z1030⟩,⟨Z1790,Z6884,Z1790,Z1790⟩,(R (R Z2689 u20 20) u56 56)⟩,⟨⟨Z503,Z4741,Z503,Z503⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5613 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1968,Z7072,Z1968,Z1968⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4933,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1379,(R Z5800 u112 112),Z1379,Z1379⟩,⟨Z2210,(R Z7518 u108 108),Z2210,Z2210⟩,Z3337⟩⟩,⟨⟨⟨Z163,Z3608,Z163,Z163⟩,⟨(R u84 Z894 84),Z5308,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1663 1),(R Z6586 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z368 71),Z3824,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1070 u69 69),Z5462,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1820,Z6902,Z1820,Z1820⟩,(R Z2770 u125 125)⟩,⟨⟨Z547,Z4789,Z547,Z547⟩,⟨(R u121 Z1268 121),(R Z5638 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2021 71),(R Z7200 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z684,(R Z4981 u96 96),Z684,Z684⟩,⟨Z1400,Z5954,Z1400,Z1400⟩,⟨Z2243,(R Z7639 u108 108),Z2243,Z2243⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z5043,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1464,Z6054,Z1464,Z1464⟩,⟨Z2295,(R Z7744 u108 108),Z2295,Z2295⟩⟩,⟨⟨Z269,Z3679,Z269,Z269⟩,⟨Z943,(R Z5347 u96 96),Z943,Z943⟩,⟨Z1731,(R Z6727 u108 108),Z1731,Z1731⟩,(R Z2610 u116 116)⟩,⟨⟨Z453,(R Z4201 u96 96),Z453,Z453⟩,⟨Z1126,Z5540,Z1126,Z1126⟩,⟨Z1897,(R Z6942 u108 108),Z1897,Z1897⟩,(R u120 Z2852 120)⟩,⟨⟨Z569,Z4840,Z569,Z569⟩,⟨Z1328,Z5708,Z1328,Z1328⟩,⟨(R u121 Z2119 121),(R Z7407 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3091⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z805 u79 79) u96 96),(R Z5222 u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u126 Z1536 126),Z6234,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2346 u125 125),(R Z7817 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z3741,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1007 84),Z5388,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1760,Z6794,Z1760,Z1760⟩,Z2658⟩,⟨⟨Z483,(R Z4594 u112 112),Z483,Z483⟩,⟨(R u71 Z1163 71),(R Z5598 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7018 u108 108),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u120 (R u104 Z2914 104) 120)⟩,⟨⟨(R Z597 u108 108),(R Z4885 u112 112),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1364,Z5759,Z1364,Z1364⟩,⟨Z2180,(R (R Z7484 u108 108) u116 116),Z2180,Z2180⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z853 65),Z5268,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1597 127),Z6450,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2438⟩,⟨⟨(R u7 Z336 7),Z3793,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1044,(R Z5434 u96 96),Z1044,Z1044⟩,⟨Z1796,Z6888,Z1796,Z1796⟩,Z2735⟩,⟨⟨Z518,Z4768,Z518,Z518⟩,⟨(R u84 Z1209 84),(R Z5619 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),(R Z7078 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z652,(R Z4945 u112 112),Z652,Z652⟩,⟨Z1386,(R Z5817 u112 112),Z1386,Z1386⟩,⟨Z2226,(R Z7542 u108 108),Z2226,Z2226⟩,Z3355⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3613,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z902 84),Z5318,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1689 65),(R Z6622 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2542 121)⟩,⟨⟨(R u1 Z389 1),Z3835,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1075 u69 69),(R Z5474 u112 112),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1827,Z6911,Z1827,Z1827⟩,(R u126 Z2806 126)⟩,⟨⟨Z551,Z4797,Z551,Z551⟩,⟨(R u121 Z1276 121),(R Z5645 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z7227,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z693,(R Z4987 u96 96),Z693,Z693⟩,⟨Z1407,Z5974,Z1407,Z1407⟩,⟨Z2247,Z7660,Z2247,Z2247⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z769,Z5052,Z769,Z769⟩,⟨Z1475,(R Z6086 u108 108),Z1475,Z1475⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7755 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z288,Z3712,Z288,Z288⟩,⟨(R u84 Z948 84),Z5354,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1744,Z6738,Z1744,Z1744⟩,Z2619⟩,⟨⟨Z467,Z4350,Z467,Z467⟩,⟨(R u7 Z1132 7),Z5564,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1903,(R Z6955 u108 108),Z1903,Z1903⟩,(R u127 (R u120 Z2856 120) 127)⟩,⟨⟨Z575,Z4847,Z575,Z575⟩,⟨Z1338,(R Z5718 u112 112),Z1338,Z1338⟩,⟨(R u121 Z2126 121),Z7444,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5238 u96 96),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R Z1547 u96 96),(R Z6342 u116 116),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2384 126),(R (R Z7828 u108 108) u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3757,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),(R Z5401 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1764,(R Z6835 u108 108),Z1764,Z1764⟩,(R Z2662 u116 116)⟩,⟨⟨Z487,(R Z4665 u112 112),Z487,Z487⟩,⟨(R u71 Z1171 71),(R Z5603 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z1951 104),(R (R Z7032 u108 108) u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z2940 57)⟩,⟨⟨Z615,Z4899,Z615,Z615⟩,⟨Z1369,Z5775,Z1369,Z1369⟩,⟨Z2187,Z7503,Z2187,Z2187⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3586,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R Z5278 u112 112),Z864,Z864⟩,⟨(R u64 Z1613 64),(R Z6486 u116 116),(R u64 Z1613 64),(R u64 Z1613 64)⟩,(R (R Z2449 u79 79) u112 112)⟩,⟨⟨(R u7 Z342 7),Z3803,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1053,(R Z5438 u96 96),Z1053,Z1053⟩,⟨Z1805,Z6892,Z1805,Z1805⟩,Z2752⟩,⟨⟨Z529,(R Z4777 u112 112),Z529,Z529⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z5625 u96 96) u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1997 7),(R Z7114 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z663,Z4955,Z663,Z663⟩,⟨Z1390,Z5830,Z1390,Z1390⟩,⟨Z2233,Z7590,Z2233,Z2233⟩,Z3373⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3645,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z906 84),Z5322,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1698 65),(R Z6666 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u65 Z415 65),Z3841,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,(R Z5488 u112 112),Z1082,Z1082⟩,⟨Z1834,Z6922,Z1834,Z1834⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨Z555,Z4817,Z555,Z555⟩,⟨Z1282,(R Z5665 u112 112),Z1282,Z1282⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z7268 u108 108),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z701,Z5010,Z701,Z701⟩,⟨(R Z1419 u20 20),Z5990,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2251,Z7667,Z2251,Z2251⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z774,Z5203,Z774,Z774⟩,⟨Z1487,Z6130,Z1487,Z1487⟩,⟨Z2325,(R Z7768 u116 116),Z2325,Z2325⟩⟩,⟨⟨Z292,Z3718,Z292,Z292⟩,⟨Z961,(R Z5366 u112 112),Z961,Z961⟩,⟨Z1752,Z6754,Z1752,Z1752⟩,Z2634⟩,⟨⟨Z473,(R Z4451 u96 96),Z473,Z473⟩,⟨(R u7 Z1141 7),Z5582,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1914,(R Z6978 u108 108),Z1914,Z1914⟩,(R u127 (R u120 Z2860 120) 127)⟩,⟨⟨Z583,Z4866,Z583,Z583⟩,⟨Z1346,(R Z5734 u112 112),Z1346,Z1346⟩,⟨Z2138,(R Z7449 u108 108),Z2138,Z2138⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z5243 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1565,Z6374,Z1565,Z1565⟩,(R Z2396 u112 112)⟩,⟨⟨(R u71 Z321 71),Z3776,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5410,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1782,(R Z6861 u116 116),Z1782,Z1782⟩,Z2668⟩,⟨⟨Z491,Z4734,Z491,Z491⟩,⟨Z1177,(R Z5609 u96 96),Z1177,Z1177⟩,⟨Z1955,Z7058,Z1955,Z1955⟩,(R u57 Z2947 57)⟩,⟨⟨Z632,Z4926,Z632,Z632⟩,⟨Z1375,Z5791,Z1375,Z1375⟩,⟨Z2194,(R Z7508 u108 108),Z2194,Z2194⟩,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3594,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),(R Z5296 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u64 Z1624 64),Z6542,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R (R Z2476 u40 40) u46 46)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z3818,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1060,(R Z5447 u112 112),Z1060,Z1060⟩,⟨Z1815,(R Z6897 u108 108),Z1815,Z1815⟩,Z2764⟩,⟨⟨Z543,Z4785,Z543,Z543⟩,⟨(R u57 Z1239 57),(R (R Z5632 u96 96) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7172 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4966 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1394,(R Z5848 u112 112),Z1394,Z1394⟩,⟨(R Z2238 u108 108),Z7612,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3656,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,Z5338,Z910,Z910⟩,⟨(R u65 Z1704 65),(R Z6710 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2576⟩,⟨⟨(R u65 Z424 65),Z3861,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5497,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 Z1845 104),(R Z6928 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2825⟩,⟨⟨Z559,(R Z4827 u96 96),Z559,Z559⟩,⟨(R (R Z1311 u30 30) u58 58),Z5678,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),Z7300,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z707 7),Z5017,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1429 84),(R Z6014 u108 108),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2255,(R (R Z7683 u108 108) u116 116),Z2255,Z2255⟩,Z3447⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38365 ok38365)
