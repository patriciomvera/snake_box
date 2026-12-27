import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s27826 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848891969896476) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 1053941276368257076) (lf 125905692565637) (lf 125905692565637)) (node (lf 47834058006599) (lf 6125012663782550487052) (lf 47834058006599) (lf 47834058006599)) (node (lf 16644907236) (lf 7969885253729721565240) (lf 16644907236) (lf 16644907236))) (node (node (lf 221195) (lf 963875882433953856) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 9150639008433912496192) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 7010456383720266088468) (lf 7449862223) (lf 7449862223)) (lf 16577650871)) (node (node (lf 12013723795) (lf 9150620974244193681436) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 7305541231908302716936) (lf 105015777091763) (lf 105015777091763)) (node (lf 8191327264458147414166) (lf 7969876227838769135638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178785)) (node (node (lf 6862900449933387776138) (lf 126459138850916) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935570990) (lf 8560036922513145774088) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15772442787) (lf 909835981346619424) (lf 15772442787) (lf 15772442787)) (lf 3424597))) (node (node (node (lf 1204359) (lf 12886040640) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 8486466144289054965814) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 972854491231813644) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8560262135479863541828) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 963886877550231636) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 1117010363385823304) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 8560117993903508357140) (lf 6107603027) (lf 6107603027)) (lf 135255903944894)) (node (node (lf 10537312389) (lf 12080185396) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 5682272789415183171592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 1044919782924877850) (lf 16711885013) (lf 16711885013)) (lf 3260715)) (node (node (lf 86321998758028) (lf 864785691287486508) (lf 86321998758028) (lf 86321998758028)) (node (lf 7084410014100092207262) (lf 7453313342881852227592) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 125909249589412) (lf 7305793448880598712356) (lf 125909249589412) (lf 125909249589412)) (lf 3277151))) (node (node (node (lf 2483134469) (lf 963864887317676076) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 981886979388538938) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 8560054939110678544396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7584210993)) (node (node (lf 1302667) (lf 1117019159478976523) (lf 1302667) (lf 1302667)) (node (lf 12550840499) (lf 9150548943038434689100) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 6789095455934860443670) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 14429905047) (lf 128655343566906) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120780468) (lf 7305604282303086018568) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122060489179290) (lf 7969876230037792391194) (lf 122060489179290) (lf 122060489179290)) (lf 3359031)) (node (node (lf 14966579351) (lf 1053936878321745964) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8781541966586139164680) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 8560181054193896308774) (lf 128108608413863) (lf 128108608413863)) (lf 3457387))) (node (node (node (lf 73735) (lf 100064618741814) (lf 73735) (lf 73735)) (node (lf 11611234469) (lf 1053947873035092032) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 7969885229540465754124) (lf 1679437) (lf 1679437)) (lf 2023543)) (node (node (lf 3288604689) (lf 9150404801462079504412) (lf 3288604689) (lf 3288604689)) (node (lf 12148170917) (lf 9150621013826612281444) (lf 12148170917) (lf 12148170917)) (node (lf 52232775720983) (lf 8191093041535610290198) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 118759605059732) (lf 15435874376) (lf 118759605059732) (lf 118759605059732)) (node (lf 1581243) (lf 6125057697579801018376) (lf 1581243) (lf 1581243)) (node (lf 14967070935) (lf 891806189405683744) (lf 14967070935) (lf 14967070935)) (lf 3227975)) (node (node (lf 15235063971) (lf 98963563282484) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 7305577262904345001996) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 7969822198936891752496) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)))) (node (node (node (node (lf 155659) (lf 1116978478823964700) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 9150422830154240180278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 7231817308207136849932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 7305793463174249873470) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 1035933474257109003) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 1026932871938015304) (lf 12819243183) (lf 12819243183)) (node (lf 1958095) (lf 738671705165398036) (lf 1958095) (lf 1958095)) (lf 13872496543862660726840)) (node (node (lf 7748434236364146507923) (lf 105564659515436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 8559919828922833928200) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 8191246163922941165590) (lf 1777753) (lf 1777753)) (lf 3293473)) (node (node (lf 8043618172539877081226) (lf 136354877866086) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 7305676339897124077576) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 55531981545509) (lf 1071984262045827104) (lf 55531981545509) (lf 55531981545509)) (lf 3359063))) (node (node (node (lf 1335435) (lf 14362402902) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 9150566945342316298294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 7305649320498383061004) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143666798638) (lf 7969903275824812474438) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 385041) (lf 1035944469373550603) (lf 385041) (lf 385041)) (node (lf 864788446912544912) (lf 1117012562409111624) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107586627) (lf 8560172037099036901396) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 14295670933) (lf 136351522422836) (lf 14295670933) (lf 14295670933)) (node (lf 35737953558581) (lf 6493929528659879837704) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232909840411) (lf 7305658335394219212826) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 4228128799) (lf 954857684640268332) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 7453340364479616499720) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 7969786164642314584102) (lf 61029942616103) (lf 61029942616103)) (lf 3375461))) (node (node (node (lf 4630814725) (lf 94565516541963) (lf 4630814725) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 102262098165818) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509478091) (lf 7969786150348663422988) (lf 129206509478091) (lf 129206509478091)) (lf 974899)) (node (node (lf 1433735) (lf 136348770959472) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 9150566961834990714964) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 7969687076654419230742) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 10134659209) (lf 112163071557696) (lf 10134659209) (lf 10134659209)) (node (lf 32439015923739) (lf 738665108095631368) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913148743045081579550) (lf 8560181047596826542106) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440955)) (node (node (lf 1297054836638056464) (lf 819754095744565300) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235326147) (lf 8781623031379431981064) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 7305703380186586021930) (lf 135805726941383) (lf 135805726941383)) (lf 3260783))) (node (node (node (lf 1122439) (lf 102259413696523) (lf 1122439) (lf 1122439)) (node (lf 11879686285) (lf 9150503900445091135552) (lf 11879686285) (lf 11879686285)) (node (lf 182524098150412) (lf 5682272796012252938260) (lf 182524098150412) (lf 182524098150412)) (lf 7986798679)) (node (node (lf 11879456905) (lf 918820090991411228) (lf 11879456905) (lf 11879456905)) (node (lf 101716973625493) (lf 1117019159479058534) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110882003) (lf 8560036930209727168534) (lf 122610110882003) (lf 122610110882003)) (lf 3293463)) (node (node (lf 1269787) (lf 116561923440716) (lf 1269787) (lf 1269787)) (node (lf 1581237) (lf 7231862342004387381256) (lf 1581237) (lf 1581237)) (node (lf 1859683) (lf 891809487940616224) (lf 1859683) (lf 1859683)) (lf 3375433)) (node (node (lf 12013887651) (lf 7896161325630509187124) (lf 12013887651) (lf 12013887651)) (node (lf 125908377247941) (lf 8559955859918876213260) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 7305793455477668479024) (lf 66527500755017) (lf 66527500755017)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 12080021515) (lf 548883) (lf 548883)) (node (lf 30239724199971) (lf 864791191529979958) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023044291) (lf 738667307118886924) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411962027) (lf 7969885257028256448574) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42333143965709) (lf 1116998270033264704) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452267) (lf 963886874261880904) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 855765297221861396) (lf 14966972615) (lf 14966972615)) (lf 136905708208312)) (node (node (lf 46732801187861) (lf 117659287601196) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 6124985639985762959368) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865737) (lf 738675003700281370) (lf 66526426865737) (lf 66526426865737)) (lf 3211559)) (node (node (lf 15944730714125) (lf 7896017206044386557996) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 7231916385199915925512) (lf 12953575599) (lf 12953575599)) (node (lf 1603338648727093284) (lf 7969759141945038684196) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359067))) (node (node (node (lf 1597603) (lf 1106032) (lf 1597603) (lf 1597603)) (node (lf 58827831861283) (lf 9150639002936354357302) (lf 58827831861283) (lf 58827831861283)) (node (lf 12101532535098123534404) (lf 7231871351402665394188) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 131407411994831) (lf 8781650087062056714310) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647199) (lf 117656804786262) (lf 647199) (lf 647199)) (node (lf 105564995960976) (lf 126451354222664) (lf 105564995960976) (lf 105564995960976)) (node (lf 14295916739) (lf 8560181044298291658772) (lf 14295916739) (lf 14295916739)) (lf 3252619)) (node (node (lf 10256632915856606773254) (lf 117659958689846) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405189058732695606) (lf 7453160220494521352200) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1558297154224209946) (lf 7305676349792728727578) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260721)) (node (node (lf 6375596059) (lf 1116987273641525292) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 7453367386077380771848) (lf 4362477601) (lf 4362477601)) (node (lf 61029808136231) (lf 7969849215037097885734) (lf 61029808136231) (lf 61029808136231)) (lf 3506533))) (node (node (node (lf 13221568645) (lf 864790088797028363) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 9150611983537613340730) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 7969822179145682452492) (lf 120410416439491) (lf 120410416439491)) (lf 1666396739890462770)) (node (node (lf 1695919) (lf 10469900316) (lf 1695919) (lf 1695919)) (node (lf 6863008549520194945170) (lf 9150566962934502342742) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112149942421) (lf 792716001010778134) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 14563860617) (lf 125357211287616) (lf 14563860617) (lf 14563860617)) (node (lf 1414162721943142426) (lf 828737101985218568) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913148743045081579550) (lf 792723697592205344) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3162431)) (node (node (lf 2617548835) (lf 864790089333997620) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 666609712812425228) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 8560118005998136262698) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023))) (node (node (node (lf 1122313) (lf 1026922976333217803) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 9150548936441364922432) (lf 3288719403) (lf 3288719403)) (node (lf 13758931085) (lf 6493929535256949604372) (lf 13758931085) (lf 13758931085)) (lf 16712130791)) (node (node (lf 1543675923) (lf 85769423749148) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 5682227753418909384712) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415303) (lf 7969786155846221561878) (lf 135804250415303) (lf 135804250415303)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 125358553464916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482909) (lf 6272640657369000624136) (lf 1482909) (lf 1482909)) (node (lf 15504023779) (lf 999900278654697504) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 55528357404707) (lf 9150548929844295155764) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026937276964839618) (lf 6124994649384040972300) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642313) (lf 8560172052492199690288) (lf 66528037642313) (lf 66528037642313)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 12483354682) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1116992771199664182) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575865442438) (lf 828739301008474124) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130857656139946) (lf 8560181070686570725444) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000833945388945089052676) (lf 136348770959432) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 116555749425224) (lf 1450033) (lf 1450033)) (node (lf 1679505) (lf 8191093040436098662420) (lf 1679505) (lf 1679505)) (lf 16510730462)) (node (node (lf 10537312403) (lf 11543642156) (lf 10537312403) (lf 10537312403)) (node (lf 135802505322663) (lf 7231790284410349322248) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777879) (lf 855768595756744730) (lf 1777879) (lf 1777879)) (lf 3326247)) (node (node (lf 1279039888305586188) (lf 6863008545114027376684) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325103) (lf 8560081958509419560968) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 7969786163542802956324) (lf 128108474179749) (lf 128108474179749)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 16644137080) (lf 1409359877) (lf 1409359877)) (node (lf 129204361732267) (lf 9150449853951027707962) (lf 129204361732267) (lf 129204361732267)) (node (lf 50032947060803) (lf 8560036924712169029644) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911023) (lf 8781695136252470034526) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187975) (lf 1117012563684425818) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 136347495825480) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 8560289130689348747284) (lf 14430134419) (lf 14430134419)) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 12214730806) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526453) (lf 693629111553441800) (lf 12953526453) (lf 12953526453)) (node (lf 122610245001371) (lf 7969786158045244817434) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 10671579287) (lf 963864885774172204) (lf 10671579287) (lf 10671579287)) (node (lf 106115624272048) (lf 8781532959386884407304) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407277777095) (lf 8191237165519779430438) (lf 131407277777095) (lf 131407277777095)) (lf 3309929))) (node (node (node (lf 11074183301) (lf 98963563118603) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 963875879145504832) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8043708269824413548682) (lf 8191210129628363997196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1859795)) (node (node (lf 2214731789) (lf 6715425576528734748700) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 9150639020528540401750) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112082825364) (lf 972859988789952534) (lf 117112082825364) (lf 117112082825364)) (lf 3293455)) (node (node (lf 14564139157) (lf 13690830920) (lf 14564139157) (lf 14564139157)) (node (lf 12550758555) (lf 909801896485847048) (lf 12550758555) (lf 12550758555)) (node (lf 14967070879) (lf 882796790993436704) (lf 14967070879) (lf 14967070879)) (lf 3350935)) (node (node (lf 2886000675) (lf 918833285130944564) (lf 2886000675) (lf 2886000675)) (node (lf 46734143692867) (lf 6493920523659648335884) (lf 46734143692867) (lf 46734143692867)) (node (lf 9076870068535266164902) (lf 7969885246033140170794) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473779))) (node (node (node (lf 1188989884648439812) (lf 1116994971498381370) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3154468903) (lf 9150611986836148224064) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 6051225691885624573972) (lf 6375989323) (lf 6375989323)) (lf 2023639)) (node (node (lf 10403094675) (lf 963856089681149980) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 6272523563778688778248) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 8560117995003019984918) (lf 135804653068487) (lf 135804653068487)) (lf 3440925)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (node (lf 35738356244535) (lf 7231871349203642138632) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 891820483057057824) (lf 15772475619) (lf 15772475619)) (lf 3457357)) (node (node (lf 10773348923200854310916) (lf 1026919678603984948) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 7969669056758351577100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136355080093924) (lf 8560145035292481929272) (lf 136355080093924) (lf 136355080093924)) (lf 10469212171))))) (node (node (node (node (node (lf 155653) (lf 981870486713761803) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 9150639001836842729524) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630151028807) (lf 6272586616372495335436) (lf 56630151028807) (lf 56630151028807)) (node (lf 1925227) (lf 8191246182614638837816) (lf 1925227) (lf 1925227))) (node (node (lf 352267) (lf 963875879145439243) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1116998268758130752) (lf 7449600047) (lf 7449600047)) (node (lf 1695947) (lf 7231817312605183361044) (lf 1695947) (lf 1695947)) (lf 2039929)) (node (node (lf 14161207443) (lf 1116978477548830748) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 7453115184498247565320) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571222) (lf 8191237156723686408214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211553)) (node (node (lf 8043492070650799079562) (lf 15301738596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893935570974) (lf 6494019600652427411464) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 8634112179769926238370) (lf 972886377069330464) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473749))) (node (node (node (lf 1335431) (lf 1105992) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 963870383332311094) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 999876089398689804) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856929895) (lf 8781623064364780814404) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980976582794) (lf 963886874261880843) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124826914795126800) (lf 1026940568519524424) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 7305766418486741418004) (lf 6107619411) (lf 6107619411)) (lf 991345)) (node (node (lf 14295474325) (lf 117659824472116) (lf 14295474325) (lf 14295474325)) (node (lf 9076626847213796245654) (lf 675614713043927048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040025) (lf 7305649328194964455450) (lf 2040025) (lf 2040025)) (lf 3309867)) (node (node (lf 1302559) (lf 864785693971841068) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 8191183105831576469512) (lf 1581121) (lf 1581121)) (node (lf 127558718357668) (lf 7969876235535350530084) (lf 127558718357668) (lf 127558718357668)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 981879282806915083) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1026922976333332538) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291233317385855918090) (lf 6789194529629104635916) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7584161841)) (node (node (lf 1433739) (lf 1117019160754192486) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 9150611993433217990732) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 7010456384819777716246) (lf 48933972254741) (lf 48933972254741)) (lf 3326217)) (node (node (lf 100615985488019) (lf 12483166266) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 7453178234893030866952) (lf 1531963) (lf 1531963)) (node (lf 120410617757850) (lf 8560172040397571784730) (lf 120410617757850) (lf 120410617757850)) (lf 3277113)) (node (node (lf 14966841503) (lf 9150638997438796218412) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 7969903241739952013320) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 8560262118987189125158) (lf 131407143526599) (lf 131407143526599)) (lf 3506539))) (node (node (node (lf 188423) (lf 100064887177270) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 105560633049152) (lf 95119232770189) (lf 95119232770189)) (node (lf 182524098199620) (lf 8560181039900245147660) (lf 182524098199620) (lf 182524098199620)) (lf 8121147495)) (node (node (lf 9731940489) (lf 864776895194464284) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 1053967664647323748) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 7231871356900223533078) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 972878684649324680) (lf 15704342600) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1532085) (lf 6272631650169745866760) (lf 1532085) (lf 1532085)) (node (lf 14967070879) (lf 1044928579017981984) (lf 14967070879) (lf 14967070879)) (lf 3260743)) (node (node (lf 11476983971) (lf 1116991671688036404) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 7453151215494289850380) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498697) (lf 8191183127821809025072) (lf 57731273498697) (lf 57731273498697)) (lf 3408249)))) (node (node (node (node (lf 286731) (lf 11543830572) (lf 286731) (lf 286731)) (node (lf 1026919682161262724) (lf 864791188845625398) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 7305604284502109274124) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545428901930) (lf 7969876249829001691198) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1400971) (lf 105562176880704) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 1035940071326974024) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 747678904554356756) (lf 13893198023) (lf 13893198023)) (lf 136904835801273)) (node (node (lf 1220629) (lf 11543314476) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 5534689829625983565832) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 8560181045397803286550) (lf 48934106603593) (lf 48934106603593)) (lf 3326241)) (node (node (lf 1286173) (lf 15704391786) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 7453250292487068925960) (lf 12953575611) (lf 12953575611)) (node (lf 57731139018789) (lf 7969741127546529169444) (lf 57731139018789) (lf 57731139018789)) (lf 3408215))) (node (node (node (lf 1597579) (lf 14630838362) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9150611981338590085174) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 7969732107153134878732) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503521126143398363182) (lf 8560262136579375169606) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647185) (lf 116555749425163) (lf 647185) (lf 647185)) (node (lf 105564995961004) (lf 1053967664244621384) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586579) (lf 7453376399873705295892) (lf 6107586579) (lf 6107586579)) (lf 3187075)) (node (node (lf 117110136283269) (lf 102266795671606) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279136309) (lf 6789077433839769534472) (lf 66524279136309) (lf 66524279136309)) (node (lf 50033349713947) (lf 7969741122048971030554) (lf 50033349713947) (lf 50033349713947)) (lf 3178801)) (node (node (lf 6375612447) (lf 981879282807144492) (lf 6375612447) (lf 6375612447)) (node (lf 4362592305) (lf 7969849198544423469064) (lf 4362592305) (lf 4362592305)) (node (lf 57731273252903) (lf 7305739406784581795878) (lf 57731273252903) (lf 57731273252903)) (lf 3391845))) (node (node (node (lf 9463472261) (lf 1116987273641295879) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 1116994970222919738) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410282221763) (lf 8191147079233580695564) (lf 120410282221763) (lf 120410282221763)) (lf 811091)) (node (node (lf 1695879) (lf 94568469331996) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 9150611997831264501844) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 8191048005539336503318) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260685)) (node (node (lf 12416376981) (lf 116561118134336) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814629418) (lf 747672307484590088) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312102422495262) (lf 8560262112390119358490) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 3473723)) (node (node (lf 1297071879269629968) (lf 9150404814656219037748) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 13624729795) (lf 8560289124092278980616) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 7453277332776530870314) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))) (node (node (node (lf 1237127) (lf 954865381221548043) (lf 1237127) (lf 1237127)) (node (lf 11611185293) (lf 954868681635692608) (lf 11611185293) (lf 11611185293)) (node (lf 13758980293) (lf 675621310113693716) (lf 13758980293) (lf 13758980293)) (lf 7986798647)) (node (node (lf 1187977) (lf 954848888547246108) (lf 1187977) (lf 1187977)) (node (lf 12148056213) (lf 1117021358502314090) (lf 12148056213) (lf 12148056213)) (node (lf 119311441748167) (lf 6789194535126662774806) (lf 119311441748167) (lf 119311441748167)) (lf 3326231)) (node (node (lf 50031738724379) (lf 125358016593996) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581229) (lf 7305649318299359805448) (lf 1581229) (lf 1581229)) (node (lf 6913040483) (lf 972874282441244704) (lf 6913040483) (lf 6913040483)) (lf 3408201)) (node (node (lf 15235113123) (lf 954862084565925940) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289221) (lf 8781316788803793485836) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 7453367408067613327408) (lf 66528037642341) (lf 66528037642341)) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 12080734260) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 9150449851752004452406) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 963883583311200390) (lf 747674506507845644) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 131407411765419) (lf 8560181067388035842110) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42333143932933) (lf 112159246352456) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226791) (lf 981901273039798344) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 882786895388737556) (lf 16040714439) (lf 16040714439)) (lf 16577847519)) (node (node (lf 10182836931262867980292) (lf 125355869110316) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642841239) (lf 6493920521460625080328) (lf 105015642841239) (lf 105015642841239)) (node (lf 1549304248486510664) (lf 747682203089240090) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3227943)) (node (node (lf 18143888187405) (lf 8486313016404165951532) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 7305703361494888349704) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425541) (lf 8560054952304818077732) (lf 128108474425541) (lf 128108474425541)) (lf 3391835))) (node (node (node (lf 7158066364012550996100) (lf 1138800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1116992771199991862) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101532535098123534344) (lf 7453232280287582666764) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943823) (lf 8781695123058330501190) (lf 16040943823) (lf 16040943823))) (node (node (lf 647215) (lf 117657073221718) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 1117019159478976584) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 8191264177221939052564) (lf 14295916691) (lf 14295916691)) (lf 3285391)) (node (node (lf 10256777031044682629126) (lf 125356540198966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12416639157) (lf 7969669054559328321544) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 6789194537325686030362) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309873)) (node (node (lf 4228112407) (lf 9150503889449974857772) (lf 4228112407) (lf 4228112407)) (node (lf 12953575609) (lf 7969876220142187741192) (lf 12953575609) (lf 12953575609)) (node (lf 108203214782563847118798918) (lf 8560145025396877279270) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539301))) (node (node (node (lf 10000375941) (lf 981883680853491723) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1116994970223247418) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509461699) (lf 8191183108030599725068) (lf 129206509461699) (lf 129206509461699)) (lf 2023651)) (node (node (lf 7600842271574581133446) (lf 136349911810076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1482805) (lf 9150611998930776129622) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 855766396733489174) (lf 119311307415701) (lf 119311307415701)) (lf 3211535)) (node (node (lf 14564139159) (lf 128655746220096) (lf 14564139159) (lf 14564139159)) (node (lf 12819325107) (lf 855758700152094728) (lf 12819325107) (lf 12819325107)) (node (lf 14967070935) (lf 855774093314916384) (lf 14967070935) (lf 14967070935)) (lf 3244351)) (node (node (lf 2885984291) (lf 8633941016587685855284) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 6051198665889813790732) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 7305793452179133595690) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359091))) (node (node (node (lf 1188959098322862084) (lf 1035930175722176523) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 981890279399964736) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 7231799298206673846292) (lf 112713499443340) (lf 112713499443340)) (lf 16712130775)) (node (node (lf 1812111379) (lf 1116978477548503068) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 630578716770140168) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311441649815) (lf 7231952421693516349462) (lf 119311441649815) (lf 119311441649815)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 14227996756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1417373) (lf 6494001586253917896712) (lf 1417373) (lf 1417373)) (node (lf 15772459235) (lf 1044936275599491104) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 55528894341157) (lf 981883682330198068) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 6493929530858903093260) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13282160193960349040712) (lf 7969885249331675054128) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 94567060045835)))) (node (node (node (node (lf 1204357) (lf 12483387450) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 918834387058524214) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486466157489704943750) (lf 855760899175350284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857655943338) (lf 8781541999571487998020) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000834017446539126980612) (lf 954875280248963148) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 1117009263874179144) (lf 62125695688749) (lf 62125695688749)) (node (lf 13826097296) (lf 7305658332095684329492) (lf 13826097296) (lf 13826097296)) (lf 16510730430)) (node (node (lf 12147925139) (lf 136350985551916) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 7305577260705321746440) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885015) (lf 882790193923620890) (lf 16711885015) (lf 16711885015)) (lf 3162411)) (node (node (lf 10537361557) (lf 819749697698054188) (lf 10537361557) (lf 10537361557)) (node (lf 12819325087) (lf 7010591485112017682440) (lf 12819325087) (lf 12819325087)) (node (lf 127558718603460) (lf 8560081973902582349860) (lf 127558718603460) (lf 127558718603460)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 837764092583575563) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 918836583665827898) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979623499) (lf 7305676342096147333132) (lf 58829979623499) (lf 58829979623499)) (lf 1076488969238724782)) (node (node (lf 1302673) (lf 1117018061242564708) (lf 1302673) (lf 1302673)) (node (lf 3557187619) (lf 954875278705459276) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 8781695095570539806740) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 12282159251) (lf 136351656640566) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184565) (lf 6493947543058389352456) (lf 136902151184565) (lf 136902151184565)) (node (lf 120410684874907) (lf 7305739400187512029210) (lf 120410684874907) (lf 120410684874907)) (lf 3473717)) (node (node (lf 12819095707) (lf 9150548925446248644652) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 7453376393276635529224) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 8560172046994641551398) (lf 131407277777063) (lf 131407277777063)) (lf 3359083))) (node (node (node (lf 13221666949) (lf 1116991671687872519) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 981890277923422272) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634004080183119200394) (lf 7305793435686459179020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1859763)) (node (node (lf 3288473613) (lf 810733702350274588) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 1117010363386036310) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 118761551593620) (lf 999881586956828694) (lf 118761551593620) (lf 118761551593620)) (lf 3326223)) (node (node (lf 14564139145) (lf 14227767368) (lf 14564139145) (lf 14564139145)) (node (lf 105015911276699) (lf 972852292208558088) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827031) (lf 891803990382395424) (lf 1827031) (lf 1827031)) (lf 3547567)) (node (node (lf 11208532131) (lf 954862082686779444) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 6789068428839538032652) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 8560262121186212380714) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506547))) (node (node (node (lf 1188989885118226438) (lf 105557948629003) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 4228243499) (lf 1035933474928508992) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 6125012668180596998164) (lf 7449731147) (lf 7449731147)) (lf 2023607)) (node (node (lf 12013707411) (lf 9150548916650155622428) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 6493884492663606050824) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 8191210135125922136086) (lf 122609976533143) (lf 122609976533143)) (lf 3473693)) (node (node (lf 120407194820755) (lf 126458467762266) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244527) (lf 7305658325498614562824) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 972885277557686304) (lf 15504007363) (lf 15504007363)) (lf 3490125)) (node (node (lf 10773348927598900822020) (lf 9150611980239078457396) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276964839556) (lf 8191029985643268849676) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638249700) (lf 7305793459875714990136) (lf 15638249700) (lf 15638249700)) (lf 837755296490422283))))) (node (node (node (node (node (lf 286725) (lf 1035913683047514123) (lf 286725) (lf 286725)) (node (lf 810742502000967812) (lf 1116991671688364084) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687899719) (lf 6789095450437302304780) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 8560181064089500958776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 981890277923356683) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 954875276826345544) (lf 11879702699) (lf 11879702699)) (node (lf 1695943) (lf 7305604288900155785236) (lf 1695943) (lf 1695943)) (lf 8121032793)) (node (node (lf 12013756563) (lf 98967589650476) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 7969624018563054534664) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 8560172038198548529174) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244321)) (node (node (lf 8043618172539944263818) (lf 136354743648356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732417495893935505438) (lf 6789167505832317108232) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1876069) (lf 1044943972181000224) (lf 1876069) (lf 1876069)) (lf 3490133))) (node (node (node (lf 1597575) (lf 1138760) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 9150548930943806783542) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 6125057699778824273932) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143666995246) (lf 8560289157077627813956) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7527046286980775231620) (lf 981901273039798283) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678096) (lf 1035947767908483144) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151171) (lf 7305793440084505690132) (lf 5839151171) (lf 5839151171)) (lf 991297)) (node (node (lf 12147925125) (lf 125356405981236) (lf 12147925125) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 6051207670890045292552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 8560027925209495666714) (lf 1794139) (lf 1794139)) (lf 3375405)) (node (node (lf 2214846491) (lf 9150449846254446313516) (lf 2214846491) (lf 2214846491)) (node (lf 35738356228145) (lf 7231979435594699227144) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892455) (lf 7969885242734605287460) (lf 1892455) (lf 1892455)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 1035922479140667403) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 1035930175722291258) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 7231916387398939181068) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974947)) (node (node (lf 1695883) (lf 1117021359777448042) (lf 1695883) (lf 1695883)) (node (lf 12148170899) (lf 1117004865827897420) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522516036) (lf 7231817313704694988822) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3178765)) (node (node (lf 118209782145171) (lf 136351925076026) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576115739) (lf 7969687068957837836296) (lf 34638576115739) (lf 34638576115739)) (node (lf 999919527894007962) (lf 7453376403172240179226) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359035)) (node (node (lf 999903581552459926) (lf 1116987273641852972) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624713411) (lf 8560199052099731406856) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 8560289140584953397286) (lf 131407143526567) (lf 131407143526567)) (lf 3539307))) (node (node (node (lf 319495) (lf 1116992772475125814) (lf 319495) (lf 319495)) (node (lf 11611234445) (lf 1116998268757803072) (lf 11611234445) (lf 11611234445)) (node (lf 182524098199564) (lf 7969903243938975268876) (lf 182524098199564) (lf 182524098199564)) (lf 8121147479)) (node (node (lf 11879456909) (lf 864776897878818844) (lf 11879456909) (lf 11879456909)) (node (lf 12416622757) (lf 9150639028225121796196) (lf 12416622757) (lf 12416622757)) (node (lf 52232641372183) (lf 7969741119849947774998) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 118759605059720) (lf 917576) (lf 118759605059720) (lf 118759605059720)) (node (lf 1532077) (lf 6493992579054663139336) (lf 1532077) (lf 1532077)) (node (lf 1827033) (lf 828759092217905184) (lf 1827033) (lf 1827033)) (lf 3293511)) (node (node (lf 12013854883) (lf 918833287546896436) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 7969660049559096819724) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 8560118009296671146032) (lf 66528037642343) (lf 66528037642343)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 11543863340) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 8412580088802280210486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 7453178237092054122508) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 8191237178713918963774) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 105562445316160) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 112157702848584) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 765693303332274196) (lf 14966972619) (lf 14966972619)) (lf 136905708339416)) (node (node (lf 46731190509587) (lf 112161729380396) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669479) (lf 5682263782215928414216) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 8560262110191096102934) (lf 66526426882133) (lf 66526426882133)) (lf 3195173)) (node (node (lf 18143888236565) (lf 136355146301546) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 7969759126551875895304) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603338648727339076) (lf 7305676355290286866468) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424599))) (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 1035927977370370102) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 8560027917512914272268) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 8781623065464292442182) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 981902375571374166) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 125351842578504) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430150867) (lf 7969885233938512265236) (lf 14430150867) (lf 14430150867)) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 105565330604086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023607) (lf 7231799291609604079624) (lf 66524816023607) (lf 66524816023607)) (node (lf 1558297154224275530) (lf 6494019610548032061466) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211569)) (node (node (lf 2080595991) (lf 1026915279751938092) (lf 2080595991) (lf 2080595991)) (node (lf 4362592289) (lf 8191210127429340741640) (lf 4362592289) (lf 4362592289)) (node (lf 61029808365607) (lf 7969822193439333613606) (lf 61029808365607) (lf 61029808365607)) (lf 3424613))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 963872582355566650) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 8560081960708442816524) (lf 129206375243971) (lf 129206375243971)) (lf 811059)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1117009263874408532) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 738672804677025814) (lf 119311307530437) (lf 119311307530437)) (lf 3293453)) (node (node (lf 14563860629) (lf 117660629778496) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814629402) (lf 765686706262507528) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1576312102422429726) (lf 747687700647411744) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3506491)) (node (node (lf 1297071879269613584) (lf 837768494254080052) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 14161600707) (lf 5534689831825006821388) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 7969786166841337839658) (lf 131407143297191) (lf 131407143297191)) (lf 3309935))) (node (node (node (lf 1368199) (lf 963872580610506763) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 9150539929242110165056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13758980237) (lf 6051207677487115059220) (lf 13758980237) (lf 13758980237)) (lf 7986667575)) (node (node (lf 1450129) (lf 981870486714122268) (lf 1450129) (lf 1450129)) (node (lf 828761849185206420) (lf 5460866824533992112136) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881991) (lf 7231916392896497319958) (lf 122610110881991) (lf 122610110881991)) (lf 3162395)) (node (node (lf 50031738740763) (lf 13691125836) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581213) (lf 7453223270889304653832) (lf 1581213) (lf 1581213)) (node (lf 7181475939) (lf 1044931877552914464) (lf 7181475939) (lf 7181475939)) (lf 3457353)) (node (node (lf 8338730055520019054755) (lf 9150539922645040398388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311429) (lf 5682272791614206427148) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227529) (lf 7969876242132420296752) (lf 62129454227529) (lf 62129454227529)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214919222) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 954863182198407222) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035941177349128326) (lf 765688905285763084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 8560262132181328658494) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 42334217805837) (lf 125353386082376) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 1026937269984591944) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 891794094777696276) (lf 16040845519) (lf 16040845519)) (lf 16577847487)) (node (node (lf 10182981046450943836164) (lf 126455380754476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 100617327796375) (lf 6789068426640514777096) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 765696601867157530) (lf 14564384981) (lf 14564384981)) (lf 3260711)) (node (node (lf 1279039888305635348) (lf 810742498443296812) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309471) (lf 7453277314084833198088) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108474425509) (lf 7231916400593078714404) (lf 128108474425509) (lf 128108474425509)) (lf 3440987))) (node (node (node (lf 1089541) (lf 16644104312) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 864793387868880954) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 7969741114352389636108) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 8560262138778398425162) (lf 16040943791) (lf 16040943791))) (node (node (lf 81605370723245044590002182) (lf 1117010364392734806) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 128650377510984) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 8191327227616722354196) (lf 14698602707) (lf 14698602707)) (lf 3318163)) (node (node (lf 10256777044238822162438) (lf 126456051843126) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953526455) (lf 8191029983444245594120) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066955) (lf 7231916395095520575514) (lf 122610245066955) (lf 122610245066955)) (lf 3375413)) (node (node (lf 6375596055) (lf 954857686519414828) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 8191237149027105013768) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643271) (lf 7305793449980110340134) (lf 128108608643271) (lf 128108608643271)) (lf 3359079))) (node (node (node (lf 11074117765) (lf 1035926877187244043) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 918839882200711232) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314800843) (lf 8560117989505461846028) (lf 129207314800843) (lf 129207314800843)) (lf 2023635)) (node (node (lf 1187857) (lf 774704905331245084) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869924) (lf 1035945569556414550) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 118761551708356) (lf 882787994900365334) (lf 118761551708356) (lf 118761551708356)) (lf 3244303)) (node (node (lf 12416360585) (lf 12885819456) (lf 12416360585) (lf 12416360585)) (node (lf 12819325099) (lf 882780298318970888) (lf 12819325099) (lf 12819325099)) (node (lf 14967070927) (lf 891802890870751264) (lf 14967070927) (lf 14967070927)) (lf 3277119)) (node (node (lf 3422855203) (lf 864790092018352180) (lf 3422855203) (lf 3422855203)) (node (lf 1613893) (lf 6124985642184786214924) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 7969876238833885413418) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 1053944576715079738) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 9150566950839874437184) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 7305586274501646270484) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 1812127763) (lf 9150503880653881835548) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 6051162634893771505672) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 7453313350578433622038) (lf 122609976631495) (lf 122609976631495)) (lf 3293467)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (node (lf 864793395117523100) (lf 6789149491433807593480) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15369789635) (lf 891817184522125344) (lf 15369789635) (lf 15369789635)) (lf 3260747)) (node (node (lf 55528357404677) (lf 9150566944242804670516) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026932878448541828) (lf 7231799293808627335180) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835916005) (lf 8560181059691454447664) (lf 136904835916005) (lf 136904835916005)) (lf 112159246352395)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 954863184077553718) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 882782497342226444) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207784521898) (lf 8560199085085080240196) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 6346382602072256233604) (lf 1026932874287022156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 981902372551442504) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 7305703368091958116372) (lf 1728595) (lf 1728595)) (lf 16510599358)) (node (node (lf 14295408787) (lf 100067638165556) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 8191020976244990836744) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885013) (lf 891797393312579610) (lf 16711885013) (lf 16711885013)) (lf 3195179)) (node (node (lf 10537361549) (lf 9150404810258172526636) (lf 10537361549) (lf 10537361549)) (node (lf 12819292335) (lf 7231952413996934955016) (lf 12819292335) (lf 12819292335)) (node (lf 127558718603428) (lf 7231952429390097743908) (lf 127558718603428) (lf 127558718603428)) (lf 3162463))) (node (node (node (lf 4630585349) (lf 864785695515344940) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 954865381221662778) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979639883) (lf 7453250294686092181516) (lf 58829979639883) (lf 58829979639883)) (lf 7584211049)) (node (node (lf 1433745) (lf 126452897808486) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 9150539935839179931724) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 693636808134836246) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 14429642899) (lf 105565599039546) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 6789095448238279049224) (lf 16711622837) (lf 16711622837)) (node (lf 122060489244874) (lf 8191183115727181119514) (lf 122060489244874) (lf 122060489244874)) (lf 3506485)) (node (node (lf 14966579355) (lf 981879284283686956) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 7969885227341442498568) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 7969885243834116915238) (lf 135805324288199) (lf 135805324288199)) (lf 3391851))) (node (node (node (lf 13221798021) (lf 1116991672963498036) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1026926274868215872) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478226456714) (lf 7969876222341210996748) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1728691)) (node (node (lf 2214731785) (lf 9150395794262824747036) (lf 2214731785) (lf 2214731785)) (node (lf 101716973740197) (lf 9150612001129799385178) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1044917583901622294) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 101165137297544) (lf 14362001480) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015911211163) (lf 999873890375434248) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 972868784883023904) (lf 1827023) (lf 1827023)) (lf 3162439)) (node (node (lf 11476967587) (lf 963869282075738164) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 7010429357724455305228) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 7231952435987167510576) (lf 1908841) (lf 1908841)) (lf 3539315))) (node (node (node (lf 79174032212100) (lf 105562444988480) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449468971) (lf 9150620994035402981440) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 6272586620770541846548) (lf 6375989319) (lf 6375989319)) (lf 16577781975)) (node (node (lf 14161191059) (lf 981870488190664732) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161703) (lf 6789032397843495747592) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116066455) (lf 8560145016600784257046) (lf 135804116066455) (lf 135804116066455)) (lf 3490077)) (node (node (lf 120409073901723) (lf 14630649946) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148511) (lf 7453232278088559411208) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 999906875724562464) (lf 15504007331) (lf 15504007331)) (lf 3375445)) (node (node (lf 125905692565667) (lf 1035926877858742324) (lf 125905692565667) (lf 125905692565667)) (node (lf 47833655337027) (lf 693631310576697356) (lf 47833655337027) (lf 47833655337027)) (node (lf 136355080093924) (lf 7969876246530466807864) (lf 136355080093924) (lf 136355080093924)) (lf 864776894657298443))))) (node (node (node (node (node (lf 548869) (lf 85769423388683) (lf 548869) (lf 548869)) (node (lf 1026919682631049378) (lf 837769593765707830) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98530627489893313900199942) (lf 7010456379322219577356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098570) (lf 8560262128882793775160) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 1026926274868150283) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 981896874993221704) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 8191048004439824875540) (lf 1827023) (lf 1827023)) (lf 8121032761)) (node (node (lf 14161240211) (lf 100067101294636) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 8190984947447971807240) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 7969885235038023893014) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277089)) (node (node (lf 8043618171440365453450) (lf 15435956326) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11732417495893667069982) (lf 7231889363602151653384) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 57731139264581) (lf 1044953867785797664) (lf 57731139264581) (lf 57731139264581)) (lf 3539285))) (node (node (node (lf 1204363) (lf 14227767307) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652230) (lf 981884781841825846) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 6493992581253686394892) (lf 57729259986953) (lf 57729259986953)) (node (lf 110620845065368920025317422) (lf 8781695121958818873412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 1026937272333533268) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 119854284357704) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 8191237155624174780436) (lf 5839151123) (lf 5839151123)) (lf 925761)) (node (node (lf 14295408773) (lf 12080513076) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 6124994647185017716744) (lf 1515577) (lf 1515577)) (node (lf 52232909905995) (lf 6272640667264605274138) (lf 52232909905995) (lf 52232909905995)) (lf 3457325)) (node (node (lf 2214846487) (lf 918828887084433452) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228129) (lf 7305766411889671651336) (lf 35738356228129) (lf 35738356228129)) (node (lf 61029942616135) (lf 7305703377987562766374) (lf 61029942616135) (lf 61029942616135)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 94567060602924) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695816810634) (lf 1053944574500208698) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410416455883) (lf 7305703363693911605260) (lf 120410416455883) (lf 120410416455883)) (lf 974931)) (node (node (lf 1302663) (lf 136347495825419) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 9150548947436481200212) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 7305604289999667413014) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195149)) (node (node (lf 7896026205551422750854) (lf 12885491776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 8559982879317617229832) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 7969885237237047148570) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 10625612834976808796176) (lf 7896026217641687826484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161584323) (lf 8560262102494514708488) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 8781650069469870669862) (lf 127008828350631) (lf 127008828350631)) (lf 3162479))) (node (node (node (lf 581639) (lf 864793387331960843) (lf 581639) (lf 581639)) (node (lf 11879686309) (lf 918839884616663104) (lf 11879686309) (lf 11879686309)) (node (lf 1495237412451287052) (lf 8781695091172493295628) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8121147447)) (node (node (lf 1187981) (lf 9150449837458353291292) (lf 1187981) (lf 1187981)) (node (lf 12416622741) (lf 1117018059967430756) (lf 12416622741) (lf 12416622741)) (node (lf 103367511432038939215151174) (lf 8191102048734865047574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 118759605043336) (lf 16643981384) (lf 118759605043336) (lf 118759605043336)) (node (lf 1532061) (lf 6789140484234552836104) (lf 1532061) (lf 1532061)) (node (lf 1818840) (lf 882802288551657504) (lf 1818840) (lf 1818840)) (lf 3342663)) (node (node (lf 15235080355) (lf 9150503893848021368884) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 8191020978444014092300) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243913) (lf 7305766433879904206896) (lf 62129454243913) (lf 62129454243913)) (lf 3473785)))) (node (node (node (node (lf 286739) (lf 12080701492) (lf 286739) (lf 286739)) (node (lf 1026919682631049348) (lf 8633941017687197483062) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768159698950) (lf 8559982881516640485388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 8560172060188781084734) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 1116998268757737483) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 1117004865827602504) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 828743699054985236) (lf 16040714443) (lf 16040714443)) (lf 136905708339384)) (node (node (lf 46731190509573) (lf 116559775957036) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669463) (lf 666607513789169672) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 8560289131788860375062) (lf 66526426882121) (lf 66526426882121)) (lf 3162407)) (node (node (lf 18143888236557) (lf 16643981424) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 7010555456314998652936) (lf 12953575607) (lf 12953575607)) (node (lf 1603338648727339044) (lf 7453250307880231714852) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3277145))) (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 1053942375879884854) (lf 58827831894059) (lf 58827831894059)) (node (lf 57730333745161) (lf 6272640659568023879692) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943847) (lf 8560289158177139441734) (lf 16040943847) (lf 16040943847))) (node (node (lf 385055) (lf 1035945568885194763) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 1117018059967332424) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 8191246162823429537812) (lf 14698586323) (lf 14698586323)) (lf 3227907)) (node (node (lf 1237015) (lf 12214403126) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 7305586267904576503816) (lf 66524816023605) (lf 66524816023605)) (node (lf 1558297154224275482) (lf 6789167515727921758234) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244337)) (node (node (lf 4228112411) (lf 94565516771372) (lf 4228112411) (lf 4228112411)) (node (lf 35737953509409) (lf 7305793433487435923464) (lf 35737953509409) (lf 35737953509409)) (node (lf 65428391780423) (lf 8560118003799113007142) (lf 65428391780423) (lf 65428391780423)) (lf 3457381))) (node (node (node (lf 11074084997) (lf 819754091852234763) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 9150548933142830039098) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 7305739392490930634764) (lf 129207314784459) (lf 129207314784459)) (lf 679987)) (node (node (lf 1695903) (lf 116558702215196) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 981902374027870294) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530389) (lf 747680004065984534) (lf 119311307530389) (lf 119311307530389)) (lf 3326221)) (node (node (lf 12416376969) (lf 119859653066816) (lf 12416376969) (lf 12416376969)) (node (lf 1414164371814563866) (lf 792708304429383688) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1576312102153994270) (lf 765702099425329184) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3522875)) (node (node (lf 1335331) (lf 9150422829054728552500) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 5682263784414951669772) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 8560081977201117233194) (lf 135805189808295) (lf 135805189808295)) (lf 3342703))) (node (node (node (lf 1630343) (lf 981886979388424203) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 963875880890449984) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 6124994653782087483412) (lf 112713566560397) (lf 112713566560397)) (lf 2040055)) (node (node (lf 1204243) (lf 1026906483658915868) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 5534653800828964536328) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 7305703369191469744150) (lf 122610110881943) (lf 122610110881943)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 136353133035596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482925) (lf 7969732104954111623176) (lf 1482925) (lf 1482925)) (node (lf 7181492323) (lf 891813885987192864) (lf 7181492323) (lf 7181492323)) (lf 3162443)) (node (node (lf 1351717) (lf 963869283820683316) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 675616912067182604) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 8191237171017337569328) (lf 66527500738633) (lf 66527500738633)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 12214255627) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 100063074910262) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035945575395639430) (lf 792710503452639244) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130857656139978) (lf 7969885260326791331908) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 80999653353768227677749252) (lf 9329049672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1035944469373550664) (lf 16040583343) (lf 16040583343)) (node (lf 1695949) (lf 999880487445200916) (lf 1695949) (lf 1695949)) (lf 16040845503)) (node (node (lf 10182981059645083369476) (lf 128654404042796) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 7010429355525432049672) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 828746997589868570) (lf 16711885015) (lf 16711885015)) (lf 3309863)) (node (node (lf 1279038238836817932) (lf 9150395803058917769260) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325111) (lf 7969786148149640167432) (lf 12819325111) (lf 12819325111)) (node (lf 125909316706469) (lf 7305703376888051138596) (lf 125909316706469) (lf 125909316706469)) (lf 3473755))) (node (node (node (lf 872488965) (lf 16643981323) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 864793390553235514) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081294923) (lf 8191102043237306908684) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 8781695132953935151192) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187979) (lf 1035947767908483083) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 1117021358502264904) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 8560262109091584475156) (lf 14430134467) (lf 14430134467)) (lf 3383707)) (node (node (lf 10256777044239291965446) (lf 128655075131446) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 8559964864919107715080) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 7305703371390492999706) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 6375858207) (lf 9150539918246993887276) (lf 6375858207) (lf 6375858207)) (node (lf 12953526449) (lf 8560172030501967134728) (lf 12953526449) (lf 12953526449)) (node (lf 128108608643239) (lf 7969876236634862157862) (lf 128108608643239) (lf 128108608643239)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 98963563118599) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 954868679756546112) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 7305766414088694906892) (lf 129207314768067) (lf 129207314768067)) (lf 2023603)) (node (node (lf 1140957193) (lf 9150359765465805717532) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869908) (lf 1053959968065929302) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 118761551708308) (lf 891795194289324054) (lf 118761551708308) (lf 118761551708308)) (lf 3260687)) (node (node (lf 14563844233) (lf 136352327729216) (lf 14563844233) (lf 14563844233)) (node (lf 12819325083) (lf 891787497707929608) (lf 12819325083) (lf 12819325083)) (node (lf 1827035) (lf 792724797103849504) (lf 1827035) (lf 1827035)) (lf 3309887)) (node (node (lf 6644080675) (lf 9150449850652492824628) (lf 6644080675) (lf 6644080675)) (node (lf 42336097181763) (lf 6272559594774731063308) (lf 42336097181763) (lf 42336097181763)) (node (lf 9076843046387410583718) (lf 8560172049193664806954) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424627))) (node (node (node (lf 9740205138888510980100) (lf 102263910432826) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 1026926275673751616) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 8559964871516177481748) (lf 5302214727) (lf 5302214727)) (lf 2023655)) (node (node (lf 10134659219) (lf 9150539909450900865052) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 6124949611188743929864) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 7969822184643240591382) (lf 118211661586583) (lf 118211661586583)) (lf 3375389)) (node (node (lf 120407060603027) (lf 14362214486) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 7010510420318724866056) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1044939574134423584) (lf 15369789603) (lf 15369789603)) (lf 3342667)) (node (node (lf 10773132750418740527108) (lf 8486529193584326639668) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 7453160222693544607756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136355080093924) (lf 8560262124484747264048) (lf 136355080093924) (lf 136355080093924)) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 12885426187) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 9150539923744552026166) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 891789696731185164) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071985919098699946) (lf 8781560013969997512772) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7526974222789667537028) (lf 1117004867103031372) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672337) (lf 117655261069384) (lf 62125695672337) (lf 62125695672337)) (node (lf 5839167571) (lf 7305739396888977145876) (lf 5839167571) (lf 5839167571)) (lf 15973728446)) (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 8559955857719852957704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777877) (lf 972862187813208090) (lf 1777877) (lf 1777877)) (lf 3244331)) (node (node (lf 10537312397) (lf 837764096207568940) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 7305739390291907379208) (lf 12819292319) (lf 12819292319)) (node (lf 1044961022799544484) (lf 7305739405685070168100) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211615))) (node (node (node (lf 1409392645) (lf 954857684640038923) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715875) (lf 963872580610621498) (lf 129204361715875) (lf 129204361715875)) (node (lf 99739700883462732043010058) (lf 7969759128750899150860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856913457)) (node (node (lf 1695889) (lf 126451354222603) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 963882477960216652) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 6272586621870053474326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260681)) (node (node (lf 12282224791) (lf 12482838586) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 7231817306008113594376) (lf 16711688377) (lf 16711688377)) (node (lf 122060489244826) (lf 7305793443383040573466) (lf 122060489244826) (lf 122060489244826)) (lf 3522869)) (node (node (lf 12819095703) (lf 9150611975841031946284) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 8560181037701221892104) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 8191246172719034187814) (lf 135805324288167) (lf 135805324288167)) (lf 3441003))) (node (node (node (lf 1105927) (lf 981884780365135883) (lf 1105927) (lf 1105927)) (node (lf 11879686315) (lf 1035933474257174592) (lf 11879686315) (lf 11879686315)) (node (lf 8634058124478159274122) (lf 8560172032700990390284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 135255098540210)) (node (node (lf 3288473609) (lf 819740901605031964) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740181) (lf 1117012562409291866) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232775721031) (lf 7969732112650693017622) (lf 52232775721031) (lf 52232775721031)) (lf 3227925)) (node (node (lf 118757323341960) (lf 15301640264) (lf 118757323341960) (lf 118757323341960)) (node (lf 855786745484361882) (lf 1044909887320227848) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826975) (lf 1044926379994693664) (lf 1826975) (lf 1826975)) (lf 3211591)) (node (node (lf 12013838499) (lf 1026919677798449204) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 7231790286609372577804) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 7305739412282139934768) (lf 62129454243941) (lf 62129454243941)) (lf 3252619))) (node (node (node (lf 106507) (lf 954868679756480523) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 1053947873438023744) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 6789095454835348815892) (lf 7449731143) (lf 7449731143)) (lf 16577781943)) (node (node (lf 10403111059) (lf 9150611967044938924060) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855638) (lf 7231754255613330292744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 7305793441184017317910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522845)) (node (node (lf 120409073868947) (lf 136354072559706) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 7969741112153366380552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 1044942872669356064) (lf 15772442819) (lf 15772442819)) (lf 3391829)) (node (node (lf 125906229436579) (lf 9150620987438333214772) (lf 125906229436579) (lf 125906229436579)) (node (lf 56629748359235) (lf 6051225687487578062860) (lf 56629748359235) (lf 56629748359235)) (node (lf 16644907238) (lf 8191237175415384080440) (lf 16644907238) (lf 16644907238)) (lf 918820094950866972))))))
set_option maxRecDepth 524288 in
private def p27826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6347958ed48e4f1fac3a883868e2f1f4439347098e2e1e8c38481ca9f0b1fac3a883848e5b037c76a471d84ea03841d482a081c71cb438e404b8096038c7304f27835e019417d8f269f070ea40e54f818dd21d5c1c4441b80de106a7bfcee70ea53df677887578f461d5a7a1c0df1d7d3ace13f8065035e3d0c3898eb28deb1bd438b4f7b85ea3afa389c7130fbe1d4a3bbc7590eed1bb63f586ec826303c40984f79805e0fe27bbc089037a3b62789c1db0411394678982368daf022c72840b58dae02d279ac0651e693dd6011801d00f93dce0768f71890a034a76cc0ed0dcb121c06946b58d6a026a36ac061016a018436a87df0dca3b627b7c0831e153db617d86b29ed71d7435c475f8dde1d7a73bc0611ced3da603685c108313d9e2d987d50f6d3d2e1e08f4a9ecb01847b2407b80c201ea7b2c6b900f53b8677080b49ec709e47594f6181da3d727afc75f0ee31fb43b84f5d81160a14069445d811a1172771c70103951d8605a8ee302651b4605a86d10daa1fac3ef86b90ec201d4003840688bf023422f4f5b80da0a1c0694f0d9e1a072a7abc1af01023d5a7acc2fb1d7d3d5e07a8f5585f63c2a7a9c037013539de1528e771d653d4606f847d0b563d2203bc0b50daa1af403b46db8db602d27a7c06102653d3609f83209e9718142224f49884e1ac603086b09e8f1b4405a47ef9d6a08523eac7ef0faa19427a2c061007601ca7a1c34706fd3d0635e872e9e7f03741398ebe9e7b018401e842d00e93cee1d482a49e73068c05d80cd070e0e8c1584ebf80c23bc43d187170426003c0028ebe9de3018436086e91de13b8677082168eab1f2c3aa4f37849a0aa279ac0f5035a020c1a382fb02de3c9c77386f09d9b005405a8ecd0d591c8e3d187228ecf1d643b34f33876a0ac237ac7a30de93cc67508f188d6b1ad405a4f2f80aa098c796c1dd04091b4e36980b49d9f0d1c05a8ecf02dd3cae78681c68de7076c3794f2980b2076c1024f2781ea04c2119c34704653ab60368eac9e4b020c11947478fde1d1a791c06101ba069c0e381311dce1c12790c7230f461b3278fc28704413ab61438eac8f271fbc3c94f1d9dce1c7a36cc6d901691dfe3f7877e9e370ae416b4e7585720d3238dc71b1cea0a8278cc2b905a93c5e24480d29e2b0ba41024f0985723c22789c0b51d9a1c72788c7eb0e353c3e3ef87129e1b1c1435ec7df0d793b560328ed49e17018c05a8ee302713c2616a8e9b06991d163f887449e0f1c7439682a28d8f1fb43634eb98ca23ae43d44efb810601940ec8efb046a1c44782c7ed0e393b8677087129e07019477d4edf834a063c387c0b501321ad636887eb0d891aae38787170d561ad435c87651dbd3c0636a80b48d6302d436886d50d561ac435c87611dbf3b7c03b4eff8fbe1d8277ec7170f461d9277dc1d904293be61e084e5081d3bde03186b29deb262c11689429de7018c06f80b50da21b5435586b10d721b94778c073000604c2777c04f1cc11cb63f6872c9ddb018c0984eeb811a120c0694ee99dc602d2359c6b301693b9e3ef86e49dcb03841d78eb09dc71b94770c7df0da91ace35986d68e671ad43994edf800e1022370c7eb0dc13b76031803b01ba3b6e0398eaf816a3abc35c46f3852601b418382208dcf1f2c37946b38d661b9c0984ed984420bbc0984ebb9d761c3a76bc1ad02613b5601c80729da71fac38746ef8fda1bba3aec7eb0eb93b4605a8ecf8dde3b363f686d29d971bcc3e587749d9301941d78213038e1c3c3f587009d8f071c762c0b51d5e1c020c2c08903093b0e38081c89d831b9c3e587149d7f04c40398ebd8dc23aee3f586b88dbb1fb436e4eb98fe21f4a107c08b041d39a60468e689d6f1ad438b47bd8fde1ef275ac717016a1ad436c420f851e091a103c207003a083a0c4c08903113ace0ec8212831303fc0c44eb1854202d43958eaf8fd61b42756c1db04413aae036829303b6088a754c01f00620812753c0511cb53a9604481889d373a6c3a241e583ca079c32f4ea382820c8a0cac16b03293a863f187378fde1cda273c669080a139a74fc1df00651d063f887409d3b048c26b4e9b8fe21cd274cc4a1098d1f5e3eb86508f031f943c047918cde1a6a35bc6b70f2214b274bc52f069a3a563cc87a70e993a4e3be8e918fe21e42747c52f0ca21e543f287d68f131fc43c44e8d8df21ce63f287389d17128c2974e89851e090a743c28d04893a162858e83893e1312740c01b005e0fca62ecc5d04aa37b273fc1dd04c2090a73ec4fb09ea0422283c3cb0a0d39ee046848b0796117a73cc2a31cef1c3c73ac7eb0e5539ce3f587509ce301bc20a867d082539be3b18e6d8f961b9a2dec5b50b7a197a0f0c0c5019600ca0efc1df03c2197a735c06f0916104a734c48d08bd399e24a80d29ccb03f425f479d8fd61e72731c66f0d213986034807c9cbf19bc33b85f68a0f023424584588a03141c32a85009caf02341e28e569cbb121403783c30829396e03480eb00f9396603484850829395e235848308b1395624284129ca7080c0ff80329ca30a441234e4f83c6090a305c43b0c151eae3f787aa9c9b10ec2994e4b8b9a3902724c1070305391e32c86550bae174414a82209c8b12c425980329c870af41bc834a9c83078c14682289c7f128c2964e3d865a24e271dc4050861) (q (ReplayFast.packedGroup 6 0x410e15f82eca0830fa42d048c19d363c6a45fc7810e9122de2b98616915f113c29e48a982f214fa444c577006521ce2bb857500652116257853c869f22fc1a7879b0e9e1e5c38b808100fe020c439884504b20a74821888890e70204041836506de410242ac29d04b1201614b863a869f21cc45b88bf115e22a42ab808100fe230434e86a711120d3c1b4836d0e9a215440286fd208b04440cb48af917e23042ab84af0a7e14f445f869d0d3206ec14b848f0c76183c32f835b020a06041b686a7111121ce0408085207214c429988a90a8e127425188af0cf2145427f8e5d09a908f611e8618869f02040418377069e0e2c439504386c20da4820c87310aa40fe15c8350918319bc35188c0a07b15b4306503b891e18ea81cc4a10a6540de33c86a0a06b01943b28eff1d6e40ce780800b042940c6042847b0f4d40be00d8204a05b0f0c209502b80ae027a814c3470711409e1748059041540961e084272025408e03184e50fba39bc09c50218dc21b1280fc193012d407613a83a906fd406e01e80df085a01d280cc5790c2d405e13a83a90db21d5c1bf5015807a1084809c40920233dac03a4de99bda37cc2158de89bdb10842128deca01f0a24806c3b51fcd402e244863aa01302242ae855701a600840c150078a6e3922802c0e920070144730500183660bec7764553896a154c29e4fff828e13bc0b34ffd89f63eca7fdc181030a041c29e4f07849e074c7834ff981a2126a7cfc27903b20d1c17d8f9e9fef13742a74ed58b023b522e4c5c30b92197a2c1c5830cbd3fd633d86989fe70f3c1e6865e9d9f020c13d8ece9ca3020c13d83471ca13fc67d2834a9fdf1e842a74fed890a105278ecf1d046d3e7e7cf82369fd7062c16981129fd307447a28ebb04253f9e07682b09fcb124420d4fe380d606fc0694fe18cf2156c34e4fdf8c661a62761c6e11d853f7600c8e609fb715cc2cd4fd985160ab27ebc2f11d653f561e185b908293f4e29281729fa3070c1d04fcf8512070c76c4e678386399a7e6c5790c393f2e7a9807281ef03dc0a34f89837e01ac7c44fc98b4a10527e3c1c901323f1636387029f873d3c1fb4fc185ea3b5a7dfc31b0626197a733c2971ccd3ede2488fb69f7b15cc30e4fbb8dbe1b227dcc18f03913ede27d84189f6b0f0c2768fb38922104a7d8c2b906953c861288f209f5f13ec20942dd85ba082a7d6c1331d8208627a9cf530d7d3eae01883f49f53077c1044e7984e616a431f8e7904293e9e27281389f4b1d3c3284f9d9f3a0e827d1c34307413e8626e85a508353e7e78a871e9f3b0a5c34c4f9b852e3e6624980d29e0f09c478382349f2f039c04e4f958b320fda7c9c34307460e827c8cf3b0d913e3e35e807a9e1b3c340394f7381ce11c40504f57812e3d4c3654f21812e3c8411a4f538e0e072238dc083049e074c38d4f5185461a9c1504f4f87920f1c32f4f4b80e63af476b4f478cf2156c34c47418e821cd279fceb70d8201ca79dc6bd00e53c567878f629dfb1a2c2ff4efb875206a40e54ef99dfa102236ac06d0da93b260708ec88e3709c438d46b580fe1ad23f7c0650fdd3b860328ee09dbf036476f4edd84e63d4273bc2731ced1aae03386aa8fe3069c76e4233810608ca3f6c2751e751fae0428f4a8fcb12042a847df84fe3d5a3eec4791df104c60d3813080fb01bc03e47db80de3dca3ebc1a71e9d1f460d38f3e8f9f01fc7a947cd84f23bea3e5c0591e2901ce030807280f3018403c407580c201d20b7c08102dd084e0328212813701fc04d4235810608d20b8c08102e105ce04081728817019c205440980ce102204bc07f012d11060428440880f019c203440f80ce103a206c067081908660328218842b019410a421780ca085a09cc063027104ce0318132826b018c09a413780c604da21fc085087d110e0428442813301fc04c4237810608da222c08508891f1e3f287d68f1b1f943c647ad8fca1eb200ac7df00291b7e3ef86de8f4f1fac7a346a98fd61aa23b7c7eb0f8d1d6e3f5876e8e9f1d6c3a7473f8eb61cfa394c75b0e511bfe3ad86fe8f331e9c3cc47858f4e1e123bdc7a70ef51bf63d386fc8f831f443e047798fa21de23b6c7d10ed91ebe3e887ae8d5f1fc435747bb8fe21eea3dac7f10f691d663ac87ce8f4b1d643d247a38f461f323dcc7a30f711e863e587a08f1f1f2c3c747438f961d0a383c7cb0e0d1ab63f686ac8e1b1fb438646518fba19423ecc7db0ca11f4e3ec86508d5f1f4c32840158d5e0052356c6ad00291aa635480149e5703740308f2a9f1b0d1c0d7827b06fd3d8e0328f629daf03d40318ed69f0f06947c34f69890a3da278fc06d1e3d3a1e0458e869d13022c7444e7f811639fa72ac06f1ca911660468458814b021c05240a1810e0282725c06d1c950886036822088b7023422d422980da08a2112c06d0449088e0368222844f01b4113424b8116092a121c08b048509160458244848f022c1234e4f8116393a124c08b049110560378414828f01ac0a3409f810e027a04ec0870139028e04380a29c93022472441838112060a0c0c0890301061e0448186882f01bc20b441980de1062209c06f082539ae1e58e6a9f1703ac7774e4180da39027c4c2971e2d1c6e38d82348ea306941d887509e573cac0394f87810203cc0c6816e9dab15fc019475181be) (ReplayFast.packedGroup 6 0x2bb40c78b0ca20f441c57981911671441e0c9818d15e144160f985909f7702647dd8114a027004c0029012a2070bd440a51018ad6163287fc49f09cd43f619f8e62a1f7138c41450f98cea0cdc348501586ca0e8271cc3bd202938c63398504917722ec8334dc78cd63ae2282c06f00d612b42824bad80d601a459a82fb175936fe7188dc51b7e169c6e34e319c7238bc2d48e309c7316ac2d88e38a1ef1dfc26550f5819202e415850f38ae2175a878c017004643be105836f041143b600e8220a03b06a480e50eb84e61fba355c6ab042943a612583650489439e1de841d080d43960e88ec785020852567c1e108292afe249841494ff15e430f4a678b8242a2526c3c508b128b60d483a71d8d289e33d869a8a6f14dc7524a2383ca088250dc3670139266e2948172916706dc1418388911706b407a813890c70f4c32f486184f208623e6c05b07e91f160d98138853f16c4042860503b21fbc10a87cd0e320a7c3ac86268f2f066c8304649891e183c1e9845a8a2b14543a046478c1619163e087968aa7198c33286670c92198432386450d461a942a987c50f861d3c3cc8861144629bc45888b315aa41541c785470aae157c2ae869b159e18e4317852d01a62b5c21d8499157d21867f0855b06ee218443190550716289c503906302d20d32431cfe106ee156c5398a1120c60e5c0b4834d146d21867f08f4706ee218453d8a110c5e0e5c53f8a3706960d34116816b13460dcc47248619fc23d1c1bb855b20aa0e2c5168a070c5e0d2c1a68a2f045a05ac4cd837311bd154e2a98a2314de2b541c7869b0c4218bc56b860906d626e411683611499154e7f08f470ab6188414b8553111641541c98a2d10c6218431b862f01a628bc303843b0932286a445c5531fc23d1c14b8621111629ec4468a110c6e18bc1cf80d314fe181c21d849914cd154e7a386211fc2439c1c78a7b14e618bc2a990e514fd439e7a38621145a289c3178553145e439621a86068b0f1cd439f86af0fd2161c34450e380d601a40af50df80da088c01480d29d1f0af40b58e8ea1bb19dc34c50c98cea17ec34650c587be43062b6858ca0bb191c32490c0a0ab19ec1c7869ca0a70f7c82650518ae63ef482e8616a09f118c3bd87b09ef316742cd805d20a91eb639c87ad209e0b5a1fdc56d07f6181a697c6230ade181a693c01b1ef1349628f90508d1f19bc2fd868e997f0dac43b4c8d8ada230e2c788bba0a61eca290c5210d2121de45d90dd10ed22ee64690d921be43246468c81218a21341b688090186022c014808902d622ec462822d1a5e32fc17a82211a4d22ee426808d0032022c01480891f7a22ec30e85791132230c2fb83690bc6217410681f31a4943860148220a1bf432443290dd991a436286dc51d1cc5436633790d78a461a4260ac08d01163ef4043802b003230523ecc7d9191f1e142624c7f8f0a1f6260dcc8f18fe063c5ed4c1587ee11ca5f6cc1518360d1c5f650d58b1e434e3d7873aa1a30adc16b50cf8a2a411a866c1f317fd432e644818f17a52fb6043808917da306a646c33f219220e263ec56d0b1d30560458c7d182a063c0c88c8c982b31f4043808b17ae063460a50c98d4620ca863c43b0a59431645c90c3811a02242ab85409b1f08b421d8d8e8c1b15b4116843b0c19430626390bd85ae1cfc3c34c69867208125f6d0bd05f631a465e819317d942fe2a3869ca17b021c0448d1318f6064c60050bb845a0d4430490b98f821d2a68ac7af0b1931f6043808b0112300c68a819318f9409623b90249923030c05b82ac9837021c0448c079836301a640c0270182320428c8146983742e464881911835320606080270e82051a603cc071a311d062ad856685ff1d0417f487790f21a8c43b4c079902064c60350b9831a063c5ee50b78ce6146c34850b5851a078c11150b38b16257a858cf3d215f3af47764971850e42a24b4c97112d20f744ad50ad83d207ac32f50ab810609c436c50a983b6088a050c0a106e6027a7afc4770782103c7af84448d5301940e886a8a14f11ec1e085b1081d429607a8760a147418c22f50a1810a11e43d3509f84fe06dc780509d81b60384579509b83760d740c050998926106284bc48509354256142825d113b0774121489598aa00fc6504893912a224c1ef889c912b0f841ed8894a1271a8c5395011a022101a840c673210130be1388273185d42462e68228a103145c840508f8dce1b2c04c416f835a03d40b7508d85120e82314c6050c51422e045828f01a5422630c8e7aa10f03c407a8bcea10b09ac1025083820a3a92840c55b0a0541fe35686ba8ec3018c3b0507d84a20764792507b80ba00ca83cc1d304a63c9283bc67f0cbd1c4e389838681c709c415080e31e4941d613881d3049e08d2839c47f0b4e1022838c0d1017e3dd4111506f837203fc0a3506d8922106282cc48b20b13ba60d38ee9026d41ae0dd835d051e0e82834c35d1d110ace14382ac85570acc05e82aaa0cf15ac2c750658a46159a831c4b50a7d418607c8180a0bf12bc26a505d852239fa82dc33f0d2141661e5841487f716343d687be87e30fc400f83fa8143039c050505780ae11bc82ac3c507e5414e39f82d4a0a312bc26b504f8c9a1632826c77f0f56163432584c4a09712bc26c50498cb216742cd805d078e0fca823c4ad09ad))) (q (q (ReplayFast.packedGroup 6 0x32401183d50bb210c46d2876b1e8a1eac39b86bf0e0e072c1d18fe703f637ca3d6c89b00d601a40b28041085e133444d806f0f5a361440e82e7107a20b4709483d80d601bc68581a701ba01b488c8dc0905b0ecc3fb8340903b01ac0378d0b00da370417787d11bea032405c87f3866a0ac23d6c0410856133444d80c900de1eb46bc87f30d9a37a23f9c06f00d633fc0368db50fa20bbc17d8e090766032406383a100de0d941aa8403107a374c1288c5a8f5b02e4065849b08c2133402080230bb211c43f988410f5a0dcc405881990620a7440e47ad899a210417380230bb20104217842b0042005c09683e90f59205612a880f9f221f3a3d6c601066e0a64418880f103a20b440a829d107a1eb41b2826d0e9220641158e4290830b9c010801706da0cfc09683e90c011fce17380c700de01b403587f306c20ecc1db87971bce369c6778d69188e34dc17d80dd006e3d2a3f9c06f21ea35a46238d9701ba00dc7a286bb0d8e1f3c04c824d04a6062c0c78dc906ea0d6469b4041913601ac0348165019602e4020849a8fbf0d940c04505977e10745db44ad883a2e4a020c4cd1136159c282804085d309cc0e8825505d1100e05c801722250ba635a809b08061b24787821480830ba4037806900822ef45ad8bb3083e2f1c03480c9018e446c3668b9710620cfc40e829d0752202c5d58365066e0e82020c2e9019201bc034804116ae2ebc2148bbf223612b45c986cd876e3f9a256c06f00d203240638831067e0cdc40e829d0752202c80a8ba6808301ac034841d08462cb45aa8bb709c601a40358b2d034e2da406480b900460b9c88d84ad03160dcc0cf836d06ce0abc1218aff1722036444080411ead12b60108017025a38c441442e98196031c0358069004a008400b802305d21f2c135847304c20d941b98797025a135432c84ad095e117c30c8697108e1b3420e90fb16591b36036806b00d21f7a282c4cd0d9a14123efcb3316fe2d6c5828b45171a21045d546cd85ce008400b80230f96409c1b983e902591416266889b08c211ac23885050d9a032405c87f305621f7a423c06f00da01ac0348b2f16f62d5c5808b4117122e9c420c18f1e691f7e03780690fbd1fce266889b0ace118423584710a0a0b9c06480c70172008400b884106ce04b480487f2908311c442084cd018e226c3cb850508c211ac36682e70042005c3f9812d06e620f23fbc66f0d191fce0368069213a017c09187f70fe62dfc5ad8bc3160a2dbc5a28273010a11dc76f47f780de01a45ab8b011682063c3fb47f380da01ac0348423166e2e045af8bc5168e138c13981a7010a11dc85246cd86c21fcc366802306d61f2a3f9c06f00d20edc3efcb991726108c5cb450588e211ac23084cd1136031c037806d00d601a401185d90a0a0d8436683b3076e1e5c5c78b9316e62e5c5a78b29172a2bec59d84e308ee03643ef46cd87460dac4208069213a0324037806b00be008c12187f3108e229c3668b6b164a2d245b681a7116211dc76246cd8082026c3668733054122c60d381ca914f01b4034827304e22dc2423c069213a01bc036806b00be2c045798b0315de30bc0d384771d612106064806900460934121888115ea093c57c4505804613342ec847108d6226c064806f00d601a401080171fce0b9c423836706ca04b41f488a7107a14144208c5304aa2dac59284e316dd229e037806d00d601a402f8b9316e62e5c5a78b29172a2bec0d384e3010a11dc06c910b171e0d5c1aa8b3b170609e48524847899a226c2b382e701923f9c01185d908e201a401080170ab622c41f4812d06e6090c41e88a700d221044408c52907b211c353883c98a701bc0358069160a2c042718aee9163133417380c91fce008c2ec8025002e0fdc30088b11cbe0324063802304da092c19b83a1174617ea458c12306e92206128825516c521064588881053a21025d1c62f0d3514162828e310bed229e57d8b6504a62e0a44dc4cd00d2314c2b281591745224e449889b07ba229a629c4cd18a610840378565192d314e266856518a605646b84c9782b2380a629c51f18a5321e706900f1bdd314e62981591bfd314e06e8025002e0fcc230847102b2444469e910f18a52c767a98f44962f43dc3f144cd80d201bc2669125195d133658e8427084a133465b85651971133658e8421084a2c5c65a8ca7192e0374896846108d644a46598c8708ee0f047c385250a7a10fc26687731f2a1af47a28c98a25b009400b912b8a3e0fca894c0dd08c211c45f3910f831e443a58bc06922492c4e034806d1622032405c827f04e62c5c7998b12a24f1a2435787e0963b01a458e912580d6448e2b2815ea24319dc2ed511f8ec63bfc7368f01001204ca88ec5710b393b7e0208edea23718042ff85710b410be6201821483f70744139803b01ba1f4403982f90d721aec16b8ed30e1a07ec8808214a23309fc7ac45d98b32409a282c67d0a0917562ec86530ba9445e5e881a71799445688a842f084a381288ace01084e381a7cac025002e3e52889c19f013944460638021002e066c3cb83630259443e01b8f9101313eee0c98fbaa21b443468e8191183d44360c9818d1815442e17d827f1dd144260d690a49f0f031c010818306ce3a921bdc4a1098a1df474887450a5e06347c381c706f60d2a586d107161e) (ReplayFast.packedGroup 6 0x311a3b6c18b0172005c04f847108da02e40c58017013a063406e8039018e01bc036806b00be0084132826b06ca06046a28d231a6234fc6948cc7077e3d1407884d30d7513360c984cc8d9f02e400b82630139134e04181d90d59133606c80988867064c7e344038082042c20190e30a4601bc0348bbf106a17c44184403808201a4035810b02be1774034806f173e142434584330eda1f9c405883485d3166c065c65909b1010626984cd0082032c0348159161d032e02084d300d22d42020c79709a60ba4266804100de01a40d5882b162a2e7c5ce847d101e032c57e8403033e0dbc45e40cb8d9e032c05c806900be008403f80d900861b6c13f827909362e6c5c284610132062c0c7909b1679203e034806f173e01ac59584e508fa203a415c4d3099a01bc034882b02b22c6a415c041099a0ba4269806b00d220ac44d8159161520ae034841f1055226e272847d035601a445388ad11360b94034805f002e008c345815915da2c4c102807f01b20dac05a83411cda0bbc09b48ad85ca005c0119084914f229c345911a914f01a444dc159163d20ae0ac8b188f2f134c266806d00d22dd40ac8b1089a71334037806d09a61e5c6d5815919351e5e415803d09a6133402080c700de229c06e81ab1136327c45688bd06c60dbc3cb84031f9634ec0c78c4e917b008400b851f025922b606e818b1f95226e06e80c9018e01bc035815918ea226c4568b171fce32743e88fcb1eb2328c177818b07420d8c45e4b17876e0ecc64e88a1194522f603780b9002e02745f0806b18ea226c06e83751f963d640c78ca306ae3212456c06f00d631d444d80dd0192031c1b583651fce32743e88f5905de0e8465148a780de32540ac8d6e91430bec3e8482b89a60ba4266806f1bf6056465246b58b4a17fa269c42100820ba426686b500d633cc0ac8c7285d3133401280172256134c266815905d120a60358069035606d459142e9899a134c020882b05d21ad6272851910510ba6230847d019201ac2388bcd18d606ac17486cd18e10ba603580691616035c01b842718ee01b4637805f002e008c13982e90d6a22846364269819202e41db82690551228612685990411226e036806f193609cc13f8c9d194622061da90f4908f08b4721482b89a61334020815900de009400b8c95105644aa420c367030520ae034806f163601ac63a80dd036a151c063846108d611c46558be1010a11e401b882b190a21047fd818b1f8d2106034806f163603740358c7500da326c06480b900be0d0c1b0836506ae0abc6518c9d05f6405a415c0dd221d134e0378025002e134c1f9846108e220ac64f8841189d1e1e3c3873f05b52106034806f173e035c6b79111221e34ea415c025002e134c1f9846b00d21334020854700d620ac58a8b2b174213948888519167a150429488ac905720f42138025002e134c1f9846b099a01042a3806b108213948888cf519821504294882a90830f5428485190a46228445a8b171015134e26684d3107b01ac034815c905b1bac407c7a50a9d202e2a986888f5b037c13987a70ec21ae400180728bc71ae403945d9884610a45d744cd83f6010217cc2f91c2e10bc70c42f9885610b4715429f8842109c2128e2083f7151c2b3404191360104035806902ca03243664041913601040fd842508420324063806d00d6159c14f8d7b1bfa34046db8ded01ba069c3e882731eb20bbc70583b307421a5c1ab83551c4635046ea847f0b620204173c1d90fdd0a7e44d804103f610942b384270192031c037806d00d60b9c88a8d871b8634346fb80dd034e1f441398f5905de38541d983a10aae1a5c1aa8e571c6e376c71a847f053d0b9e266889b008207ec212806d00d6008c1738cd919ee33c467285d904e6337c17c840317f2095440542f980d610940368ce503a20374063805f06ca1e5c6648081034a3d1435c8ed305f21e9a173c4cd113601040fd8425018e01b401280170046178c6f08da91ad60b9c2ec80dd034e366401d81d11e8a1ae435d86bf1e221c3438381c903960e8c3d6824d06ca07e43cb85851a720fd40c7847118911eb60c5806d1b52100c1ba8c490686063c69c83591b9a09e483c45e3899a226c02081fb084a01b401180df0bc636b46ae85d9034e362c01d80730d7e1c1c0e481cb07460ea46d887ad06ca0d5c2018d2b031e30d23d6c0c9018e01b43cb83a11a560bbc7a545e3808207ec212889b099a1f2c230846b101e11c412687ad0bc60214632480f8f96203c405481983e60b6c2c8d0d30b21203e44d84cd00d601a40b2884110311f2e06580b909351eb613984250046118423585e318a2308463285d908ee1fc461545e381be00dc40741fb899a226c020856700de01b403587ad1c02341c6de8d8301ba069c0fd8e2b0bc637cc1398f591c221a5c2ea8e2d0b5218fc45e45e380de008c1db87cb1b4a00ec037806d1b7a032405c80730d721aec769870d055e0744126825f03f237642f1881d84f23c0a3e5c2670f9507ee020889b00de1eb42b38d8301ba07ec70b803d00e601ac0378d071b06069c06e806d1b7a032c06480c70172017c01286b90d7e1c1c0e481cb03160e8c7f38df304e60ea470886970aae40247168d472062063c7148c6108da11620fdc5dd113601ac03787ad1a0e13340208d83034e03740368dbd1c02)) (q (ReplayFast.packedGroup 6 0x2e40368069002e2d2c5a782730aca2d740da847d09ca1d8484e846d014105be2b28b5c826304543b6802506b2130402080f100da01a402f813103ae11dc1e0816f16f22d545c88ba504e6069c0708f6c82df03c4036806900be011c0b78b4b169e2d4c13981b320020bec35986e3213a1b7435684d303a22d341318b4882df011c078806d00d2017c0d3816f171e2dcc80082fb04fe1b8c35986dd0d5a134c06c81d117062bec5b282639e5e3fac367416f834e03c4036806900be03841318b77075209d40b7426381c2069c078805f04e61acc3e784e50aca2eb20ebc06d00d2017c5ac8b7d172a2ea40d380e104e60ea40b7c1d7039504c608a802506b2130402080f1019201b4034805f004604c45ac8b7d17622e540d383bd008e038413981d50dde1b1c35684d303a22e2c5b6826320d2090c5a18343031a05ba131c24d04c6407c581426586aa39fa098c80f022a1db401283590982010407880c9018e02e4034805f002e11dc1e083b30d521f7c050846104d2011c3ff83a105de22b413286e302623b5c59c426580da01a402f87710d5a11043018265100207640e98b60900301b40348b7103a22d8a132c0c90046099412247ff8172005c1b28a1a84d303c4036806900be2de45aa8b91167e069c0708273031a09a2354c35901e201b403485650a3e1aa45bc8b91176a09cc2728b550f9f069c07087608d5311cc1d980c70042005c01188930d523e1c1ab882b0a7a0604199865906e608142d046a9821601a488381a110020f6c3ff4527836a139407082730ec10d66040807f0106032406380690042008c2938af115f20d6412183730301149e0408085017201a400b87df014211b45a141d58dc6075436943ff85de41aa134c1c903af1c143808ee70f4e07562008132822f39bc20740258eda203c08a80410842009408b871f03aa09a46b341d580da1c7c6ac80f103a9045e0128115084e108402080390eda03c403681171abe356460986a9225a035c6a68461098220546ab4117901e032436680250eda045402081d7022e035c06f8c16822f44b423080f107fe1cb435c86e107b2045c2b28c22822f1cb435d86c70072045c04d43ff884e00e4078805f182e35b41ff86a91aa1045e12680f10e5a1ae437090010d761b7436384270072017c010802307fe0264128818b0322149c08b8d211aee41a46b145279aa6353c84d8d1083af009408a842100821db40788d6703ab1cb435c86e107b215946be4025822a109c21080410eda203c02f81d50f9e069c06e803901e2032401280170aca147c29381d707e61184219889b07b2400462c900f1895226e06e80c901723b9c73687050d7e072c7a283a3056231347ca8c2683af069c07881d71dce1c140e481cb03260e8c7f38c448a4f069c06e80c90172005c38f81d71dce39b438286bf0392072c7a2818b07460274158826b1b29075e1ec9001190d07560d380dd022a109c210804100721db4078806d0aca147c28c852303aa075c1ec871f1b71075e06e80b900da005c77387050392062c04f809d08e236ec135911a83ab1db42b281a7008203c408a806d03aa30c46dc81931d860f620eac76d0aca069c284804101e20454036805f004a005c1f9846108d6226c45e8f95086630cc61b8c2508ee0f0427283d9116a1b8c375880b0ee21ab43b387e3087e075c0ea87dd0a4e198c3ea48bd81e230e46e284cd20420f62453c4dd0fad226e03f808518651f3e0d380dd01e21cb413986b90d7a1b8476987d7080a100481943ff80fe07441ff8f4507fa41fa354c0d70072009400b80230b32045c1fa82090dbe118412686c90f9d0ffe0e8807f01ae3d1435c86e11da61aa409983ff015e08523fac4bf0cbd1db6020810b21c5084601f807f01e2069c26680d90d921b1477380150f4e0844776471f8172005c23880a08983032405c84039fce0dac156416380d6058a1ecc1b505a713940994117802e008c7ca859904161304169811687af095404b42a984ce1e5a08ac403008201bc3b68d6f07b235a4134806f00d6335c078806d1ab600e402f8025002e307c03f80d70e3e1fd436480970132093423082a91aaa3d140e886bb0d5a1b741eb81151af213041f942a9819202e400b802305511fd6037806b19ae03c40368d5b1dce40048078d748e3f01bc60f80d700d6335c0368d5b0072062c886871f1aea06cc88c471f8042031c0c08343019202e403783b52136358479b806d00de356c0ec827901ae3c9479d871e87b30104037806b0eda335c078806d1ab6100c06380210e5a09cc35c8f110dc240046ba83d903161fd460f910d213606046b0834320f91fd602084030eda01bc1ec818b00da356c39686c10e6609cc06f80b9002e02741268f5087b301bc0358cd701e201b46ad872d0d721aec36e86c701be00e402f811502261304169889b1af20f6c1ec809909a6307c6b08f2f1aaa1aa404287f508da360244dc06f004a005c1f9846108e2026460f42a998d20aa241ec72d04e63aba415c0c9018e0d5c1d0480f8082042c41e47df818e02e40108017033a1f7c04e476d8eda069c035806f0356342402080690216448a3b6c4030082037401c876d1e761c123cbc01700460b94102476d8806010406e80c9018e02e403780210392072c0c5819307461db4886818106ca0d5c62b83a90552) (ReplayFast.packedGroup 6 0x1adc3d4454998fe132221fc0b50f42152200ac01508f61dcc21f425b83e6441412d87290f65321e0f98c8c98ef0a443c84c758c8a181a639c06f1f3131c601884be98df07cc5ca4c6d9fe6106a5dbc3e1176d31ae334849f0fb131a62028e2a98cb18842a38b8a98b319dc34d44b7896e197a629ce910a5d31460ed85d6989f0f6c7424c4b8c421a62622c5710b3d30de00e803107e530d62b8907698672474196891e986324ec1948956985f0cbc195892c984f12342478b8a984b15bc3118608938f199c33289c6859f249c2f88920859b0b341678032984709fc7f44b49969211ca610c38b0d39305e1a0815c97f70f1422d4bf9859a15dc32f4bf78bae174c249841297eb077c1024ae387a6166a555cae30bd617c45554ae395c617bc55a4bf380a602725f8c56f15c12fbe2be865e92670cac4994bc580ba016426c4bc3858e0d7a5dbcbad21812ed61ef90c5175b323c3d84ad1893e2b425d4c1f312112e863d18764973f2f845cec4e517cd132e85e84ca8f731ee43b24b6196c21ec25cdc01d1e3d0e6e0be839b0a7e2e6632a869c91130adc33586ae87db168c2ce83ed11112e5615b82d4971f19fc19146738a3619cc3464b8b8cde1a625c2c2b706520b52231c77908c52e0602a80a490c70f444314b7d834e1d825bbca2b065229e25bac2b705b12dce24780d296e3195429f4b6d81ce027a5b0c78509952d7625e817f0a7d2d661cb867b0d392d4e1f08e8296a319e432f4b4f8ce2176a5a6c0bf08bd2d2e19589389693120c22f4b438bd617b455b4b3d9d2a0d4259dc01f04152836197832b14192cd625b8032966719dc2b885da96633a6c7d84b2b8fc61cdc3bf82d70c9f193c2634b2992aa0ca449c4b278972197a592c4a120723a4c2624b1f8e721e5258bd03f1d363c6258ac4050b652c4e1ef8e849623104c2ed4b0f8a1638ea585c2b90cd215ac7f84b0786524342581c2010b412bf60318ee88f0f1e1c2654af783c60a341254af38cde1a72578c0d91ead2bbe0e08ffe9437036c79049df835e3b3a4cdc1af1ca1044e2478112917b019484f48b5836a408a456c27b2051226e1398f4285f3037c73b429f853e0be2449c1b1133521860769096907b14643a0482b81da0ab201fc03f203d08ce13d82328fdb03843f647eb88ee1faa3f2c1b70fc91f7603387dc83af06f40eb44cd807e1332290c33f0a410ace07482b29053177c8334815852a4242050c0e7014101f6074807c84c706f41314265851e0992407c33f216d20060de90068fff0a3472747df8b6213023e7c1790a811f2e241845a8f2f0204041903e8edb125414880d28e5b07cc12d471f83b6088238ec38b0d351b7e1c78a268dbb0a1c11346d1805a006c10546cf8da2000400690108d97076c11246c98cb6175a362c5730b391ace06f84c08d5b3cfc10b46ab8cba0c8a354c3bd081514de07380a28a4f093c38e44d3891e0a44309863a8983404c355444183a2084a219c1d910c10ff62b0906287af016409642bb8bda0aea1d9c9670bca25821bdc9df152a0444477435992be0aee2f8898484d30f841ef895884c7041c29b421183a209fc10941d5837a41820b7c57d006504c61e18e54822b16e455f41138c26428a079c1e31d0d035e13f82f11dc1026606e8072812f3fd41d0405f8afe113430b4041850e088a01cc01f082500962d88ec6802f1db4012880f022a010404b84270842159406480c700da01ac00b80af014e017c0d281a90356343c6818ccb19f6339c04c835707660e8401c8ce080bf029c057806b0192031c0368cd5199e337466d8099036206dc6668cbd19a60d5c1d983a100730bbc7f44017884200e42b2806b00da017c00b8cd5199e336c38f84c108fa2fbc668807f01ae09cc76d401788421594036806b00be037407980170226340c6718bf508fa13043ef8ced198a09cc39680811d5d044e035806d00be1c7c2358bf117f62fdc260847d010a20f45f94017817201ac00b80a1225a2fd2079c0dd0072064c7e540978aca01ac0348025022a01045918b35105203cc1ac809715dd03ce23e806b00d202e400b871f01421f7c596846108da2c841de8b3101e60634294843f1d9605c204bc06b00d2009408a880f0aca2cd4414847d1646010401f80d9032601a4035806d164e017c2608b2904e61b4c36383d7012e2c94126879681331664878408f89421312023c1d121d5009602081150eda0094098804704c60f548968461098200fc03f850901e201b4034805f011e2d2c5b98b7d034e064c06c84cd08ee0f047dd86c90d8a1b2c36f8ee7002a1bb43ad87a70e0e044c1ec82bb087e09c41bd408f811e01a402f8211169e2d6484e827308ee0f0404c81b502dd026602f8211007e023c03f80f100d2008435981d505f61b1c2698b5301322d340c5909b220d084601f807f01e2069c06c82110999098e078806d00d21c7c5818af315ee021423b84c115f609cc3e784e50aca2c1a098c76d0262011a108c6c90d8e3b9c0ea813301660ff410841d78a72060a098c46b2259011e012876d00820454260813106b2075c078856504c60ef402387cb034e01a4230846d04d202ac23e8433160d09a6036806900be09a45b9821115f509a60d380f100da01a4070843315ee149c5834263834e01b40348b7917222ed413980e109ca11f43b041d781e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2632b86c88b172f4c2c58bde9123224435388c896c7326441c475f8fba1d7c4494af995f22d8c12a8b829df319dc2bc8ef89e8700c401782d081970fa4065904097df19dc5f74447888e155429e4f41811602347de4b0387de2c0a4fec57703fa41024fcc6a713ad27de22486168bcb27f44fb85e513f119360ed8d5c85ab193416a4f3f88da039c241849a9e7715ac75cceb90b193ce654c86a315353cde238902a9e6b04444794f2f8d4e29e2790c22d06a137e62bc861899f336bc67c82fb1bf13c0e2ed8f030622197a78cc4ed1cd53c0e1498a2287a30f4429a845e8a87150c0ea853c9dbf079476f4ef98c5e1742774c01d1f553b7e149831104413b3e02980a49d9718bc36f4ec987d21352763c62f17153b1624a848d20313b0e33b862f0ba52c562f38b14964706b40d28b22999333247a24eaf871e0ee2751cb8b1f9e1e4235bc4a10ada0f842c6843b0d6d3a1e02d84d49a2f128c8634c059d0e30140c88d169d2703e407e853e9d1b155c6104e8783263012600c193031a30023efc47f0fbd39fe31d84950d3939de148824a9a37121420c4cbb9a521a7260ec5ab0b6232ea604cc090322063460e4c099812064c68d4c85990a2f8263dcc7b17a939be0758fdc9ca303ac645ce55003e3982642cc95031e321260cc47f183131ee63d818f191538ee5ef8bd517c211fc0e88c19877a10746a64c059832063460244cd899a38ea727c01b1cc138ee4c2898f0bbe262271bc985196a24a271ac56b1d1d17ae3518982899b13344c185e5130113362f085eb130d073606c8193099a3f140e64e31a1c2034a398c7070e6138ae1138223061a0792710c02b07e9235e46b86a311a9385e07a81329c2b1a8c4784e13884a30aa706d0ad0485380e0dd835d1ff538062468a4c9bff078c2dd82229bfb14940c14dfba15a3a22664cf410541330e0d48cc2998f2c846648425198d37de1e08477081137d605d80cf093537ce867851f02ce159c0af84d7066a07046f7c103028d2fee2418bfa9bcf006c6f3434d857a0d326f6c9951e36267a071c1d3049e038a38dcbd917a61c6c5eb4de7805e0fd26f0cbdd179a2f3c5ea8f9f17ad376e018802f05a23d3a6e6c08304e2093c7584dc984e20a926e2c1e3051a08826e1c2870561370624583cb083536e681a84091b63003400987ee9b5b12043164dab8aae14fa6d4c295044d369e08890d09b33123422c438d871a0ee26cbc05d1865365674a852e8d6709cc359407780c201da6c8c08b010e09b440640f1836a13840784d8b81d601a40e186e49b0f0f2c73d90890af2106a6c0c08b051a034a6bec4770782101a0f5c247048607ac30b4d77835a04ca6b8c1b51f4d027e073848308da027c00f84589adf15cc30c4d6b8efe1daa6b3c377217d358e06f8074847b15e411e4d6188fe07446a64d5d8b9a3332456c1af1159226e17a889a807f036401f4d5b8cea0cdc86b4d5985063ce26abc065221535560d490169aa709cc7644d5180c6447a6a7c2f1042135362d88ef90049351638a86bf00e6001410a4d3d8102442269dc04f1d3d28c63378699052e2bca517c6770c721a6a507ca31141e1a9c5174a319a760cfc5184d3ba1b228c2690c55d1a4134e60888f1a9a6f016c1f94d31832a3a3478d4d2b8a3e135a518ca310d4628ba694c3930722034a691c51f0acd34862448698978f18643ff85da9767021c046847295a30a7c5d98ad1178d343e09d83229a1b195432b81089a1315d41f3859a9a07196c32983209a03172c32f4cff895e12cc75246818aee07f42ce44b78d0212da676c1230a3e159c0d0826309ad095e1168256989301641024c3f87ce12c426c4c33811a33b2615cc2b1b9a31241298d98985730ac1278255187d30ae61582511b2105de0bb8c3299f70a141234cf7845a0d2a67ac05d0b3533ce0dd8ea4962f08b458b4cf1805a40ba676c3c5006503c6078813299cf03740e342358c0a08d2672c3d108b12cd603581bf02062cd40a34ce38a3e136a670c24f13412c7606e81a51639337e149822299b7124420a4cd989ca4422568c41f17792b2625c8108958f2b1c5688ac899af05d429f4cd58cfe2efc32f47bb8f761822665cccb12993346081865e964f1a0459342c585860b140194bbf85922efa667c0571ee52efe165803290472cdc2728bbe802f005c4114ccd852a088a3d6c0650f59332e1978922998b1a0475146cf80ce1b3a07dc0fb01fa197a660c1070cbd266e0ec899a986712f429f4c3185160ac2617cc2f186224a2617cc2f186532e625d845a996f27bc28789e094d71a8c3528a6314de142c53545918b220b524fec5e10bd627f265ac1f3123532ce2b68606995f17bc2f5896493471a9435189a299370f8464d4cab8a461a32653c55b20c92c563118b149153155c4544ca387163f8264fc9c503e6281262ecc5d1b453276291905a90533ae44144c9b87be2a3a64cc5dd0a461fda543c3e1150d325e4eb8c8f8d4e2812646ca6d0d4e2b32543c3df150d2b1e25084a3158d31fe24c849701a519163228e4c98a719642588bf682df15ec0b745878cce161a625c3e309b11f8602e83f5006208223ecc5471895175e30085d68b0f0adc19586af0fb2161c3f082d50b161a22461cc530e691dce1f083df15191ca62848785011d1a4633787f70d22177419388c28d6f) (ReplayFast.packedGroup 6 0x2f9c1de822309ca169408b81368e270bcc0e8827f04261c547878e6d1e02002477643a785e62f441d381a70b3e2f540e8827f0e26084a2cfcfeb01d60bcc5e883a706ee07bc0d3812f064e0f5449690431a06167c1598bd9077209d42d08bd9123e207c0f78067175225440f9826d1dca42d423f85bb17d50ace1438fe706d60aca2cfc3d503de2fa42cf841f216524b61938b9b077224b2886c42d082a0f0c5ef4f9b96c616ac2d48be11f362faa315c5a5051a2f5c1438bd9052a2fac031826f01a202f48558c8b0f463bfc315862d0c7e18145f48be30b822f8420783bd2043408424d4fad868e05ca10cc1b300c60bec0058f011e163c3c0078218801700240058faca217020c0ec90eaa21309bc143828917aa2f740ec82fb220f0864760888aa20b2fac23f848108f62f845f38be31bf2158473d50fb84da093c485470d834e06a435dcbcd062e2f720fcc1f901d62bb20fcc1d303de17345f085bb17d2169406a80bf0076109c03a90250d721aec5f18f1101da1c345ec824f20ea07e4301858b078a11ac22d50f789ca43d634b8be699a30c5c0a3810119a143c60e9827904293e4e3ce854e9e4b09c41278cc91f263c92852c4dd09ca4292876c293005a0414876865f164e19f411450ed805a0a4c2e28222a1c71d743708f9f05de0c5c09b8bcc9f3f392c7208be10b4a16ec206842717d11d961ae826303860a3c3ff876506d60e823b2d0b50cfe0c442e3865e8777180c12541f789ba0a0407583bb17c212140fb8f9f0ec907de03487110e2a3c143868e6d026e04cc17a82fb000603d48438bdd01123bbc0dd908b17a6034c5eb828903ee2f623b2d0e507e73bbc5e943bb89ba0a042d8847f0eca429c7ca840f17c62f7c1dd846b00a2433c1f947658ec61d947368eb7026643860078214a1af17048388414a19701a407480d2a05f0bbc18b8ed717990e0e1778343072e2f741d383829f770d0c7c6c18b03013dae5ec8071064e059c06a80991e8a00d40028bd3206616648758bd51ec3076c8774ebb884e1024759cf6b00f528b61d381a9010609ec05a8a2d0eaa062c7c6837f179e0d0c0c04c8b810609ec780430583ae0c140eb8aed015602cc23a81410d5a2f8423e902e8d5b0bbc8168d1b08262f7c2d2867f1fe600f418a86ad17a9075e0a881d6863709cc13c8bd91ec22f5a187c47d08fe3eec5f341d78282075c5ee83130636354c5f0847f20460a5c5f543099cd62f8a182c16706122f740ebcbd102822f940eb80ed01d62f640b383a9066a0cdc4ab894d0a1e251a0ebc141027e01ac1778be503ae2bb40b3830b061e0c145ea8c8b17c2354e7f98e54991702ac0598475084a11dc23f8be317d60234069829117ae07641098ebb00f5075e5e88141027604fc03582ef016211d40a78bdb074e322c5f0847708fa11fc5f18be717d60234069829505220a2c5ea8bd717b207646a98eb30316075c5e7507b9e9e41ea863c06d1e8a01cc5e9803503b600f40198f4f17bd37fe137827104e609dc5eb8bd51bfe2faa85fc3af039542f60a88be4a16f093c5eb50a5828e2f3284fc0eb1ee942765eb8bd317b209b41278912973b399c5ce502388fa408c5f3509797ba0e941c35091a1ce3faa3dcd0ed1cc117ce2d38bdf0b16107c83987b90be52e6e5cd8e60a10b1c7c5e9507f98da2f8283ec48d07a141e605d82b0a0ef2bdc1ae90639dae2f3a173c08305cd40ce0d5902f8aca2f9a0e3cd450e0e3dec0e38bcd031640ac1788bdd205e020c0408bd7179e03fc84d502f8f4e1fbc35c8005013140ae10b8ee11da600042f150298b6211fc77f8f0f0812004c0124bfb88d62fea132c0e103560992811c47717c602346c5502188d62f7a80fc0e117a1404629c8e7a9cf316a440e87190eb239e4301860517c6404473d4e798c7e16a4139862484cb18fc2d4827304ca020c040800b17ae2f3c73c821506ba0a3c1268719048e1d64301862684cb09cc3f7804703b22f4c1328bd6a02f06dc0d78be70a722f3a808d011202b2f3c809c1a517a1404629c900997ce401e0d58bd0a00301ec5764f599eb22f327ffcdc517ad3fd6395876f0c553fc67ee8aed02a22f9420e8feb9d4e2f7a7eec4251f9715945f24fc5829e054c576842517c93eee34b8bea9f6303745e84fa783b23e9c7d5c02517c13e9e0ec8281042a3e7e2d28e599cb23e6600f8e5a9f2b16c41de847f081d07de0e9824f03ee3c947c8c8c11ce93e1e1aa83731d11306e26b8e9d20c130166028c1a89e313c4275865e89f313d427c81e49ee713f432f4c11894630427b6c347046d3d5e2498d5d0b9a00c420d4f53803e105253fc08314fd0fe602e83f89ea3016c0964b1d831a2c72688c4810fe118a613e862880231d846a88011080d32fe2108d7e993304140c04ba9923e2ea44a84c8982d63a5a642c16b21752d8e4128b630be220ca63cc333208530f624f850d098d2ff60b58bfc980708b404680870116022404a8c3d180610ec0b5887498eb0fa45d94c13803200a4105488d8d4a1a8c4464c11887631d42964a7f84f63bda3ddc08d011629fa392c6570cb6174212bc257045a1eec3924469812a11a25c1d0cb18f106466088d11032232225b2c19118252bee1b582b095f344346424af595f22d9457a824f15f52d96128825316c923261b08cbe90ef030c06088770741)) (q (ReplayFast.packedGroup 6 0x2f7c01e842d00ea1ae4769881d17ae0e3473d90a3096a05f4856824a871b15e430985d286ff033c05d8308801f033c05d80ab05a62f9c23c8be3001e10b4810430988d6126a007c1c517d602ac1698be708fa2f840078f6485a7008c5ea81a30382070c5e6911917b9071605580b300462f540d1848117ce07040e18f5917b9003e76986ed0dc202cc0118bd5038a169440e8215042e2f5c0e7800f05a62f3417d8bdd03862f445f387d708f2137418442d38346033c06681b903822f3c5f3847917c60f2c30982a58496117c1a18fd2838b1b8478880ab00462f540d181c517ba044c5f381c122322f320e2c1bf0376070c5e88bcd210e2f9c3eb847909ba37045f14113815602cc0118bd50346033c2a3847917c60f2c6e08f5903722f3c85181130c062f5c0ec8f6c828710b42138bdf17c2173472e413f834606fc0dd81c3179a421c1698be6822f2f7c72e8be08073037c1d2827519920dfc126824f17ae0d0c3ff4023804600e4576813f0c9900e601c802317a203740dc8bcf037e2f7405d80cd00e61ae43608f110e66045c1108dc5039e076c5eb8bd30a4e08cc5ec824d0559045e09f80228073008c06680c7018200ec01e8bd317be076c11182210cfe0c540a1907a80472f341c68beb0072008c6888bd08073045c5f4864d05de2f441c68beb179a068c84f84f117b2038413b863f038a2f6c01c83af026e0a9439986e8838b2fac13b8bd105de068c1838bdd07521fb4393872a822f19341c68beb179a045c066909f0b82088a011cbcd034603345768bd101ba008c5f281c5026e39b435f807b00e610bc212803b17d22f845338bd2871b0e3405d801d1cc22f445e6815f00472bb406e839517d60e340ed81e317a62f5c01d80730d721b04370873300462f742938afa8047068c0dd8023210e04ca1cacaed01ba068c7a48d11074e0004001803b1dee2f4c13b827d07a22f641ca8bd6874f344406e81a3074e01cc00490ae874f01840d180dd1a223d2c76d8bcf050606ec5ee41c595da13740668be509c2138c5f38be1037a07147ab8bcf17a22fa45f580dd14ce34447a5803b17a500e65ed84dd017600e45f084e517ce070c5ee83a707e500e606780bb00723982326c0bb019a1ee22cfc1bd0d39045e5f0847f05de2f440668f8b17a6045c5ee864d0b3e03845ed8bd9066a3f9a1c6c0cd044616ec6ae8be1071a3faa0e2c1c103862f340e28bd0871b2fa4066822105de04fc5e6838d09ca2f9c0e181bd17ba2f3c5e88ed7038a1ba427887331eea2f621c6c0cd044204fc5e68be905de088c2d281a3026e1bac73687670d7e0e34576842700f2001c205438d819a088409f8be9017613c40ad8bd117b20e345ed83af2006251c20f8bde9fd7033411185bb17d235745f0822105de16940d18be5084604fc5e684e3026e1bac73687670d7e102c354800717be01e47538aec95f72bec5ec4f758c861fb27a4c47f090211ec5f08be71e322f8a688c2ef017603341108dc503b62f5c5e9808304fa3d246888f7515d93d261778dc517ae09f404180cd0442076c5e9801d044e02ec7308aed038a1fc45f4847f0b822f8257dc0bb019a2bec7ec464d83460a0c23f85cb09ca2f9c0de8bcf210e020477b45cb9aa22bf404184f9801a2f5c20785a521690f460e28be915da037406681db14ce42a45f085a50b762fac23f8e3917be01742cc90ee838b3d240e28beb15da03745ee81a3019e033403084f905de3ab45e9803b1b5208846e280730b4a172c2e681cf17ae1ae435e81e517c209ec6458f11204a11f45f18be707a206f43018f6d179d13e60e28beb15da03740d184f917a600ec7a58073179e1ae40de86e117ce04dc26e84e51eae2f8227cc1c517d62bb406e8bdd0c9a2f8421384f900f62f9c35c81bd1efb1b848314f49838a2fac5768bdd034603345ec8275048a0bbc1c3424595da2f741d4827501ba1c7c5e9803b199209341278bd703c6392c720824517c21694309902517c51b567a28bd2838b2bb406e81c5179e06f436a4d599b8a020c5eb46d58c421a7a1c3c0dd07523df41c344f981ba068c05d80cd084e139423e86cf04ea09ec5ec8bd704ba0ab20e2d04303462bb404081c517c2169c23f8f48838b04bc0b481c50102410c067862115da1b5401881e703b6078c27c8bd30836173c3f881e508f635645f146d581ea410c0668aed0daa11ec5f18feb0796068c06780cd018e2d8c576871f05de42c45ef805d1cba30cc5df85c721672c9c20946d581ea02040d180cd0da9410e0668aed015209f4141827717ae2f745ec81e3037e06ec5e68bcf072a3fae5e9803b1e963e6e1778220872b3ab41ca90949dcb018414085a91cf31fbc2f1c7a7000a178a6c5c06f16c6034c845829305122f5c5ea8bd9010607647cd80df1cf243aa688c1c317a234445f34d598c320f425cece6115d9008e0f18bd703b62f4c01480231ab217340fc8b9d17c1356626e80311a0643dc5f04d038926106a5d4c271173703b45ec492d84ea0a0c5ec8beb01da12247ad47f3834e2f42278c0e9050e088c73080e9050e2fa40278051188a1fcc0288bdf009e162c00f8bcd17a21c341438b6305de05844af841f17c217343ed8e550b8e2fac26e84f1026e0c443748bdd0eae35622f9cbdf077a17ca08bc29301d62f440d38e6f1d4e39846c58bdf003a) (ReplayFast.packedGroup 6 0x183c16586d48ddb09bc275802d044219345f1848b09e209f45eb8615005e0b2c859464d89e213ac137802d086a193416586ed17ba0c5c3818709a032088a381c02f0b9a340c25c90ed02111bb616584f109d600bc141827b17d62f5c2e686110dab2c9c68146cd8042009c0758f708cfb35745f5464d89d609bc2f9c02d044113c6275826f005a088427584f117d609f45eb8af705060e5c5ee44f1891213c22e2c8b5179913c627580b3015209bc017801b0042009c016800f01a613c41258bd704e209ec5ec8bdd21962bb411185a50b7617142e681f917d22f845e98ead05de335418b8ebb020e2f340038f4b179d13c6013826f004213ac017801b005a0b3427882230b87171468044f1805e009c010801b059a0d0c275826f01de00b408184bd020e2f3422f8bcf17c613c42d285cd17c2170c3af90f48b870d94079835e89e308a41cb90e9178513ae0108bd508830a045f5800f09120c6a214c6950c22197a211c6990ca6185a203c48f0c1e428a1eccf470062105a1e8c28109ca16c4883438788fe11ec5f08be3011a1f6a0a1cbd1034e0bbc06a80b717b2003c0a18bdb060e2f744968386874f42a436a4143834e0bbc14a800f075e3bc43ab8383072a3bb473686bf00f63d140a18bd317d216ec8544395834e03bc00190871f1a3caa1c6cbdd03522f4209fc285027d0dfe249800f0516432c00c807c85a72f44076801117ce06ac00780691cde09745f584811cc2007c8028bdf1f162f4c2d282b317aa074414082d317c2121420984dd042a3fbc38a42d380222f9c60c802517ca1c640a88767179a13947ca425d85163c5a11acf8b17a50846302862c83ef09f411a40119f9603ac243817d17c22f44034800f00222fa45b1842301a607dc5ec80e104221a5c14a829117ba2f545eb81a9075216ac384881c84232f645f480eb17c22fac31f8ea71dde17ca0fbc069090e03ac0078be916c6034c5f08f5b05162f5460e85d512c10046075848702fa2f84034800f1f162f4c0088bd9200a39bc5ef80d31eb60ef420e828b17aa35845f540119d4e0a647c58bd301d6121c0be8be117a201a40078bdf077a10740088be3011a034c0fb8bdb075e08445f58e3b05260ee44a3421197a22f6c1d7829917a61a5c14883b917ae09b467041f79bfe2f44070829917a6053c5e681a709c607dc23f8beb052208420fbcd51080d00460be8be117be10746ff8bd101c2021423b81f717b6053c5e681a709c600420fbcbe117be10746ff8bd101c20a647c58bd301d6121c034800f03ee3604108d0fb17ad07de5f08477010a019c5e88bd51c762fac34b8bdd03523ad46a7417d9f32124466d817d17aa17040fb41c1801e09bc13b81c083ef2fa45b18069001e03ac7538eef1b023d6c622858b213907068658bd883471a5c5ee417d97a2124420984fb179a069c26e8cdb0b4a01a400780eb018e2fac08a869717d22f745b182fb01a604dc14886e917ae044e75b8432818f2f445e681a703ed030626e841280eb01d400384088047056c5ed400f801e2bb405d8e61003e006c777802317d23a9c2c58bdf018e03046fa83ed12be260c21482bb0a462f92011cbd100462f540be8bd904e60384089417d81760334201411380462f540e08be7038a044c0408009179e06e40dd8bcd17ba05f417d81a2838308440e08bcc842306f45e781c317ba008c5ea82fb1e4e068e76081a2838b11f412e8be083472f740118bd5001e2bb47c5821117a5044e0078aed1f162f4c0118bd500ca068c05a86d91cda3adc0e28bcd02262f9c0e181bd17ba3c9c5e741c580462f540df8bdd029e2f6c17884408227003c5768f8b17a62f440118bd500ca068c0be908703762f7438981131aad05f60078aed00462f540d18eed02660bd4089c4e117b6056c5f2400f80462f5403281a3001e2fa40898bdd037e06ec0e18bd1179a2f3c8438be701ba02040e28be104ba05f47368fc10fae2f6c26e900f02622f645ef827304f300f476d417d801e2fa40898bdd03862f9c0dd8bd101ba07145f0825d179e02040118bd500ca068c35f8f4517a605f405a425d890211e45f582d317c505f60118bd5019a09e4139817c838b044c5ee81bb179e02045e880dd03862f9c0df8bcd210e008c5ea81a3019a11f427283d90f5a33647368bd904f21afc5eb8f45027e2f4a089c00f17d2008c5ea81a3019a09fc12e8bcd037207045e78be717a2020406e811317b20714771802317aa01940d190a10f4e2f8c240847d17d62f84169c3cb022907161d18fe682272f4406e81a30752072c12e8bcd17a203740dc8bcf010207045f3802317aa09fc03281a30e061c043838f050f4e35140e2847d0b4a2fac0898be084bb008c5ea827f034603345e880dd11423dec5ec86cd17b505f65eb8bd9027f0974415400f9f62003c0118bd5034605f45f085ab084e36e413f8bdd027e3af403d417d82fa2f8c042802317aa0b4c5f3800f0346033c06380c11dca2fac1bf8be5071a3cf47a2807317be2f4c01a8005205a0f0c72e867d09d616942e1865f0fde43ac166827917b242545eb438d810a008c5ea81a30d721af43ce88bd17ba06ec5e785290a990dfe0118bd505a62f9c217807b0d721af437088bd17ba06fc0dd8bcd179e13848438d7682fb0f2c0118bd505a6177406780cd20b239ac73885a506fe))) (q (q (ReplayFast.packedGroup 6 0xd1c1438bd503b206c406880a901de00bc78286ef046e05cc301860501af149422f8be2808f01d40688103020200bc016804717aa035c5f084f10836051411240d781fe2f3c03a804717aa0a4c5ee828d17ae0d1c0d8901f010202a406b8aed00c211fc05a8755027a2f6c1d28384827b03fc5e781b1010202a4016830b044a16947e286b081af01d405e8e4e808f407c0d8807501a203fc5e78081005e035c5f38481027a2bb411a8be11f92407c05e804707e508d680f85b1008e08d209ec1b100ca03fc5e7808101521b6475b813d17c2178c012413d80ea034409e4199885e2f9209ec02f027a104a06bc02f01ae11fc7fe8be081af019480f81b100ea03fc5e7808102060404054802f0db23adc0cc8bdd0362019407f8bcf010202a4780807501a200bc7d78be10b6240a406b8fc517b5066606880bd051e2f5c0ec8fa7004a2bb40cc8be0836303fc80a4199801e362c27d8be90b7a106a03acbd100ea2fac32680ff179e069417b81b117c601d45f580270042003c0cc80d301aa173c5ea8065010202a4077802f005a02d436c86e70f460b9c3168bd70c060a9217bc2f717c206640178fc885ef06c45f1807517d6009c010800f0332034c06a85cf17aa019407f8bcf0102040c054802f0b6211fc5e881a50db20bdc3d187b90c0618b20d8c07517d6009c010800f0332034c06a85cf17aa019407f8bcf010202a4077802d08f606c45f085b117a2069405a86d905ee0b9c37387a317ce2f5c44983bb0c5906c60cc802f082601d45f5847b004e0084007819901a603542e78bd500ca03fc5e78081020202a426e8e7d17ce06c4294843e85ef3fc46dc4075804e0084007819901a6035403a8bdd0b9e2f5403280ff179e02040818101015203bc017802d0d2a1a5c32f8be703620bdc5f184790a5202d436d86e70f421ddc449855106861374222824b17ae0b9c2d2863a888b180c2bc84451a060f045f042f78c1e1ee20ccc2f703322f5c23a80bf00ea2f742e78bd501fe2f3c0548027090a3e242438be117d62f9c2d881b105cd0bde2e780ff020617cc24384830a8a0bdc204cfb115d90bde5e7848317c6121c5f3852917d62f440708bd905a62f542428be10b6225ea0ccc0ff179e404c24180ff179e020405484750b9e2f5403280b50dce1b6c3bb819917d63c0477f80ef005a2f8c17b824b0686224c5f3849117c216c41e08ff108110bde5f18475010202a403286db0eee180c45b82f70a52121c5f342f788ea00bc00d844508860efc23083f517bd066623a80ef005a124c24a848f17c22f9c5f1852911260f0427540758b9e2f5403280ff179e020405480ef005a06bc03a85f30e061b9c0cc84750926125424786db17c22f9c5f187770a52224c1e083470dda11120ccc7030dce01d42f980ff179e173c5ea8103020200b40cc85a50b922f8417e82f717ad0bf60d780a901de00bc0ec834705ce20740b984770e2214945f18f0508be180c11b42f78c5e43a20ccc7030dce01d42f980ff179e06bc2e78bd502060404077802f005a1c843e4819917c61dd48748e6917ae14947d64199805e01d43e485f301fe2f3c05481af0b9e2f54032810102061c8438187550dce03bc016872721d22f5c349834713be22b432f8173070a0bf417b85690a561f1c37c83ad03311c9e03286030d26197c30887268f9301d42f980ff179e020405481af0b9e2f54032802f0202040c39086db0eee1c0c37380ef005a2f9c3e48be30a52224c1a38bd721d21844301865f088a0f045f084fd1a051f265e787750f7314fc22f477580ca180c309872793362f5a390c72117ce11f423c8be117c6101e68184071ee51c863848be10e4211dc5f1470989f6340a381c02f0202040c03a80ff179e06bc04080a90b9e2f5403285f3016a11d43848be70e2a00b43818be108ee2f8c39085a5103a2f5c30990e88e4318ec389c60f0d26197a384c47d17c21c0e2e48abe8be70084013800f01aa3c5a03ac0ff179e06bc2e78bd501520084013802d001e2fac03a80d501a61214243848317c22f9c5f185b10a5217cc3e487751b5a1fac376c60321d22f5a2f9c48717ce120c5f1852901561e842a6407597d617cc09e80ff179e020405481af0b9e2f5403287030db21e8c017807517ce1bb42d8841717c11bb60548dad0c061bb203ac5cf17aa03fc5e78081035e1c0c0178fe517c216c403a80d717b501d62e78bd50b62019407f8bcf010202a40d78f010d7a3bfc0a78fc500ea2bb2381c10101fe120423f847b17ce2f845f18e7d1b8117ce33b85f28ddb03fc5e781af0b9e2f54054802d21d22f5c32682e68be72fac07f8bcf035e0ddc2e78bd500ca02040818101015203bc017802d0cbe15e48748bd703b20d1c2f982370c0a2f8c32680b50dce05cc2928e690d41193608080ff005e120423f8be717c239f472a45f3810202a407787211e0a1b9c369817308fe11ec2928be11cf62f8a2e7c13b0be513c62e385cf0cbd13ae22283bb86860eea141c0eb15da109c03d40a981522fac278862f09d609bc0168222815313c4275826f005a188438484eb04de00b411084f104fa2f5c30a827717b20a0c5ee864d17c213ac05980a904de00b416583190cbe12f411185a50dda0b4c57646ed9c721b5672b8bde8c9b13c4275864d17c61b543768bea8dab00bc01688150b9a) (ReplayFast.packedGroup 6 0x35480f80b501a62f6417d82f5090e120c5ee8bdb17ce2f8c1da8fa30ebd00960118be108fe01045ea8047179a06b4040806301521b6475b810917b208d401285e315d904260238bcd00822f5408182f517b60bec8068bdc8207008c0818be08183008c5f0847f00822f542d88047179a06b404080a901de0bbc77b80b580462f840238bcd01de0084013800f01aa034c243848317ce22d45f14041805a02d4060901f00822f62060c0b5018200b409e80d68183008c5f08047179a0084013802d001e11d423f847d17d62f9c14a8ed90452034c075814315d902d60118be1005a02d414980c104420bbc18780d6818316940118be1008e2f340778021004e00b400780d5203e034c5ec848709063c7c5f38be305de22d205ac0b5203e2f641698408816b16945ee80b517d216dc2dd80c100462f845f5810388fe035e0238bcd010206b407780a91ded03060118be117d611fc0238bcd035a020403180a901de00bc01682ef028a2f6480f82211b8a1b4c36c80d117ae1bbc3d1834702e6149430c845f04222f8a05ac16900462f840238bcd0042009c00785dd01820a542f980b508ea034c14180ed01d62f4435c8bd90dc23b5c1778244816b011c01181690bba030414a85f3179a06b40408be100c602a40778021004e003c3d380b50d7239b40818d7117ce125414180d28183343439285d10cb20422011c047179a1fcc0238bcd026a035c5ea82fb17ba04cc15285a50152009c007819900461f6c5ec4023808e2f340118aed054a169405480ef005e407c17b84931a8a39b406042f7805e3d1c72a419985120a3c5ec8bd7203e0b9a06bc133054a04d41778047179a018c01685cd0b823c7c6e2822117d62fa45ec8bd7052618fc80f8bdd0366035c85583790e663722011c13505de011c5e6802f003600b40be8e61017a02fc11084131ce22f5425c850305ea008a099c19902662f720ccc2a5026a0bbc0238bcd005e0bec5ea85cd1b8a0662099c13315da11d4152802f0042009c00780eb01a6422c14b8199a20a3952099c2f7015602c423a82a50b4a011c5e680a901de00bc03d841309ba04cc7368d4517aa17342e08beb17d23d240cc42f7805e11d407780b1008e2f3435c86e10183030409941b1808e2f340108027001e06c2152c02f1fd906c67e780ed17ba3d6c17d8bd4826b121400d81351cb62bb209ac1b117b200bc20984b909ba10540238bcd01de04d42768be7036a04e4736901f0b4a011c5e680a91a8a2f5427885cd020a2fac5e784811a7904d60d88bd9203e00bc20a85a5082602a45f281351cda1afc6a28bd50b822fa4217807a826b011c5e680ef09ba04d20d8c047179a03bc01781b1050e0a241428bd517ba2f5c209841509ba16943e282139d8210ca0d8c02701ff003c3ed40d78106011c5e680a901de00b400781b301ae2f6407f8bd5050e051477b838717d617341114145850e040e0168f9a81ff011c5e681b30106018c05482fb020611d42488493016a2f9c5f587551165035e0238bcd0366018c05480ef005e035c5ea82fb01fe11d4248849321562f9c0d88bea81af035c5e78107020a011c5e681b300c600b4278814501a211d42488493045242ac5f38beb05de06c63ab88b2828b035c5e78105020e13c40d88be3010600bc016841b028a137423d821317d60bbc40a41b181ae2f3c0838105005e00b424581b117aa13c420d84dd027a084e0238bcd036602a40778f810f8906c62458103808e2f340d980a901de00bc17d80ff81fe1d4c1c440ff9dce3c3c09c8fa10865035e0238bcd03660ddc11580ef02d203fc0b985250206035c0d88be31cf6180c6f041b181de011c5e681b301fe05cc05480830a4a040c06b8bd505f6076401781b108361374785888b087a3c720d8c5a508661c543aa901d17a1040e248848b17ce14a45f140d7810602a40238bcd0366018c1158169020602d473690ab0f4600bc01680d717d605142d285c70b8242245f48be30c7e18143134145808e2f340d980a901de00bc016841b09ba3c2c09ec2ef0449035e14a85cd01ad040e023802f005a11d408188150b9a0b2c564841a820711d45f5848108f62f9c5f18d872112196c73e40ff808e2f340d9822b0106018c054802f0de21b9c77380b508ea01d45ea80ff082a0a5423a802f220a104a07fc475008e2f34077802f001e1b345e88413114e2bb206bc22908360bbc26e888a80eb1bc478781d905f6084a023c0a901de00bc07f810102062f3c04080750362011c5f5828b052e0a4414a8bd917ba2f5c5ea901f068e019409e80d717c21c245f3840717c6224c23c8ed081af01d40238beb05162f6414a8bd501fe2f3c14b8bdd05222f5c1a3901f036202a406b8f6305e22f6c0a78aed1f8a01ec5e886b907523e1206bc075008e2fac14a8bd500ca03fc5e7829717ba0a445eb834703b20a2c5ec901f0362034404080a901de00bc3888f0f1e0a1bbc780823702e611dc30180d6827b01d40238beb052a2f541488bd703b20a2c5ec901f052e2f7406880ff179e040c08080a90b4a17245f082fd0dea0852023c075008e2f64142828717ae2f5409e8711028a169440e4145827a1c4403a804717b20a1c5ea828517ae07647d58075008e2f6407f828902021884068802f083639f481b413d81fe2f3c03a804717b20a245ee828517ae)) (q (ReplayFast.packedGroup 6 0x20747b185a505e20bd431d8bdd179a398c7f181459e8217da09ac273203e04d209cd01f04de0a5c148829517ba2f5c5ea82f1074a3d8c09acf0f1da61cbc35c82a1049e2f4c7c58aed00f610ac2128bdf17c204261e18114820b122424d8bd9203e003c2b28be717a207140d5813517aa019408485a50272041414b829117ba2f5c1788f151915041631d810501a504e6034806b15da226c5e64135801e044e14a85bb21bd04261d7901f001e0194139910b038e2f5c576808b052201a40694107851603b420141059e82305428e85f681af01a40b140ab8c420a4c06b8bd701562f842e083d90445035e3708621086a371485a82ef062e406483b8bcc816b3e1c84d40ab85261dbc788847b0c0a02ac83a8bd3016a42a2055c47b0eb618143f585250ede2f6405580b58b4a18b2055c60505261b84788800b001e1b7411181cf046e0d0c752902f179d02a67528bce814f109c8394075801e01b46c08bd70d721dbc5b180d31eb60a545ec8beb0c7e11ec314404783564282011c0ed04b900865e88aed0042008c5ec81a3015602cc058806d17aa3dec5ed82fb1fd20aa45e94021804a003c010828b1db100960058029003200ac0468b6317c62fa423b8be10b722b3a011c06d00462f52010cbd115da2f640108475001e034c0118bd50d2e050c5ee83a915da008405580b3048a1c7c5f48bd30b76332472090b6804722840d14021852a0a5c5ea88a117b9002e017802317c200945e78105020e002c23a847f08fa11dc5f58be717c614e4389845e80172f44053802117d601d40058be7016a04240238bcd015203bc5be402180462f840108bd50b62002c5f380a7016a04240238bcd01521fcc02040a7821200845ea802317c2011c5e680a901ae029c09a8beb0b6208645ee828f17ae207438c8767214e3e5436a8be2814f0344084802117aa002c5f3802317c2011c5e680ef014e407c5ec81b105160a1409c8beb17ae1ba42d88112826b04240108bd5008e2f3405480ef052e0a445ee8bd703660bec7b740d7821200845ea800b17ce00945e78047179a02a4077853917c6021406b813517d60a5c5ee81b31ea904d606b8025179e002c5f3853917c61494084802117aa008c5f08047179a02a42d882191ebe2f74302828f17ad035e068810900162f9c0238bcd01de029c80f8bd903620a2c142813917d62f5c371877101ad04260058be700462f840238109179900865e88021051a2f5c04180a9050e2f6480f8047179a018c1498bdd03661e9c38083a90366072a06bc025179e008c5f085250a721fac5f1402180162f9c05a802317c2011c5e68021004e003c2438bd101a6069c0758aed01ae04262718fca81af002c5f38025179e008c5f08047179a02a407787610d9e02142108be317be14e472b40b58042009c00780d50dc9002e016800b17aa035c1498f9b00162f5406b8293008e2f340da802317c213940128bcf020e041405480ef005a35c43758767016a3c2c0418085001a2f5c5f1840f06ba169457b82290c2a0c6432f40b5805a02d206bc00b17aa00b45ee80d70212407c5ec8287016b02d42d2822282132f74084802317c203bc0238bcd01ae35c437587671dce002c5ea81b509ca00945e7810500c602a40168f0b191600345eb840f051a1694114867b064104260118be101de011c5e680d71ae21bac3b38ee700162f540da84e500c602a40848f0b191613e2084c025179e041c80f8bd9050e38ac2d280b481af002c5ea814517b2407c1778047179a06d40118be109ca00b4112862b0441002e0238bcd00160bec0b98bdc8017035c5ec802317c204245f585b1026a011c5e681b509ca02a407780b500163c2a0b9cbd101ae2f640118be1004a2f3c0238bcd015203bc00d82ef05ea2f6c1da906b17ae020c0b980d501ba2e720b9c1b509ca1d8209ac02317c2011c5e680ef050a0a245eb8bdd05f6084c6b8410981ae2f640238bcd036a008c5f084e5015203bc14585f30ec201d60128bcf005e00b4041808517ae01d45f140d7808e2f340da802317c2139405480ef203e2f440848beb0ec200b4041808517ae2f8c06b81338c2639da084d01f008e2f340da802317c2139405481038b62010206bc025179e008c5f08047179a03bc1a1835d17ba0bec6b88f7f203901d62478613049605fc22f4041a06a36c42074025808200945f58021004e003c145807501da034a03ac02509122faa020cbd9203e011c5e681ad0152020403180d70db61e940208bd500ea0bec5ee802517d61a5c5f3802317c2011c5e684e5035a153a06bc047179a01045ea807505f62f740128beb00462f8423e90f480eb2f6403a804117aa008c5f08047179a035c5ee810320462bb43e88bd082072f6406b8bdd203e00945f58047179a06b4040802317c202a407790f71e15035e03a901f00822f5406b8047179a0084013800f08ea034c0758aed11422f4203ad01f004a2fac0208bd5008e2f340d6802317c202a4077802f01a20a5c1488bdd17ae0bec1a3807501ae05cc23b852517c618d422f402580822f540238bcd035a008c5f080a90b6211fc012810917b2407c08182fb03322f72084c02500462f840208bd50b62011c5e6828505122f5c5ee81d922120bec1e884e301833f2c5f3402580462f840208bd50b62011c5e680ef0042009c00780c1004a) (ReplayFast.packedGroup 6 0x2bb40078f5b01fe2f842138483090e2f8c5f383c1014e1d9c36180511d5a2f4c01d807880a3004457683c1014e1d9c361842716c619fc028807881ff0a1c5b180fe81d32d8c007817f17aa058c143897117a603a40cc817283470794111419980222bb401d902509062f8a0bfc0c717d60044576800f050205f47ae8bd70812207476986b902fe2f8423f814282ff0044576910d002240020bec28116c60044576800f01a211d4074814302e71f6c5f04143884e1302074c0110811031e5b1814280a30044576800b000600f401d8bdf17a63ab40ed907b05de0c542e2401180a216940748be10022031c5f4414f99a22f72028c0e917c200445f4805117aa16ac0634143801e008a028c05117d6427c66640e981d601445f5837f17b2124c0088be916c62f44034800f01a609bc14a8291052e2f545eb8bdd03b239642d282151e1e1cbc29383f280a303ac0088be900a216942d38be10b5203a45ea413d849e0a8a074ce6120e23d4a028c01117d201445f080c79d4e2f7c20f8ea701d600445f48eef0b16257c622896080a312140088be916c6003c0638bd500a22f640748f5a80a3031c5ea805100222fa431f8b6303822f44034800f027a2f7414980eb01a504f62408ff50fd9031e0088be916c607045e8817d17ce06ac09e8bdd02862f6480f863f018e1fb20a1c17d17ce2f440d5848100222fa45b181c100d2003c0748f5d17ae207438a87190f421d646d6860517c63fdc735413d890200445f48b6317a2003c1328bd90512432a063c06500222fa45b1806900161cbc3958f0f206208548728be3039e2f4c1e5804f006501f60a1818080a305f45f340118bba01a401c801117b20b4c7378ea30bfd004600885dd00722fac03e80eb1cc2007c72a90d7018d00466ff901f0bba00e45f5807d179a2f440088be70902069c5f08e5b09ca00740288d5117be3e541de8bd5081e169409e85ca80fb42f42ee803917d605cc0a78bdb00222f9c240817f09ba2f440d1807d17b206647c9870080fb12141698f5300f9068e5e88173029e2f6c0088be70bba00e45f5848102fe13745f08e5b00a22f7c873841d0ec61c1c3c781990a262f6434182d30bfd066680f90be82ff2f440d5801117cd05ce0a78bdb1ca22f84005800f028e075c0a88be517a200445f381ab09be05cc5ec901f075e072c3828eff212105ce2ee803917d63e2c5e99005056638ea0b1c00f01da3d6a0a2c0dd05de0184005800f028a2f640b98bdb02c628b20b9c14517b20a1c13d80830e1a0374177806d001e0c2c5e6816315fa29fc84380891eee1f6c5cf416381da0a1c0078475070e3d6c0128bea828b08ac14c807082870d0c80e407197ae1c341778bd9203e002c007807117ba0ea40b1814502860c2c1868303179a431c1ca90ae828701c40a18bdc82c72f745eb8089179e2f0c1a3881a80e301c418b830702b9051638682ef203e002c1a182c7203a1d4c3ab86bd1de2431c18e8bcc82872f645ed82ef203e0184038800b001e28b4182815c827302f48548bd30d821ccc35c8f1102722f740a28bcd0616050a0a2c6b91e2204e45ee80bd21522f4c36087330dc202fc0d9814305de0c34181813709ba138c83f41439c822f5c2938bd0827302f48548bd301aa003c18382291c82073c7928bd6826b42a45e9412fa03e3e3a08bd05917c5044e5e681b31eb1041e212842b022d041672e8bde818f031c5ea40d78ae6168201cc10501d62bb40838bd917d200e40898bd504e6407c09785a50b722f8406b8be50d16180409a84c108422f7c2cc8bd303a2085476986b91e8904d60e28be7004204d206bcbe90b722f842d2810501d62bb40838bd9091200e40898bd504e62f4480f80d71a8a1acc38380b1038a072c5f383a9034504be08280eb15da041c5ec8be9091200e45e881391dfa0c9c4b085ff067e0cf40af8337128e2484097892f07520adc16b866b05fd04e606b85ff0d162f92089c0bd0b76089c1858143179904162448be9001e04140838bd904e62fa401c8bd1203e044c5f2868b0bfe15942d285b917ce2f840e281ab0082139409ac1531799044e5f48039020e2f640898aed17a20c9c80f848901ae01ec35f8707203e12240078825002e034c14b8efb17b9044e72d815b2006007c5f2814f17be04545e6801117c2140420e84e312b904160898bd481af10ac2128bdf1faa2f8201ccbdb020e2f645f4848901ae02dc05c80bd01d62f44576803917aa041409c8bd7026a05140d581a903462f9a0a2c3af203e05145ef803d1e190516139901f05de3fa45e981dd00c20ebc005805d186600cc5f183c3010a2f8423b8eb10db209343ab8383048504d65ec8bdb17a22bb45ea8135179a09cc03083af203e002c0078aef028e2f9c28d81c503561ad40e34139820e2f645ed8be901ae2f440758aed091200e45ea8135179a04141398061075e407c005800f010604e41778aef028e2f9c28d81c50356373476d81c717a600f42d28bdf0b3217da09cc10717b20ebc7b182f90e2a1d0c3518330826b0bd43e8410581ae03ac0b3403997b22f441d780bd203e16ec854863b17a6180c7a2871b0d72390473982ef0e1a050c01c86ba81af2f6c5ec8489001e04145f2813901ae034c0458bd7026a2f542dd863b1cc6051209acbdb17ca04e42448163026a0ebc5e8416397b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x397413c8bde814f0094028807517aa09cc0088aed203e018473c4077800e2f8482c85a500ea001c5f0805100ee2f741e58485004a2f54139901f1cd639c426e8219179a13ec3504077800e2f841e58485004a01bc0088aed00a201d45ea901f001e422c5eb8e5520b21694184881d22162f7c769803d0d72358c2158be509e63c645e681b517cd00960038be1004a01dc5f5847b022d01de007800717c201bc0128beb08f62f8c23a805100ea2f54139901f00222bb403b811317ba422c8828e6a804b029c5f3805100ea2f54139901f00222bb403b811317ba001c5f0806f004a399a053c05100ea2f54139901f00222bb403b811317ba001c5f0806f001e120423c8beb17c60a5c77540778162001c5f0801115da014480f800b001e0c140a384f309f62f945f3848117d600e4012842f1f1204bc5ee87051f062f42003c00b001e029c0588077000e13741828146814f01d45ea807900222bb40288273014e407c260842517ca40cc5e840a780ea2f5403c805104e60044576901f0016003c03b800709ba051c177902a80f316c403c400780ee01ac053847708fa2f8c0038be6814f014403a8bd504e6407c020c041020601e62d5803917d5001e0088aed001e3bac7ee805100ea2f54139801115da407c3ef8beb00720a442d58bd7103a1c6476987670d72102c0038d6280ef014403a8bd504e60044576901f179a01dc2d2807917d600e40a1847d004101e60088aed00a201d45ea8bcd04e6407c3ef847f0206109427280c080ef014403a8bd504e60044576901f00c201dc5f585b108fe0d3c73c4077979a014403a8bd500222bb401c85ab084e0d3c3598edd004300845f3407580ee0a345eb829517d6014480f801115da029c5f4863f00ea2f4c78380790c0618143978be30d7a2fec80d8bde80eb014403b829517d6029c5f4863f00222bb41498bdd00da002c0ed80751b2e2f7c80d86c10e661fb45e8407583b601440088aed00ee0a345eb829517d60344061806d00162f8c302807520362f7c02e803307860f245f0861f084e258a053c077051a2f5c041829317ba0a545f5826f00a2004457680a717c217047b48fed20b20f3c5f1861f08f6181405586cb05de12dc18a8bcd03663bca055cbd7053202aa053c077051a2f5c041829317ba0a545f5826f00a2407c0088aed00c211fc06380a717c62fec1e2846b1cae180c6b783f5202e017436c8bd30e4641d2053c077051a2f5c14a8beb0c0a031c053829317ba030c028901f0532002c064871b07522f42064c06d03b601742cc86cb006617f410583c9078e19d415f865e818f00445768bdf0842029c03b828d17ae014414c80c70d9643ec5e940c780222bb403b828d17ae0a4c5ee814517a1029e03b829517d611fc146829317ba09bc06880c300da014480f801115da16942df85b7043e086c0538be3061238e45ef40a797d611fc5eb80830532004457684350c0a187c49b896308422f7c05380ab97a609b41278916814f407c0088aed00c2002c02e859920f60224105820905822f6c1268941074a0df4758408980ba166416e907a80ef01b40078eeb17c6022403b8be0811301b4007848501a600ac5b18be90b823fb203bc06d001e01dc5f3848701a600445768fdd104901de028801115da01dc213803917d6401c13b83c108ee021480f801115da0184005800f1e021b6477f875701121f742078bcd214a0c2c18b82ef212e2f6a044c277203e0044576806120621ae42d283a680ef11dc042806d00a2407c0088aed01122fa401c8beb04ee029c35880770b4a00ec09a40a780222bb40db8bdd01563d92044c3c100a2407c0088aed001e2d8c069848917d63acc053407984e204f2028cbd9001e01445f48089090a03245ea80c700de3d745eb81d900722fac03c82b105560a241268bdd01d21c4438a8f050f4207dc1198be3179e39ac26e905917d616d46fc9089202214943f28be681d30aac878826717a5032614385c121bd0226064808917aa031e1b5836d055a0a145eb828917ba0e8c005800f076e0d845ed81811fae2f3a044c0c900a200e45f580c70022003c036828721be38c47ad8f5d0f760d84044808d17ae2f3c5f1860510ea0d1c5ee900f062e0572064c0c91b862f52064c0c717c2004457680c917c60c245ef842117c2014406380c917c60c245ef83bd007203a45f540c980222bb47d880c881d311fc6a68d6103b22f4c09f8bd681930214028803917d60a045f0847f00f20044576800b001e13047ee8be717a206ac770804105de4292063c0d1080502660088aed01322f4203cc07917aa16940638c3117d616c45f0905910c2397423940c78b4a01445f480c71fb20ab414487910bfd031e028807917aa0a9c2d2800f00722fac2d88be1090a1f6c015841480f30a1c2014051801e2d8c028807917aa01b40b1848517c2169c0118bea80f301445b1800f0b5216ac5f58be1051631ca028c051105e0144037806d00d617743648079018e19fc4408322818f01440368bd500d62f34063910317b5031e028807901923cca03cc01115da01b45ea806b1f622f7413f811280a3031c5f58b630bba0044576800f01d201445ea85d502fa3d740698bd708120a24041881d17ba3c3c76986b900f60044576842d085e2f7c5f28fb51e9222f45f3405181d2031c5f58b630022) (ReplayFast.packedGroup 6 0x257a053c05b1f850266134896880eb30a46238c0b18ae307c03a8c3a80fb04443c3407b8cee1a7203ccf9d0d3901de0df8293074101d607083a9068e038a039c22d184901c630490b90695014e0298b6c80df12f425d8e5280db01b42ef85e712bd01b64b085ed130101862ac8cd680a300c412182490522017a023c04301b2063c8478170808300b400d820880770f842c6403987d6136201ac2bf066604941764025857e0ccc6624021871e3f82009c08d00da0a545b9400b80163134616824f188100461b683610301003e227861c801b188c2b782568017002c6e782531b35002e12a82511b25001e0dd81a0800b0a2c157400388924062000c00305de00145ea8001000e2ea47ff4003800a2f540068bcd00222bb4000800701aa002c0288bd904ee09c413a800317d62f5c5ee8be10072078c213807b016a3df435c400986821a2c0af4005800e000405c84408007000413a8bdd04e22f5c13b8beb04e62f5405980af000e035405f80b700222bb400585cd1c960c4418c8c6d09ba431c87186b880030004008800917c62f440108be1001a2f34576800517aa000c35c86e11da639ac82c84dd0b4a43843eb4009801a2f34008847b08f20022001cbd1000a2f540068bcd00222bb4003800100422f8406a8073006a000c5ef8e5d0262169426e8d451cda1f5a002c013000e02f4842801115da01445ec8013000e035405e800f1e8a1ae43608f110e6600945eb8527000a2f72012c6c10e661ae43b7805117b2004c000802117c2001c06a8e411c9616942e08beb17d218fc151824d01e6180c312401380020bbc0098bd5001a2f34003801115da03b45e887d117b1004e177802117c202c40068bcd000e03540088aed004a2f4c0768bd11e8a004c77880710d72421c39981e30dc204dc26e8f6917d219f400380ed17b22f440108be10c7e12043f68be70eca2f72012c007017a00845f081db001a004411185cd17d63d240af4021801a2f34008847f08fa00260108bea800300345e687f3000100160e98f24800300240008bd5000a00345e6800701aa004457680611db6000c01d8ef717a60bbc02040058016020c0408bd7179e078c05a4001801a2f3400380d5004a0e8c00086bf0e0e22c45e84001800e03540088aed00e6011c0008004804b00240068bcd004a1fcc0024047801a445a002c05117b200345e6800701aa02fc0088aed00c21e9c7808edb0f5a1ae4787800509ba01ec10a84050b4a10645f04025801a2f3400380d500222bb40418081015a2f5c5e783ff1d7d002600380d500222bb40068bcd17ba06cc004911917a90026004801115da009401d8bd30083076c00380bd044100960068bcd17ba06cc0088aed00c2001c06a80251db500d60088aed007a0262012c009001a2f345ee802517aa0bec40b40259ab200260048bdc80273bb475e8f448013001c5cd801301022f3c00482ef001a2f340d9801115da002c0078bd107523bb479186e903161d5c03e401385de00345e681b3000e03540088aed00c21e9c78087011dce00345e681b3000e03540088aed00c2002c00780ed17a22f6476b83a91aaa2f3c7dd8ce6801b001c0768025001a2f8427984f709fa2f9400986b9000e035405c80b700222bb4005807b1e8a01cc0838bd3006a104474f40138f3a00940068be109f62f9c5ec806f17aa09cc0088aed09ba001c06a806117a206ac0238be30a9e152c240852517d641643178e7a801b2f640378bd504e6009426e80410d721d74769800d00f20854009840a801b010435c8bd900de2f54139802509ba0044576842517ca01e4277800d17cd01060088aed17b201bc5ea802509ba001c06a804117ce13bc5f2842500f50106139847d200e001c06a804080df009400380bd028201bc5f084f709fa288a037c0250282001c06a80bd00222bb403786b91e8a4212037c02502822f6426e800701aa02f40088aed0eba01bc7e281530e3e35f45f28bd317c63d1409c85a5081a1aa423f8bdf17d62fec0fc861317ad01be3ae802502822f6426e801115da01bc5f3847d00ea09dc1388beb1f3e2f5a03ac007017a00342d28226801b11f43ae800701aa00445768061081e003480387a680df00440058aee804b001c06a80bd017202dc0088aed0016003c0a38305004a2f840288bd900de2f5418b830b063a0c545ee8bdb04ea0e9486386b90d8239cc39982a100ea2f4c0ed907b17be38e42d290a880eb09341d2827505de001c05e824f17ae078c1218343070101be0128be100f201445ec827300222bb40128be10016003c0a3830505de001c06a8e390982085c815814317be3f1476980ad17d22f6c35c8f6b17a101460768006804b002c0078147000e035405f80b900222bb407686ad17b2395468d831b04ea15ec33f814f17a9001e012800717c201bc028807517aa09cc0088aed203e0184007848500ee00e45b180d305222f5c04180a71e020b9c35e85a520360412053c077000e2f840378485001e00e45b180d3052e0e3203bc00717c201dc2d28d1b014e402427d911680ef01dc5f18beb000e2f84242800f00de029c1c6908b17ae181403a8bd503b200940288273001620743888f050ee208dc1a1849b08c2110c292816d0151029e03b8be3010a029c028807517aa09cc80f807717c602140088aed00c200940038be10b4a)) (q (ReplayFast.packedGroup 6 0x2ab405c81310ad6198c54f8eb9056a2d4213ec5f7099a0fc419683e11a863864713827d0ffe36ec2d88a45064305ac1d7427d875a05ac19041e983d209f4337831d06772a343538c9d14a90c767e6831d0cde0cec1d3caa70d4e327452d433b9f9a0dfc1c68a3d15322a5c4d4856b0d4e295c17f85171522128c334833b13b60ae40f98828871b0f841c6896480772ac42b587f72192177450b803b057a371a1c6c66f193a01b603686a714be44041c1c7b10f0a023c28482fe86ff19bc55686a7193a29721a3c33f0d1d0cee19d868e863b0dac1b7861d0ad220f41b983a704a7094c5518a93154e2a74543849f0639094e1c3839509420f8418e8a49156223c44f08a9f057219a4129431d86fe0ef42ef83b70d4e0ae44e8427d83d20df47e683f106ba13342fb832d1e72180c25083e11bae0cc46a18e1d086e097c1a383491c1e1a5c30f8e270ad215fc13e8eb919b638642d783b51bed097e1f08a4b148a04c42ad8a3e83d308ac0f483bb070619bc3c890ad0c6a1844121865f06d60dbc41e825f06e60ad41d383f107360e1c18e838d072a12841f083c51492298c0b583ab1a690f161de85df076d0ef63538a5e876f15ac75c86a70cd229621c1c37d03d20e0c1ae83bb0bee13341f883b7065a062c1de8a3d135205ac04a8537181d0ef625083e11c1e350c0b583ad06890eee33b8ba2876f0fc426685f7065a3ce425083e11c1e350c1d78344876b2e84316434594922ae455883450cc63cea1d7c6a30d4e23cc1b68a64875b1a8c525438386fa0e0c190c23506e638520f4c22b06ee0c840f4866f1bf60dac1b78107107a0e341d3ca8d074b1a9c52a438d871a0e6e55386a714b50e361c3838d072b2a643538a56871b12841c686a714922ac44f08a9f0cd215ac15c8252871b28d44e88a5f161629621c4c6690ad63e921c3caad070b1a9c52e41e986420e1414781e8870b0df41c1c36b020e0d741f88f390bee133419683e11a8605ac1c0ca4906ff1a9c51a437d951e1a8c546435d954e0d6e3518aa886b31a8c54c43319c4a38742948d42865b2abc3518aac86430a3c19081e9848607ac0f48428864308ec1b58f87063b238c35388f08637412429e400f889e003c701854086332a6c64d8aae862f155c32c86530a7a183c1864315802e3b52187cf35153508f6317823c861b155c34c430b87320c2631a869a860f01b44b243058aae159a181c62f21b90bfe2fd87f6828b0f8c26a406b8ade2c52034c3df0ad6051200bc017064e01a441a86a3106101a603580690a46059217ec52508b10bee32e84d885f302840d042f78c4604d2179cb91095a2e5a178c2f305e233a212ec25d1b650bd62bc862f22410ba62b585df0b190b9e2578e4885bb185c30e82911c190b561f482e8832306445c1419395562b945a18aea832306440c9818d17fd01360268e5a85a731540c98d7285770aec657835913050aee4c782bb12cd0b1e04a80008583278c35189e08567166c87742af855e298c3518a64855f1a943538ab8855301fc0428c0c854f14d42468ce4851b223444841db83b60a32152c29d11950a8e63e87af0fce202a150ce4509b10a663518954851b337c6668a2685130afc1998320850f12f425d803280cf28cc541837914a5018e031806719dd0a164c7891b053a255a141cd891b0a16c46af40fd81fa0f5a140c4d11cc909ee1eb8f510b4109e6067845884ef02ec05e8557012e1a7a0d9c823179506be5918b39034e2c820d6c1af035a069c0d98d18835f09dc0d281af19a509de6618cbc84e7022c3b6427183760d6c64c4269817a3fe2133cf310d1109960d581b519b9097617a8cfc823304640d042578aae43720eac26303aa135a129c111093e0f842a4424b9bd22e5a124c50b1d0a35ac2184245945e31fa11bc67b0aae1a7211ac37306d6239c353890284670e745174227815a176a112c5ff0d8906560b58f1b0e6a1cf43a286fd1cea0eb40ca42219a3a2ce42128d1e84372c1c74d81d6843300647104217891e1162109c08704d90846017801f025907e60b584a103ed05ce0b9870483ef36541a641ed91b20cbc47041e381c20a8439881ca82e73b9c0b941dd9d023d420ebc3790699074e0dd807883a3192429e41c7896a15841fe86790d3a2d440dd8c98838b15cc2ce8f7920a1070608e8127006505f60d2817c80ef0c5c03b400581da00120dcc5791d8506260dc8188837f039c79b41b780d234ea0d8ca0d16ed068e1388a1a8333158c1cd417f80b23a7a0bec0d91f7105ce0d68e1682e3120c184416d8caa1aaa098c56b0bc214340988e8282c708740f6414f9ab6051a0a2c1311625050e28e8d5b027f37bc07b84d6827b147c74e41398ae2410209bc67120b504d65008135140219bc3538c9d13a504d63518a02826334543c1412f9d4e057a08bc58f21a6040a089c11313aa281419689c88227044c508832f1465044e194832b1505041e3179018820b09b41b28e7682070ae416c40ff86420c8c14981a281e70a4c11440e98876191430340e38cde3272064c16b0699031e337852081830af43ea40bf83e61eac39b82d50b1d02e63b98a9907ba2aea059c3e1016502d62b586690ca102ce15c8590816316ec6d440af8cee157431b86988153178445d4099813202a44b540ad9fe6104a055c2931fa102a64b4809907b6) (ReplayFast.packedGroup 6 0x6d619e90d88327155c4574189802e31fa098c5571b5632e42a041178f0a30f2081ce6b0bb501c615e856d045a01c2074cffb0a8100ee074803b01e3148c18240e9927e00ec19680e901e20abc2ab801720aa286415e8899093202e4559856b092e34a465d836b0d3e19544d886211b5622bc0b490bb156d03c601d8557055e1a8c074832d127e00ec00b9055142e0af444b849901722ac42b58497197634a41b586550d3e26bc6d588af0c4205a485d8ab481d33ce44b2803b055e0c142ab9055065a24fc3518a8f0632286415e82bb0a12155c07490dd0606188455b83fb176e10d424e853c81d3155c82a8a19156615ac335883d1d72127c55040b9802e19dc0578cba814b15e45e3403b814a038c01d406d917e0d3201dc395014a00ec1c0806d017219bc0788aad135e278415c81f30a461fdc34887410bf615a42b680e9156903c6353894681d3041c3178e6b178d02e61cd837300da02e453189e111e204440b5821b1ab6285a05cc01706e60e1c25080b901d21a9c43e80f1107a0ddc52c8af30cda151c2af8e8f048a15ac52f40e98d4e238a036c36f073612841c380e914c626bc6ad8a17057a0de40818ab506e223c40b581f903ae151c3a48ec7156215ac036410386f20af42b6822d1c8601c43a486210f8e3d1c3368a9e81d3128405c86a713420dc4471816b01d2298407883770f222bcc7f0862f0a8e296452f866d1c6903c60b584a103ee151c83240e9857a15b411690bb06a218843a48f470f8e19b452c40b98d4e356c50540a59e720aec157803b065a0c1c0528aa9157212841b489e305720dac4d881f301e203a434e836d0a8e02e2078c6610cee2acc2b5882881d3226407440b991e60c3c0b580b881d3005c1c9839118fd0296157832d060e0da43518aa713c212840528a1720aa151c1b5836d135e23c40f9816b022202e62978b1f020502962508667065602942c3868904ce1f8c2c4904c814b14242868741153d01b633587c6807701b4337833b00da19bc1d380b900da24fc337803b0ada029454c86a714ae03c41b688eb02d603a424e84a315223d1c28b855b0ce616e427f40e981d23934310879b0f221b7c3a78377069a2852078ca9908762a5c17f8d2f0a2e1efc3e18a910f32128c3348d170f8e151c15e90551429029621d83e1094202942ee87f70a12023c3c1877d0f823a446598c650a5900ee01d806d0cde2ad43538c9d14c102e61bf806c814b0f8421d86b718ca0fea036c37d1e7200ec1f8806d0cee0cb405c8aa7156a0aec21d83e1014902e61ad801700760fc4036832d07c202e45b18193087602bc22e86430c7a37ac70f8df5004502e61f080b90876413c86040b98d462ada052c6b70fb20fea036c4cd0bee01b419683e1014a2a9c55a8ab9156210ec09883fb153e18847a340a586b60eac25083e105d202940b4820c814b350c05c81891a0901b65238a4314822924522843b07c2188c1fd403b92b2256c05280f1036a06240f483e100762a9c55282e90f621e1417f8509098a2d4c24e9081153900ee05280f1036a0d1c25081e907c2045c05280f1036a00ec0f483e1014a03c40da806c83d30dfc0784117814a03c40da8117147506d63378ec70af2098c0de81b481e30294078862f0af219dc34c869b0386098c0dad0830cbd03c61be8f39014a17dc266818902d20fc419683e11a0a03c41f08aa7156202e488040f183120f8468283ab07c205a4174835b01731ec43c287a91d22128481c808f0a5e132421b84e1036a20b407840a58172097c083895903d2045c05c825f063a0a9c5498a99152a2a5c2b582530d4e295c17f8321135218d444e824306d200741b689db014a0b1c47542a783d202e424e82a707c20cc41c682ff154a14245d682e886630a9c0f4838d154d0a9e5568385017207a412f831d06d60bfc15383218f222e2c74484e9056b00b463842a78c6a090c00e802d0569045e5218117147907a60f48601054d0c1e1d68a48854f3be4283810683d30df40f48f3884fb05ac04a819684bf195467282a71fbd07a605c84cd0bee07a424e83f1065a0f84106cd43055e083455c8ab1068a198c2b58e0f1d720e3c15e8a16841b350c3518321155107a61f88a43147a29045258a4507c204c412f8a3f066233943198f46822f0f845208a49148a0e0c17440b983d2141c05c8c2708b20f4c13e820d14762a345428a891516177c2b58307134e1a9c52a836906da276447481f30222045a183ca8d06d60e9213ec66f0cbe18bc5a78edf0f2108366138459003e00c413e8a93147a2a6454a8a970ad6094c4d48a950d4e295c1b6836911d602944ed820d058f02540b590cc84fb10d413e8aa3154e2a94543856b05d21ec43bd846704a626ac04a88ed0d4e0db452d425386d60dbc1b9883d04a509f621a82c704f900ee558803b0a12023c3c187af060e4402163c3e105fe142404784630f0509f66138459003e00bc556827d0d4e297415ac9ad06d20db4477837b025a0294163427d955a0dac1c240b986fa07a428380b90c023be205cc1e90a0e0d7479c827d0bee13341f884a1056a292455c8ab1155a02e4331856b1a86375c1a48eb8856b17dc26683f1065a0f846a1832105690eae3518ab2856b0f845258a4504be04c41748a3f0f6219e439484fe84fb184c30a8f39099a128413e8ab91562))) (q (q (ReplayFast.packedGroup 6 0x125657c8b0d084230240008495031e320a24acc9308423252249c5ff0b39124601783f6849309244e1448b9b8a02c46b7447580ba0fd2238cb7b083a2de2233ce6b0b7222da148c2910485118e30c861b011a0c5222dc62f1add016e02d83f688a32dfc6db84211b7909264db8249137d111e14f8504888b121c2b341d18cb219540e8424987be2d8486240cb880a092200bc0cb18ea0fa461f8b4900aa005c4fe8f96872f082433d83970aae0c34074848f08b604c4221c02f03010e5e1cb8236888319ec186443f841208cc0c4443d852a1a6a21bcc750196410408e81270661039663a812901c910ce28f80c709b604fc09744318a222782217c16b164910b659a8500885310a4288850f13d110a64ee850d13b5100e33b82710cbd0f1663a89fd078a3b220b3c51f02ce136a1f1c3e9209503961f483e30806039426c42c78812094c163442786ce04f220fc50f0075105688d85a287c7410463a83e30195103619a8eae86bb0e2c1ae42718cae09c2140c3c7050110262ba840c8553020415444038962312a1f9ccff183501ae334806a844f195411342c59c4a38bc2108bca84e319741388daa823f197c7a784d11a6d00e632e8c4b0586047c01c82c487db0af479043cf94ee178453d43ab8d46061a1acce3d12a90b3e7f088051e8d0b0615b8a06854331ec6008b651a25086e15e90ba838f198c0e341d198a2086a010c0210765071e3328667144101f632981d08043008416785dd0ae201f43408b63075500860e38683055e0db401040e58966094a010c5dd00fa071c01d82c10ae200843518ab5151a23c433b80af0a2a0d841ac8a9f07e6292455382bd054100860e3802101c90b3e01d81c7859e01f45b185dd038e15c434083ab960634241e842718aae09c2167c2cf0be2061a167c36100fa04f4167807d0be200840e385711272262c4b683f31286234415e8677015e14544bb82a112fa0d662ab8131079e09c6138869c859f17c42f7807d0bba260c160c57107f9071e2f885ef130501f603e835900fa17c44b9407d80fa0fb2089c35b02ea155c03c407d86d201f40898683055d044e03e80210d0617c408981c700fa17c41d541c78a2217c41d28571004217743528a11223a07bc5ca873d0f0a1054741883d081101f6342836d00fa0e9401086830bba0b042b886a3142e23c419582b702221054265407d86da01f4167408f9fc21264187407d8bba00841d285f10d0e19dc2b8840303de107c5ca873d0f0a166c1ea807d011e3a0c47e88f91d1a071a20fc8df00fa10561ea859a822f34e408881170e7910460b785d283a319642ab81d10619103e3528a36881b0f942cd440b873e3d321d3c6a3074d102652c85f114dd0086010836907d9101e6b78fbd0c661162010c3b30042101c205805d0bba0e9433d8409043a08141b583ec88170e942b885dd0b35101e20383b2881315c487983c317ed101e1d284038bba44721f6c6a507d90ffe466893d02d6253a192c67b07021a6c14a832486770f9c19d43fd87d2166a010c6a500420fb21fdc29111390fce1f985f11216258c116893e87e73bd448c43ef92e614344bb41679d4e059a1f6c9470be225521f1c5750aee047a1ecc0cd01760ab21d9c3d90d060ecc4b243d98be217a44c343d386660b2c129433b8ae20fbc19d43d1848a070469542f996c61774163c5a307ca0b1a104c67b073e0be20f5c56d18210596018801f041105860f5861a809b05840268164879f12bc32f433b848a0cea1e5c39d01a504ae02084be823f04ac08f43c9878a135c26a83e303810f16258824503820fac26d43bd8afa19642bd81c109ad0ede2e68500876b3a1c26b43af82420ba20c3c6a512a903e607c8186875b415424a86de87571a944ea43a78d4a23921c2c3851e35047e08f8032874b1a0c15d42cb8596343a1cdc6a30d4a29da1cac5550a7a111c22884550f950e3631c863701a50e0e0948d248207040c80c437d857a08b4150432d856e02a2150c43b094605ac59e8532818f157c2b3403b807607a4063832d03d20a8401d836905820df444b8ab911e2154c28a8d23153e151c2af8557070e2a9c50b84a3056e0e0c1b08a491d1e15b42b58ab507762ac21c1c37707163224524437d8d46226447985151a462a842a3855f0aae2aa4251838714320adc336837d06c2292c747856d0ad60e0a1bec5151542128c1bb838b14960df474b4387871e1b7c19a802307710e160b588c287072acc1dd8ab686fb05a40b5837d15510e0673f869a86ff19dc0b7865e86fb12bc6d5405f8c5e017a1bdcdf500f1017e02f84131df109ce139869a86bb0e3c43b830e86b733cc75282f98abe1a72150c367027a00ea003c079000e1a72131cf430159089e32c865d044d04f6676813d0246147c26d856700ae11c413182f881cb1a8c50b403b80760d840f440a381ca028a00bc017054109ce00b8272850f005c143417f802e05fa0e0c017038101be00b806e82df005c0b74349802e3baa1a3c01720f5022600b8088868b005c6cb4023802e008a19dc01719a90cc600b88728643005c65d431d802e3a8a187c0171a510c1e00b8c32858b005c16242e9802e2efa166c01705990b1e00b83ec854f005c8454253802e394a069c01701a500ce00b8032848b005c722421b802e391a106c7bd0f6d07a64a386a712c9) (ReplayFast.packedGroup 6 0x13ba17dcf4109d50bb60068c7905da0be602e8ce285db0bb40068333057e31e41b7867b063e0e7407990ef0052338c0c487e085db003463c836f09f619ec1e982e581ca02dc062849a85c72d8c043800b1b210b86013802b097d04ae0b2812a85bf22341be42c7873e0f2a161c565031209e61ce869c84d31a9c48440a7814e0a7a12fc42d09fd00361b1800c820715cc33b862f0205090e6e08d030c35074e0ef858283a318d431980d280cf19dc3178067020d00361b8800c838f0e4451740cb86a240e41158071886a3ef2006c83d001901be257807d080500361b783690556003433b80af01960eac10781c704e2430c2ab830d03a601ec03c862106ee06ec0568dab0a8211ac236806f0c020aec03881d1001613ca037c65900de16820e3c0cb075619dc107828f02f5032e33b85790c5e0f3c21e80cb08ce176a0c9c12f09b505ee155891b131a2514469828512fe08b40b58d2c81970c0c31785790c021132033ce6b014901063518972801b0dbc00640398d4e284a006c369001a09c406583ab12ae019c00683ab008204a432b8038808300341388307001a09c406582c30cb6195c32e8243055617e426680410326255c48d81c702f6019a0e3c2e31d9e002a0c9c19301960034138826883270104065800d099a17e415582c304e2195c121865d0cb605ec1718ecf0016268a0bdc4d905f613ec23a404181960034138832705be10cc02040cb801a0b84065401787c6005a065c65b092501b64dd8095158100361b4800d019601b40bd803b038e003c163417b8706032e006812904f201b61b483ab001a046c03682eb05f2131409480cb082901b6006806d038e0c1a0b3c503131d01b6006822503fe15cc1c0811b068a111a020c19309d9003603682ed06d205ec0f7804102ce003c006416782ce09e2020c1ef04be003403e8041070211541bd86551b56060405d849a84bf0c1c12f827989da09a6172819282f701b417681ef06d205ec006c3ab001a263a0bdc06d02ce0bb42b9905102f6003c280417b80da0bb4828843502ce0da40bd85ff1fb60f54237826912f225d44b3850b04f109a62ff83b304d20b96351835884d30aac6508de505a6234415288cc82f701b417690510ae6059c280406d80da349419c817b04d2003c01d82c787560e2464684cd058e29f40348a70858f0eac27e4269899a17e41558d2500760fc41d583db050a37c20bdc55721860ce421782690bfe0b94163859d097a194c0bd42698aae0dec32a82690a7a120c24d863b04ed10be172822484f325fc4ba88d3085e2512036c33904f2255c19c827900da10cc033c6a700cd09e619c806d064e10cc0c9ca6b0325097e69582790a3e196412f84db0c3a3ba4121400d931a262448d8945050a0032036c2e500d914062ff8f7880db0ce41d58501082a0f5403685038d4e255a183c3ab060d14066958659092513f6353898e89f730fc0b2417b82f601e221fd0c3088210fc317839689f315e43178fbf22420f3425f42398c5e37e41818c5904723f420e9c0af0cee074a226c67718b202ac2e9443d879e06e2038c9a514f2284c51c80711501074e2ab813103a601ea205c4b516a10e2653c843d21721132079c67b081500e6161803901e60e22114c4ef0b41032651c86a714a5019e5748adb14a62b345738a3300ce127c11440679206294c0338a3301922b7a27bce911c7d13b601d84cd09da1a9c53c8a7d14e201a453644ed959a2b9c1ef806c898b046c092855721860cc42d0846b0a8603a42a0865503761a72065c3d500da0abc3538a7d14e2032c536406d92062b6c5298067159a28cc56f8ab91d0a05ac0364453946218ea18cc3db0631071e2ab81c70a7e19541bd418f80760f6c26685f718be108c6a1818f1afd11365728ae715c230942268ae4887b28ac5728a51108e26fa211c90111f623dc03488fe8703187430b863511390dee2ab837a86fb23144048879109a227c60188b8860f0df4353838085f70b7430c82fb0c66293213cc30704f10e266408877101221e45f6886484530af41c440f3845203cc21e437d934a239c5098a6914e228e453a837d15010e065758ac514662b6c4e2890315be0df452942798caa194c13c84d90c3a0fd42298a4c860f1954329827909b2379c77483070989083e36b820f0d350c261d083808487090c744830884f3007c32984ed09ee108c30c82790d3d13de00f801d0c6a18cc12184590c390a3e0c281bb0b3d09e6744828f074200c413c44f38d4e2712278c1bb0d3d13be7a787f489db1a4c6cc8616862b0c54275865f00623992275c3150066218c26444e9846e08242ab8441073a40ec07443e187c23cea207c6a3081d0f3e3178677060602ac34d41c79bea41820c9c39b0d4a064c3518a368327071c3518a1114e629ec1e78a6f057a128c2b59126801f155c18b8193001e2e62272d0571f791386068822889bf135c823865518a505ee0bd853e8973137c26584b889bf38245d284251c150bee17d82ec899710ac20e8ba6889b294411689be83c33fcc0f08c6c80a315fc028844c898303ac14f43db89820f6c56544c98c3a1316148861687b70f6c1ef8ac289830f741ef8abc89732eac2108e10896f32cc5f88606889b113430e44ad8d46234224ec6a31231111e2ff8fda853f2b4414f85d9088d0b3e7a38489059d)) (q (ReplayFast.packedGroup 6 0x27cc251816b018214cc02785690321021e05380ff015a1a8c4da808711a903fe05f86a30fc6154c344850901fd029e05381d38b0a1a8c40589eb0fc6414c01d41b78b0a1a0c00581b7075506e615c82c0836f01bc1b58206836b1a8c46d4191886a08ac30e418f8a4a141a0c3c23d047101be352806f053105ee341800c80df01bc081c38f0dbe040c0b7c28b06d620aa0b2c933124901be341800d01e601ba0b1c1f3012a30b2094c585025105162588144829306d400540698bda01a2023c1a5008d050622187ca80df00941d2836d00dd04ae5b88698816700ec288808680df0dac037867b071e04ac11b8361051e058c0a0406f82560d840a48677028202cc037828f02c712740f986a3128623444b6816312f902ce24e81f30d4625cc4a180b312d9058e04a816b0a6e2ffa0a4c12b02920506341800b0281054615b82b91255052635189191272261c0f9832c82831a8c493413b8a1a127c893412b804a17aa094c3dd007504965b384211b3d046e753815509b503ee7a1886281cb402c34c403590420cbc409402587560db41b581290ae2046c07280250d060d8467d8125192200d419d8414814703ec13d40358252046c0e382ad01aa009410483ad1922432c072839706c2061436f838f006a028c1778683223a10542dd81dd095a06446038b0d18460a82094c11b01ca00941c7867b0dbe0a2c73f41258592058a08dc40d0049040e19a83b881cb035c362868301ca17fa012c6a3004a0db40c340ff8e820fba056c6a30a1226d428687411371029e28487410851026635189ea804b009401a80f2810f044482e8b2b0d11009604c8035004a1a8c0438a1d1392237c0888553014e1a243f187370efe02b2053ca1d0a22285a043c0990d4625cc33380990d4600d4012808713ca029c4f086890fc61dfc627883d13dd021e04386a311a2199c0128da70e7e1fa43448511156a0eac04c86a311a200943338da70e7e1fa434487351d2214442848a8d07de0c145538ca3094239340b58a4881e71a8c06240878d061b142ff80d701323a0461b848b0ae60eac01a81030606041c0438e0081cb02bc3178677020e0c3452640c59696249a04cc0250d460eac6918487093603ac6f9810b006a259449c89270a2a02642878976815b434416b864f1439026615b832b01320b5a053c43113d50266750880a810f19e42b0840b18420b4203bc2750752078a02ec25518c1013e81f8351057a272201ac683001500962ee86c50041002e1b88363001a013c005802502823d1c2ad8519076d002e027800d087e0dbc00682bf0016013c33d803500ee0174094811b024a0264789405d801600d47c5804f001a0afc02e85c3010e04ac01a804f001a0afc0058f8b00ba170c33d833300ee021c04c813b02b9021e25984b1010e0be47b0408785ca094a03bc00b006a3e2c006804f0b760bac02ec33306d2289c03b815c806b00341b48333057e03cc0c2800b0cf60c7c1ce889d006a04a40278b8f059613e41d5817a806b0034199867b0596002c02782bf006a021c04c8165097e017400c8fa880bb013c01a81b9001a0da40058333057e19ec16580870132059425f837f00aa2fbc1a381b7063e0e7444e80f3030a02bc056805c813315c4183859a810f013c01a851f09bd00d6005804f001a0afc01a8087005200641708c3521dd021e300804f001a0afc1998b8f0cf60c7c165803509f2002c1ce889d06d203cc1298203060e3fcc5998697030a159c0a88f9700bb0abc24a83a702f500d600580350052006405b80c521de039424d4035801a002c27d867b07a61802005c00d009e10fc006836f01321ffc15f804f18f204a408d805d06d20aac3008035010e2d8c005880c806b013c0068c7902520ccc15f803502360dbc02e80990c0202bc10f87ff06d20aac079867b02de0c5406984ef00760aec05684c1021614247cb800b1346092204cc00d057e0ccc027803518f204a408d836f00ba0da433d831f171e053427c839d048e0aac33d85670d2e1804171841080bb19ec2b8843f0451013e41e800d009e076c006804f01320c14006804f01320ccc1b782bf01e631e48308129006a017485a83690cf6053407f84bb055613342fc84e9001e0fd4767800b1346063a04ccc7902520da433d809900ee1a6c66682b503c9026619982bf051203fc15a8cde80bb013c006867b00ba3aac0ff8ccd0d350176006804f18f200d408d849303ce0cc40618222809f013c02e85f9001a19ec15f8333064604a40a4814d0ace3edc053803a80bb0034199804f0cf60afc191814d060a00341b483330cf60afc191804f029205340928129059601740ff830703c217fc14f81e880bb00341b4833306de0aac33d82bf009e0494094831f073a0b2c11486590ae60cc42ba8e0d010e0b8c2c98b4905bd013e00682bf066603cc33d82cb03020c8c1b48c7906de0bb415985f9099a013c0b282ab088213a4182800f1a0605445c083f90076125404c88d1119a0a946f8404f801a0dbc63c82b302ca0bb419982bf0cf60c7c1ce889d01e60b2c0c084bf1f52074c027805500ba090c266803b092a12b421142b3801a0acc15f867b06660b2c1b78c7903fe080c17d84e88567003415f867b06660b2c1b78c7903fe080c17d82ed06d20c1c2ff8c79040607fc1b782b306622ecc16f43078b2e) (ReplayFast.packedGroup 6 0x10042408e32801f055c24483050a46002c07e815701ca02fc00780530aae004474983050a3e126c09683d71bea03b400e80e9026609b41ba40fd817e03940078011062e09c4182836503ea1954257811f0292148c07e820c83eb02fc18b80e504e207d4337865e83eb02fc2ab836301ca0d940088317060a3a4c28f827b00c5055e2ab8011017e0c5c220830d0d3e19546d5906b0c3102fe0728557052a125c13a86551b5602fc34f81bb06ae418205fc2950aae125c13a86550a7a2fec6d58653059e076c0fa800b060a430c05680e502ae3a4c0088233019a41841b2851f07ae09ec05f429581ca0a54186848904e90a5618285570caa19bc29e800b04f308443e54275858618ec18642118a3e0842072c0e50caa05ba072c0e502df066c6d540e58336197432c82c30aae1a7418280110a8203941b3844f06e20dcc0b78253023e356c0ac814d064642a4106c0d700c505be2ab8541061a0b0c24480e5089e126a0b1c00b0022325a095c6a5191d037e0058340819f26245078a33144a01ac10684b6817711ac69340b98bfe166a008c0cf06d6155c1b0830506da004412b812b0d3e0e4c1ae81810932039c01680df20d235bc05c401186da033c1b08557002202ec24c81630606037c09841638022155c24c807d06da0d8405d80e9060a058c291851f0a01058e1b680110932039c182836b01730da429184cd0bee081c0378162802305bc067836b0aae41541b090c301720d741908af30772195400583270a7a36ac0b48275019a18d40088bfb0bfe33c42d182c1001a17aa13ac557019e430c05c836d0466033c24d4233801e18ea0dbccbf1b0900f601b803d18bd033e2ab8361019e120c1b680e881330264690414185ee281206fc1411ff5037606e8b5701c22e4a06ec0df01ba35a207fc2b701fd05e667a859c82eb15d42d040db84ea0c6a05fc28907560d0471b80bf12cd036606c80db1ad9032e3ca87490195029631781c7060619dc05240c5806a031204ecb49013a2d3406040a588b6029476287ff1c1a13d4113413b8bca04ea07bcb29124d018e1d58285040e38dc0db404780160dcc5d9836d0a4a1184239844b00c6158c29c80d30342011c33d80f6808f0aac1d58285008d03de119839d0d360a5407b814b02420ba419240f7875e0c7a023c289068203dc023406380160db4144837305562ecc292846100c614fc32a869d0d320a5c7c480d3073e0eac1a08285008f37746218d6519d6011c699406382ee11cc225837317660db40c5846102f205d4069826f04f2002c14482ab0cee19ec20d83ab0682051c1428ddd188633ac6b28de31bbe018c03f80d90086069c23e870e84f309e403c42c38aae0c3414b869c82a3054416b42c1923626344a28e37162e24a215fc2b91909068e650889518aa37446f282d3034505f6292845e82e705cc0be40879826021a0e4c7a50e16072215ac66f17163f4434d4165806a00340b242b38a1643fa157c6a715b50ab61b582ae84e70a9c13942a5821637cc7538ce280e308ac0388532854716ec14a90a8854323840888a1e853f25e41958922853b342c3458d06827704ec4fd425d99f20bc412e4163840e234c4c2891b1252058c4b742998d462592145c32721b108765988f1a81530a4c0544201843a25420fec8210d4e20ca019c20103fa00ca144c035185d0a1e166835e84eb1f2c5fd8ae284c716c423f90ea816319c42fa868c815702c4055421984c6104a044c2191bce3ba40444253817a02ec1d042498b724262123c0cd20f1091657987910abe0742121c911129a0a744bb423d971a37642108dd481571e440558b8a847310745c842299af6360c2108b5a8447218c3e5421f80361242092c66f0612033c2af81f4820741b484c8698817f04946ce4035829202fc0818d5b006a20e210ec913053a260a05fcd5b017e084e0f882038756140a0ffcccb12f107d62298b8a83e30eac4c741e789aa0f9c0e041e58cb22c0c12241e187363cba0eec51f07a209141f384d48247048c1f48ce283b741b46e08417079a14f20eac56f1ecd06e60dc857707f9074e10e8286837310240e082d4836f0aac15d86011b3506d6088897481e725dc079898a832318bc052404781ea011a0bdc16b13e905860b58e74827728142ef89fe81ff142c63540f3893e142c5da40c19f2e11ca05fc209070d02ce2248160815b082433d82c28153034414b8b10814f022c10940998caa0e52043c04f02fd019e22781750a8100361b6800c809f00c459d400d82f603cc006404183a227da00acc390b62318a006c3ab195e1a0c006836b06c21a8c02780150372321c48c401586c206dc02780410a2a1a8c48e89c70ada118442c899513de32dc42b89cd10160a8c11682bd0fc607d40f887d50f7a129425384a30c12005481e404186c2019c25680410b0a02ca033c04f0ada029c03380990cce1a8c4e6808713dd029e35189c8810f0af409d40678e8214240e9404f86d6021c2c2804f00ce145401d80a70d462702053c0bf0d461f8c56b850f1015019e0db86830b0a0d8428a800f014e1a8c4cf88d5137226f40b58d230a3e00ec0ea80670a1e17dc6a540a78b0a02fc0f986a30fc606e440580a900ce107c56a404f810e04d428a804f0d4632da027c1b706c2003c28a89c710161f8c3a387930d4606d44e689c913de)))) (q (q (q (ReplayFast.packedGroup 6 0x128c3fb82b70e6a1cfc74886af1c7e10d401085f5130615b4083898a8043148c41980c7000225f425184dd0cde00844a1801511a2261c05a856f1306262c7de830b06ca00940818241031210140ee8537024e2be2026c03f1272003407b8927002a23446d381110e7a1e140198e98808f00044be84a3007e003407b89270a460054468893912aa011c4b98da70e6a3a440fd852e808f128c26e8523018e159c0a185470a5e1e5439c8043960e042c0c940218a460054468800112fa00fc49c800d12aa05ac1bc8149124e03dc0108977094607ec0fb403f801a25543528d5b131d00f608884a102d60e146b38f90804300544688f91021604448678972802b00344aa801121b200843a38737002a24e4006832712aa0dcc1b883671232249c4a1813d21a231bc4238b8503ae390c0858983131607bc0b4822b0342139406b4021802a003406f8ca712ee19bc3c58021195641942ee85470aba0d9c09e80ab12e6009410c82b3130e17d417a80f3130500860068015067a037a00ac337001a07c2008c6a5131d00360718149124e263c062801512e614544c780250292249c062801512e6147c4bb850f002201bc21b89830c020aec00683351c0d00460f7802512ee143c2a98149124e031400a89731a46151c28f88330022031c4be8387027e128c49c804d172a046c39a873f06d637cc3c487e91d523ca427386891caa261c17a80208067142c0124015802a263c1b6836111a2250c08b883d12ed00561b6836111a2250c69c87350f12203c291813712ee159c4c38015004b009486c8025067e07a2012c29912cd00562a382b2802707446b7400f8c5e19dc38e80a4801710ec0b58d311f223c6c0d4873b0e6a1cf43e08e910e8a1bf47268531207e065c32584a9095608bc11880930122181c2408ecc800f191c68b400180220eac009800104ae18e42ab807b2186001c6d581bb0311001e00380f100160044009800f0002155c03d8677002a00941b28235087e01e40dd854108da30bc60240258026000412b8639218600940cc8188804b001c0788052802b12d4009800704e2003c078800b0002095c31c8557060601ec18286770022430c0ad8d53031206640dd854108da2fec1ba82ad092a08d2009c001015e155c181813100f619dc0038397002200ca003c00f0002095c31c855700f602bc33b8011218605dc1b380070cba36ac030811301a60c0418980eb02b9001e00780010cee430c1b383050022155c0098015015a11b40034015802600042ab83030cee088a009c0f1001600441b9806300020c142ab884501e2095c31c90c300f615040dd83030cee0d9c0c4801102ee044c01a800b0a12036c2ee801303de005435189270aa6099c20740158002155c03d8541002219dc0bb8367022600d40b480f106ee058c78480c8802700940b3400f81e2002c000855700f60c1433b801121863a4c0098015108a150429e81bb007a1f3c03c8159029a0484007403d8ae209ea00ac001002615c42ab8e9301e2002c182851f04f6155c000830317f63cfc41e80f1015e19dc00a82230932011a00ac65d02dd004e0098557000201ec33b8011002a1504019c1bb06ae01e200ac001060a147c861883d0022155c18180131d2603c400582570c7202bc33b8f3f17f6005432e8223093206240cc804707ae04b41ba801d0562041200ac0f10016000412b86390aae0c0c03d83050cee00448618dab037601e40c488a904f1004e078800104ae18e42ab830300f60c1433b90c30412062403e8397107a05640a68121001e14f473585d70622088a007c1d302d9000607880150132155c00080cd1bea18ec03382328003430c00a883d001e00442ab80430002195433d86950a7a36ac83780128003430c41e800f0016026400885570d3a0b0c06980eb00020e845ae8147182d000686180990586034c07380eb04ea180c0c485570d3a010c01f8271002a008c182883d03b6003c692803516b203a42698457012e0934136865f097a14ec019803b099a17dc1f88eab0002054c0d18dd103b236ba000c2c5092a09940008b47161206cc59b817316bd000601e81b715e200046078c390ea2313204bc55716b2014e005801106e9010e04c8042807f026401f80438ca60c5c13a403f802a155c861800f02ee20f4008803f046e1a740a386550a7a004e2ff800b068210d441e862102ba03ac0e8801302e20eac2cd803b099a0974067403f802a430c00783671a4a002c04c80110d2a0a5c13a818906e617fc0e28062802b155c34f844100220c3432a8dab20d614f47a38b8b013200fc1b38277002a35bc24d8f3f02e2011a00ac5570d3e004418686551b5606ec01f8367012e0a4c220908d03163d1c837853d1b822e2c292803b00860eac4c485f7099a36fc1418265002a014c06c81c88087155c18686551e7e14f201fc00f1a4a155c34f844100220c3432a8dab20d606ec7a3906f0a7a37043298b8b0016149405f809703024234149801b005e02e401d80bb007e11b4050403f86ea186412683ab0f96262423085f7099a36fc141826500a61e7c363801501b200fc04d80431951005600a8c668173004405f82770aae0c3432a853d0ca62e2c0b880b8817f155c5c5800b001e1a7c2208011061a19546d581bb1e8e41bc29e8399069203ac60b406d80da23ea029c54d0a96) (ReplayFast.packedGroup 6 0x51c07780990142011421584251af232946d08b1d1a7d01160228b5716362d045d784c3031a233a022c065083a2e1c5d88b5516322da459f81d9078211dc0708045034a0322050c0bf1bd208e204cc015045208f41ff824b03b2069407083a909720a5c03d80cd195a1d445de409181220ec40f14091834e06946634077835201da035c76b0ed21cdc3da8ded012204d44c8806b1325025e5c5855d0f22070c6b782a706aa094a046c00100810216018802b03b9019e1e2806680f300c4120840680d3147c03c4041815a010403480a114e901e604b80b880d31a94849804181c625fc35180e300222b7a00ec51f07921604016801d018e126402081d10206034a02bc0110109011e045808d0c3900ee31980b2807300ec01c8105002219bc33b89890292011c4fd867913e2249c03489e2808f00040a4866f13ea19e44f8867b139619dc023836d06c223744e78099057a032c3c089e31d0a0f5422340478292325a01dc011007600e400086770cde194c0a482250bfe3f6c0bc80471cae3ef2023c2611e5900ee090866f0cee2624082867b0cf200ec72f84cd080a011c18c83f11d0a38643c1909900f21ebc7138dbb220216b407f4047824219bc33b8989007610142668e5f020a052433c8d1b008e03e4031821f0cee19e401c8d1b08c205241d1836d06c23d440288d8519620fdc0e6805718c503e60008e1907be2b9c56e81e106da0d8447f8a51022205ac65880f91a91011e3378679020a19dc4c4803b1cbe13340908d1b023610140a4836b06e608d40888cb102b2084402d8e051c320f7c02341218cde19e44bc411b8a1631a207fca2b01fe2b4a01cc011007219bc4c740398cde052401c811b0242265c1b589f8824319bc33c8001158e19dc4c4867b02920484514899d06e60dac11a83650542284c1448195141104862b78661056e22243ea87350f6e04844dd806b136104861b5823506ca0a240428150823719bc4c640398cde19dc4c481490cf600e44e58141026a15bc00081490d4e275c1b6836111ba026410d89ce807300043378677131219ec08d8a0f1452188c01c866f0cee26242b7867b06da0d8447082bf1411046e15b80010cde19e456386771312198408d8ad90ade1f4c35387c114e201cc1b08a4e82370adc33786771312000433c8ac70cc226342b787d50f6e01ac0124119880a075208bc01112e90416008866f12e9040e11f846281fb19e42ad825f1fc103de08c9083198102760a4809c81e7125c04740f18bfe0ff2067c0af038e19dc24c80cf031103b60a480fb08bd03a683e869881cb128c03840df82922fd206dcea919e212fa06cce81186e0b42067c55f064100566a38d4108422d12005c0150015033600a82628193005476640c5802a1d82061c0150fe102fe6f48b928177157413940718e8a3a440b58071207d02e60f281e709ad02d60dd81bd15e502b6353897c8047038c1238023016e030c158402380460c72050c97d0d4e038c4a7409d81f6116204dc25104aa3632021c043127502160da8928810705241458083064e0a241b68001006a3f841b083b9010223241b5894507b202142a3897f127624a4469891b094619b40b58e8f1d1615a43cd874f07da40fc4c6822b00461862042c0230d3d020e0a486a30189020614f8035126101fe4f388dd012a265a00ac00d0d46005404e881e802b005404286a71091005603f8083002a1bec38b88550019005604d808100fe005441390450292204200ac09b002a020403f8001017d026e00a87f8810b02b40a48001002a020404280a10a3a436c1b28567064e151c05c879b0a62214c43780b5013502e60a480a1015a0d940008015013a020437f874f017202ec3cb81d71ab6213a05dc08100fe02fc3fd40a18102021405086f90dee1ce474880bb207214cc251883d114502ee05681490002005404e8803110a214c4528111160e356c42f40a18292028400a809d010201fc3fe8851208a21fa050c01501421a9c40340a181760524040807f208a028205fc197016b042c05a40bb8d4e22aa05cc8510f2e219a05ac51f19c634ac0df8e570ace20041544015802a02b604e888f0d4e231a052c39901a500561b9809d0292005442880a18d4e216200ac52300fe020c1b3813d194e029400a886b10d221b428580a10ce202c434688710bba0f7c12d4015a0ca151c03f80830f2e1d243a5878d0e2e1cb400a8883110e21ec43f82b301620d3a00ac07f01061e5c3a5871710aa0052052c081010a20fc41d87970e9a1e6481c8001108502861b3886910da020403f834f1a361014630819d1a8d02760718836813723043cb409982f6273a04bc0310b0208ec30c82170c39024e334866d1269024678d90d11331009e0138de680fb1144238842b084a36d203dc07b1c5a388c2108bc880f701ec70d8425177101ee20e842b178101e620b841900621382037c3c50246019e0a2801707d2049c82f809c80c31a9c4a8405f9bd20bca013c02d004e0f2410f402984d6067c5f940218052006410240118d46003600689550022052401040038006017a029c03503d90136000835a808f00d40d8404382ca0eaa01fcc750371000e31880028043008465389768043249c291800112fa00fc49c800d12aa13740238169009a25cc06381430086148c2b38547007e24e4336800112fa)) (q (ReplayFast.packedGroup 6 0x8ac148810f021a074412c81cf01aa0a6c06440ada07210d42508e4d026a0c0c7de8093002204ec33583e081571a746918038814f02bc08380a381f60bf2050c92706d6026204fc525097d0276292845c810b14940c24043806a010a01dc0d1007501be28f806e800f0f1c003401f803e021204dc67703210266353805c804b101401240118022261203fc01100fd025e00882ae80db0044036409380222622048c0111c6d022e0088c9e8113004465a408780220a1203ec01110b901ee008885a80f300444254077802227c203ac011136501ae00889e680d3004456040658022234a030c01111e9017e008890280bb00444eb405b8022273a02cc0111395015600889ec809f00444d2404d802228ca025c01111cd01160088944808300444b7403f802226ea01bc01112f100c60088996805f004448d402b80222372014c0111251009e00889568047004447d4021802223da00dc011131900661f28174802b12bc0204013978a037a004c5ff007d001e268805a8003148c000400583e60b6a000c7f7000a001c87c8ea7000200c4009802b003e03f40a4866f1bb600bc1ea85dd1cc60c9c87e80c7029e057c085800907ce003413486a700c2206448f400986ce3d42000c83d000a43e43fb866f0ace157c000814f1bde040401385930cbd000600a85670d2e157c00080051cae1fdc0038ccf21f23a9c41e802521fa0aac00983d50012177473183270cde05240af810b0502006400d805b1a6e02c42c984610932028c16e819b0092062c0d6802115ea384c57a80dd00ea00dc04d8fc71ad1006e0a4842706e9006600082810912052400c801b09361f3405b8bf90381006e1f484990bf607f41c6401980b6164c1b380a2802b2e2c2af87911e8e001487c83d500121fdc2ee8e63064e43f400380010cde052401280150032006c667900f0bf6025c2c9836701ee044c10781a102160084615800d0d4e2534285894a804301ac4888915161e243a00dc149000e001487c8f470f222e2c2af801500321fdc87e866f0bf6164c051812f06ea0d4c6f7865e803300145c5855f0f223d1c00487f721fa001c3378149084e050c00c859320820dd41a9811f025d006617f80159e8e0014058802721fa1e4400980010cde0054140805b1e0607f41de4015800a3d1c5c5855f029e04ba009c0050fee04241e180231715001600a80090fee43f4003802500263f8457987910a8e157c31080050492017c12180210bf6080431c862f0032022c00d8d908033001c00080410032062448b81eb12190086000804100263f8487e80070fee1e4400a8005004a092402f8243094600246ad86210bba052405880d7012600644828907122e245415b81188027356c00980210d2e159a010c4850cde05247a38d5306a60862009c0251cc6403c00c800721fa004c4844019802a017c004866f0032039c2b380490037006c0108029049e36842128da28053374c212823c8043006c2158421047a093c6d2401b8042006c1278b8d083a2e22010cb69049e2e1a00cc05f003200845b4825515fd008600d8255160a1074580401b96d610745b74019803210ac210805d1b49006662e84251b42095462d40159cc6396c0aa80eb0096006400d801f002a068487e8007000219bc22280c70936034c0a4837506162d2200ac0010cde02d4420804c80271a9c00640098fee3e2c00390fd0292081c15580250b323aa40588fed00be005467880210002159c653855f0aba053c0098459093602f4004863b00f6190400640098fee001c0a48e63040e165487e8001070201e46ad8c490011004e00084991692011400940158fee001c0a482070b320004337805501be039c653802909b6036a003c00704d6013c7a38b8b0f22070c00385231cc61fdc0a480650da2053c2ae86f3002a19bc034805902bd01a610581df044e17ea032c04f171615743c885230fee001c000866f0b320d941308d6f00ca12645d98473058e03b2032c04f17160d94291855d0f22398c87e849b066e094a027c0070a46398c3fb80010cde12248328697009e02c42cc836504c201947de8f41048a126419b809c80cb1224731866f0c7602f424d8473066e03b2027d0650d2e156c2af85230fee001c15180151cc643f4000866f0292304c02786d1022a053c01285fb0b4a0e3406a8499011201f425c827f06e6060c0d68065097e0d9426d9027039e003410a87150d4e1c1c1ff81cb04410196368808702bd008e2ad8fb2802b3e2c003c0230cde0054136800720ca01262af80ba800f0d9424c8523009243f46ad8187002a09b42b38547017a329c115800100820ad4310800d0d4e25344a4800712a501266ad84990a461fdc87e80bd014e0054653826d000219bc0a485fb06ca049415a861101ae01a406c8e8109dd011606982a718ed0056291837306ca00940df8d5b014e329c0a4866f0ace157410c87f721fa02ac000828f0096157c2ee8e63049a01f404f80e704e6034c022814b00920054114823d034a0764125826f01c201dc25c829700f6033414e8bbd1c52369423d80c2809309bc0508091035e012420e8bb116aa2cfc596847701c203d427180c4809306bc050826f00ca03745ab8b8916822eec5b58b2f175e01dc0ec80f5077e132c02480c9052e11ec03d4091885610940488d78808b09bc0008ce302be) (ReplayFast.packedGroup 5 0x234057809d0022009c0a48041005200bc04482071b1d007e0138149003e00d40318029005e0104021862f009d00d601f81490069007e01f8149003e00bc01ac36b0511007e01f8149004e0d0c01a808d049a007c01c80a700520a24020883d00a200da00fc027068605242138375001e348c243801e807f00fc101401f811a009c1a1801f044a0bf4828403f86d6080c02c802700ae3c6c39a873d0dfa01b4021836d0e8a0234013807706ee3f84030806500f601c4251803e80c30184072806880f7015c046827d00c901de046802702c20192036c057011a0d0c0a486770c5e02bc1dd85791d960ddc10e822b0146187a02cc057011a05240358031004e0d0c1b6802b00fe05ac0cb86fb0ef2016202ec3d519c50166234846507aa04a421a843b0022006c7de80d707f622da013c045001a1a9c1b08026809b0044045892716ea013202accf10271014604684a300ae010c1b6806502d6025403886f7032d013e23082b90dbe015c04681490686004402181f30cee316405782d906ee1cec39a87c10e8a18341a5801b0456028c7e6403b811a18847a382b90292013c02b803b0126437462c800f0a8e0ddc00d843b00a202040178e3f1d2a33da028c2b9043a0b5c116873509ee00fa027c08d08c218841a18051003610ec31180930cee4374107807b0556021c3538dcb045a013a028c461011a18841a188b7031e026c04986a7004e00ee3108623003635bc11588b7086a3d1c046836d00ca11840b5903f0e961d343bc879908ca14cc251806c805b01f4095805d019e010a004c9270012151c01680390d3a0ddc02c836d013100b6004854700de0c0c05840098012024c493809900fa033a004c031011a249c00480ad005a006c03986a70f8601743cc836d0a5e05ac015402d811a01540568039068601f4028803b0ae601dc21a84c905ba00b4353809f01e6017203bc08d00fa14b4353879500ba1e04047805700ee00ce01984c68013169400440b18ae603c2029c04b0652014a04bc097129900667548018815b128408b404386d6052402b8011012615ac266809120ce1ecc39f8005812200440178029000a0b6415b8042800b07cc86a8004815700e424c869d092e0d7202bc2a506da0da4071805700c901ee246809c80b304ac02e805900f6125c24c807d019e023c18780931a3601dc0128d7480f70164095805d014200ac03f8537011a02ac1c9838b00b602145fe4059814204ac02e905500b2249c0468031005601f403d8d230156015401c838b07220e4c250869900b605ac15e81f9069a06ac3a5874d0e2e1bf43cc903908f20624035807f1c9a10e40568197026a))) (q (q (ReplayFast.packedGroup 4 0xd9c00384db07d60a3424c85670092003a003c009001a002c1b38127000e12c400a80c102fa123c074400f89621264063856705ce15740528286801b000c00583670012001426b8145076a0474146808d0932031c2b382cd1bfa01242ae80a506bd001628f8008800700241b4800d0016000c002836b0cee0db402a8139002e006463a817f099e019a002c0570006006c1b4836b0122004415d8c7d0f661cfc2b680048007002c004836b001a1454001800f0c0100360218009001603c41f4836b0cb2194c009841480130524013800d0426002c004836100b50026004802c801b084c1b080450016003415c8023042602341b580ad0156151c04183771d2e05ac032400d8042008c1098039107a023400f800c8043009c01182130042002c02b808d015a02ac2a38384804f0dac109402386da084a00fc0571e361cf43c2849f0065003601e802280170034005836b0405002e101801f029200d40058029011a006c01382b9008200bc041803b045a0ddc30590b919ed002e00f80270292006c0468057001608b4018806b06da00ac03f827d0df61c5c3e082590c82182a018c027045a015c0468f1b043a1cec1bb87c100e6024c62c86210c160102005c057011a009c0a4803100ea01e4005836d11ad00d6021801f004e0d0c33b820f0036) (ReplayFast.packedGroup 3 0x133400985151a36024c2b58669002a1a9c02f82b90012023425181951d72042c02e40158cd20ae42b5800300960234251816b1ece35243108085037a13c2009c0090a2a346c0498149000607fc01283730142014c046851f018e05ac1f98d48801f0014022400d8292000c03140078016002400184990a3e051414680af0a3e031c33b8515071a0ef406980a918b100161b2800b0012001c329800f0022001c33b80930ad60024266867b0cc2195400181490a2a006c00284d709aa042c1ea90c1012e1ea43d980250f6a1cfc2d986230099001e004851f0012003432c800b000e003e023801c800f002400680030016)) (q (ReplayFast.packedGroup 1 0xc004806f0006002463a801c8007000c0048515000e024c0028025012d00160068373001214540018097001e00440a4800d0142001400380090bee) (ReplayFast.packedGroup 0 0x10016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27826 : (runProg 6 (evenMask 217) (s27826,get4 s27826 0) p27826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h94 h100 h104 h112 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27826 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4082,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R Z5412 u120 120),Z909,Z909⟩,⟨Z1770,Z6919,Z1770,Z1770⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7750,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4434,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5648,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z7059,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z427 65),Z5049,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,Z6724,Z1368,Z1368⟩,⟨Z2237,Z7268,Z2237,Z2237⟩,Z3469⟩,⟨⟨Z646,(R (R Z5178 u20 20) u84 84),Z646,Z646⟩,⟨(R Z1575 u63 63),Z6816,(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u121 Z2551 121),(R Z7468 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4140 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5476,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,(R Z6942 u80 80),Z1822,Z1822⟩,⟨Z2825,Z7813,Z2825,Z2825⟩⟩,⟨⟨Z296,Z4554,Z296,Z296⟩,⟨(R Z1203 u20 20),(R Z5678 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),Z7135,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1390,Z6748,Z1390,Z1390⟩,⟨(R u76 Z2284 76),(R Z7305 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3522⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5235 u100 100),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1600,Z6842,Z1600,Z1600⟩,⟨(R (R Z2611 u118 118) u122 122),Z7539,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4218,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,(R Z5524 u100 100),Z1067,Z1067⟩,⟨Z1894,Z6980,Z1894,Z1894⟩,(R u64 Z2887 64)⟩,⟨⟨(R u71 Z324 71),Z4703,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1268 121),Z5723,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z7178,Z2136,Z2136⟩,Z3357⟩,⟨⟨(R u76 Z529 76),(R (R Z5111 u20 20) u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1442 u84 84),Z6772,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7373,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3572⟩,⟨⟨(R u71 Z749 71),(R Z5307 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z6868,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,Z7616,Z2649,Z2649⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4358 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u94 Z1107 94),(R Z5594 u100 100),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1924,Z7018,Z1924,Z1924⟩,Z3018⟩,⟨⟨(R u7 Z342 7),Z4964,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1319 94),Z5855,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2196,Z7212,Z2196,Z2196⟩,Z3422⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R (R Z5133 u20 20) u84 84) u100 100),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6793,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u127 Z2439 127),(R Z7427 u80 80),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3645⟩,⟨⟨(R u65 Z847 65),(R (R Z5360 u100 100) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z6894,Z1729,Z1729⟩,⟨Z2668,Z7693,Z2668,Z2668⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u84 84),Z5429,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,Z6924,Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),Z7769,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4451,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5657 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7068 u80 80),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R Z3095 u58 58)⟩,⟨⟨Z436,(R (R Z5060 u20 20) u84 84),Z436,Z436⟩,⟨Z1373,Z6729,Z1373,Z1373⟩,⟨Z2242,Z7275,Z2242,Z2242⟩,Z3473⟩,⟨⟨Z651,(R (R Z5185 u20 20) u84 84),Z651,Z651⟩,⟨(R Z1579 u63 63),Z6822,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2570,(R Z7488 u80 80),Z2570,Z2570⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4154 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5486,Z969,Z969⟩,⟨Z1832,Z6952,Z1832,Z1832⟩,⟨(R Z2849 u63 63),Z7819,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4571,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1229 u84 84),(R Z5685 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2100 57),Z7150,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R u76 Z482 76),(R (R Z5086 u20 20) u84 84),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1395,Z6753,Z1395,Z1395⟩,⟨Z2310,Z7325,Z2310,Z2310⟩,Z3534⟩,⟨⟨(R u7 Z713 7),(R Z5248 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z6850,Z1614,Z1614⟩,⟨Z2620,Z7584,Z2620,Z2620⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4243 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1074,(R (R Z5529 u100 100) u120 120),Z1074,Z1074⟩,⟨Z1900,Z6988,Z1900,Z1900⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z328 71),(R Z4724 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z5766,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7184,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u76 Z574 76),(R (R Z5116 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1464,(R Z6779 u80 80),Z1464,Z1464⟩,⟨(R Z2423 u48 48),Z7381,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3593⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5324 u120 120),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1695 65),Z6880,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z7636,Z2656,Z2656⟩,Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4375 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 Z1116 94),Z5606,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z7037,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z366 71),(R Z4991 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1328,(R Z5866 u120 120),Z1328,Z1328⟩,⟨Z2216,Z7225,Z2216,Z2216⟩,Z3428⟩,⟨⟨Z599,(R (R Z5138 u20 20) u84 84),Z599,Z599⟩,⟨(R u126 (R u94 Z1539 94) 126),Z6798,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2507,(R Z7437 u80 80),Z2507,Z2507⟩,Z3652⟩,⟨⟨(R u65 Z854 65),Z5373,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1755,Z6899,Z1755,Z1755⟩,⟨Z2674,Z7705,Z2674,Z2674⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4127 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,(R Z5440 u120 120),Z928,Z928⟩,⟨Z1805,(R Z6932 u80 80),Z1805,Z1805⟩,⟨Z2758,Z7778,Z2758,Z2758⟩⟩,⟨⟨Z262,Z4464,Z262,Z262⟩,⟨(R u71 Z1171 71),(R Z5663 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z7073 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨Z459,(R (R Z5064 u20 20) u84 84),Z459,Z459⟩,⟨Z1378,Z6735,Z1378,Z1378⟩,⟨Z2256,(R Z7293 u80 80),Z2256,Z2256⟩,Z3500⟩,⟨⟨Z657,Z5199,Z657,Z657⟩,⟨(R u127 Z1588 127),Z6831,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7508,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1041,Z5504,Z1041,Z1041⟩,⟨(R Z1839 u40 40),Z6963,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2863,Z7831,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z315 7),(R Z4610 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5699 u100 100) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z7156,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322⟩,⟨⟨(R Z514 u12 12),(R (R Z5093 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1419 u12 12) u20 20),Z6758,(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7336,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3548⟩,⟨⟨(R u7 Z720 7),(R Z5256 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u64 Z1626 64),Z6857,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2632,Z7601,Z2632,Z2632⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4263,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z5575,Z1079,Z1079⟩,⟨Z1908,Z6997,Z1908,Z1908⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1282,Z5794,Z1282,Z1282⟩,⟨Z2171,(R Z7191 u80 80),Z2171,Z2171⟩,Z3382⟩,⟨⟨(R u76 Z581 76),(R (R Z5121 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6783 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),(R Z7400 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3606⟩,⟨⟨(R u1 Z814 1),(R Z5340 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z6886 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z7650,Z2660,Z2660⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4399,Z141,Z141⟩,⟨(R u7 Z1132 7),Z5623,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1963 104),Z7042,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4999 u100 100) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,Z6715,Z1346,Z1346⟩,⟨Z2223,Z7244,Z2223,Z2223⟩,Z3445⟩,⟨⟨Z621,(R (R Z5151 u20 20) u84 84),Z621,Z621⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6806,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u121 Z2535 121),(R Z7450 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨Z871,Z5388,Z871,Z871⟩,⟨(R Z1759 u100 100),Z6904,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2683,Z7710,Z2683,Z2683⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4134 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5452 u100 100),Z943,Z943⟩,⟨(R Z1816 u100 100),(R Z6936 u80 80),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7801,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R Z4508 u100 100),Z269,Z269⟩,⟨Z1182,(R (R Z5669 u100 100) u120 120),Z1182,Z1182⟩,⟨(R u112 (R u104 Z2071 104) 112),Z7092,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1385,Z6740,Z1385,Z1385⟩,⟨(R u112 (R u76 Z2275 76) 112),(R Z7298 u80 80),(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,Z3506⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5208,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 Z1594 127),Z6837,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2602,Z7518,Z2602,Z2602⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4184 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1053,Z5519,Z1053,Z1053⟩,⟨Z1876,Z6969,Z1876,Z1876⟩,⟨(R u127 Z2869 127),Z7852,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4644,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R (R Z5705 u100 100) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z7170,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3351⟩,⟨⟨Z519,(R (R (R Z5099 u20 20) u84 84) u120 120),Z519,Z519⟩,⟨(R u76 Z1432 76),(R Z6764 u80 80),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2336,Z7349,Z2336,Z2336⟩,Z3566⟩,⟨⟨(R u71 Z742 71),(R Z5282 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6862,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2645,Z7609,Z2645,Z2645⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4303 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5589 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1919,Z7006,Z1919,Z1919⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z336 7),Z4937,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5812,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7198 u80 80),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u94 Z1481 94),(R Z6787 u80 80),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u112 Z2431 112),(R Z7415 u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3613⟩,⟨⟨(R u1 Z823 1),(R Z5352 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1714,Z6890,Z1714,Z1714⟩,⟨Z2664,Z7669,Z2664,Z2664⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4416,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1141 7),Z5641,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z7054,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u65 Z418 65),(R Z5026 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z6719,Z1355,Z1355⟩,⟨Z2232,Z7255,Z2232,Z2232⟩,Z3454⟩,⟨⟨Z635,(R (R Z5163 u20 20) u84 84),Z635,Z635⟩,⟨Z1554,Z6810,Z1554,Z1554⟩,⟨(R u121 Z2544 121),(R Z7461 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩,⟨⟨(R Z887 u20 20),(R Z5405 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,Z6913,Z1763,Z1763⟩,⟨(R (R Z2714 u84 84) u120 120),Z7739,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,Z5413,Z910,Z910⟩,⟨Z1771,Z6920,Z1771,Z1771⟩,⟨Z2719,Z7751,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4435,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5650 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7060,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3071⟩,⟨⟨(R u65 Z428 65),(R Z5054 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z6725,Z1369,Z1369⟩,⟨Z2238,Z7269,Z2238,Z2238⟩,Z3470⟩,⟨⟨Z647,(R (R (R Z5180 u20 20) u84 84) u120 120),Z647,Z647⟩,⟨(R Z1576 u63 63),Z6818,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2556,(R Z7470 u80 80),Z2556,Z2556⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z5478 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,(R Z6943 u80 80),Z1826,Z1826⟩,⟨Z2826,Z7814,Z2826,Z2826⟩⟩,⟨⟨Z297,Z4555,Z297,Z297⟩,⟨(R Z1205 u20 20),(R Z5681 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),Z7138,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z479 76),(R (R Z5079 u20 20) u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1391,(R Z6749 u80 80),Z1391,Z1391⟩,⟨(R u112 (R u76 Z2287 76) 112),Z7313,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,Z3524⟩,⟨⟨Z705,(R Z5244 u120 120),Z705,Z705⟩,⟨Z1606,Z6845,Z1606,Z1606⟩,⟨(R (R Z2612 u118 118) u122 122),Z7542,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4223,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z5526 u100 100),Z1070,Z1070⟩,⟨Z1895,Z6982,Z1895,Z1895⟩,(R u64 Z2896 64)⟩,⟨⟨(R u71 Z325 71),Z4704,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),Z5741,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,Z7179,Z2151,Z2151⟩,Z3359⟩,⟨⟨Z531,(R (R (R Z5112 u20 20) u84 84) u120 120),Z531,Z531⟩,⟨Z1447,Z6773,Z1447,Z1447⟩,⟨(R (R Z2346 u110 110) u125 125),Z7375,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3585⟩,⟨⟨(R u71 Z751 71),Z5308,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z6870,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z7628,Z2651,Z2651⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4360 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R (R Z5595 u100 100) u120 120),Z1108,Z1108⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7020,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z361 71),(R Z4979 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R Z5857 u120 120),Z1322,Z1322⟩,⟨Z2198,Z7219,Z2198,Z2198⟩,Z3424⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6794,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u127 Z2443 127),(R Z7432 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3647⟩,⟨⟨(R u65 Z849 65),(R Z5361 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z6895,Z1743,Z1743⟩,⟨Z2669,Z7694,Z2669,Z2669⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4122 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z914 u84 84),(R Z5431 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1789,Z6925,Z1789,Z1789⟩,⟨(R (R Z2743 u54 54) u61 61),Z7772,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4458 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5658 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z7069 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3117⟩,⟨⟨Z440,(R (R (R Z5061 u20 20) u84 84) u100 100),Z440,Z440⟩,⟨Z1375,Z6731,Z1375,Z1375⟩,⟨Z2244,Z7276,Z2244,Z2244⟩,Z3475⟩,⟨⟨Z652,(R (R (R Z5187 u20 20) u84 84) u120 120),Z652,Z652⟩,⟨(R u127 Z1583 127),Z6823,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2576,Z7497,Z2576,Z2576⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4158 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5497,Z1023,Z1023⟩,⟨Z1833,Z6955,Z1833,Z1833⟩,⟨(R Z2850 u63 63),Z7828,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4579 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5694 u100 100),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z7152,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3318⟩,⟨⟨Z486,(R (R Z5088 u20 20) u84 84),Z486,Z486⟩,⟨Z1398,Z6754,Z1398,Z1398⟩,⟨Z2313,Z7328,Z2313,Z2313⟩,Z3545⟩,⟨⟨(R u7 Z714 7),(R Z5250 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1615 64),Z6852,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2623,Z7590,Z2623,Z2623⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4245,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5530 u100 100),Z1075,Z1075⟩,⟨Z1902,Z6989,Z1902,Z1902⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4904 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5777,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7185,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R u76 Z575 76),(R (R Z5117 u20 20) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6780 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2424 u48 48) u63 63),Z7393,(R (R Z2424 u48 48) u63 63),(R (R Z2424 u48 48) u63 63)⟩,Z3594⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5325,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u65 Z1698 65),Z6881,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7637,Z2657,Z2657⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4383,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1119 94),(R Z5614 u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 Z1951 104),(R Z7038 u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4992 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u94 Z1331 94),(R Z5869 u120 120),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2217,Z7238,Z2217,Z2217⟩,Z3430⟩,⟨⟨Z609,(R (R Z5142 u20 20) u84 84),Z609,Z609⟩,⟨(R u126 (R u94 Z1541 94) 126),Z6799,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u57 Z2509 57),(R Z7440 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3653⟩,⟨⟨(R u65 Z856 65),(R Z5379 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1756,Z6900,Z1756,Z1756⟩,⟨Z2677,Z7706,Z2677,Z2677⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4128 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5441,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1813 u100 100),(R Z6933 u80 80),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2761,Z7780,Z2761,Z2761⟩⟩,⟨⟨Z265,(R Z4470 u100 100),Z265,Z265⟩,⟨(R u71 Z1172 71),(R Z5664 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z7074 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z461 u12 12),(R (R Z5067 u20 20) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1379,Z6737,Z1379,Z1379⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z7294 u80 80),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,Z3501⟩,⟨⟨Z663,Z5203,Z663,Z663⟩,⟨(R u127 Z1589 127),Z6832,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2589,Z7510,Z2589,Z2589⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R Z5506 u120 120),Z1044,Z1044⟩,⟨(R Z1843 u40 40),Z6965,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u127 Z2865 127),Z7832,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4612 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5700 u100 100),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z7160,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3324⟩,⟨⟨(R Z515 u12 12),(R (R Z5096 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1423 76),Z6760,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7343,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u7 Z722 7),Z5266,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1633 94),Z6859,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2634,Z7603,Z2634,Z2634⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4283,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z5584 u120 120),Z1082,Z1082⟩,⟨Z1909,Z6998,Z1909,Z1909⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z333 71),(R (R Z4919 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1288,Z5805,Z1288,Z1288⟩,⟨Z2177,(R Z7193 u80 80),Z2177,Z2177⟩,Z3384⟩,⟨⟨(R u76 Z582 76),(R (R Z5123 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u94 Z1474 94),(R Z6784 u80 80),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u112 Z2428 112),(R Z7402 u80 80),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3609⟩,⟨⟨(R u1 Z817 1),Z5348,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6887,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,Z7660,Z2661,Z2661⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4403,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1135 7),(R Z5629 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7045,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u1 Z392 1),(R Z5000 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z6716 u80 80),Z1347,Z1347⟩,⟨Z2224,Z7249,Z2224,Z2224⟩,Z3446⟩,⟨⟨Z625,(R (R (R Z5154 u20 20) u84 84) u120 120),Z625,Z625⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6807,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u121 Z2538 121),(R Z7451 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩,⟨⟨Z882,(R Z5394 u120 120),Z882,Z882⟩,⟨(R Z1760 u100 100),Z6906,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2689 u20 20),Z7714,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4136 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z956,(R Z5461 u120 120),Z956,Z956⟩,⟨Z1817,(R Z6937 u80 80),Z1817,Z1817⟩,⟨(R (R Z2769 u118 118) u125 125),Z7802,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z270,Z4514,Z270,Z270⟩,⟨Z1186,(R Z5670 u100 100),Z1186,Z1186⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),Z7100,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z469 76),(R (R Z5071 u20 20) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1386,Z6741,Z1386,Z1386⟩,⟨(R u76 Z2278 76),(R Z7299 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3517⟩,⟨⟨(R u94 Z684 94),(R Z5219 u120 120),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u127 Z1595 127),Z6839,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7520,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4199,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,(R Z5521 u100 100),Z1056,Z1056⟩,⟨Z1879,Z6975,Z1879,Z1879⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z320 71),Z4688,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1244 57),(R Z5714 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z7172,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨(R u76 Z522 76),(R (R Z5100 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1433,Z6768,Z1433,Z1433⟩,⟨Z2339,Z7355,Z2339,Z2339⟩,Z3568⟩,⟨⟨(R u71 Z745 71),Z5283,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z6863,Z1659,Z1659⟩,⟨Z2646,Z7610,Z2646,Z2646⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4305,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5590 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1920,Z7009,Z1920,Z1920⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z337 7),(R Z4949 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5814 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7199 u80 80),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3390⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1485,(R Z6789 u80 80),Z1485,Z1485⟩,⟨(R u127 (R u112 Z2433 112) 127),(R Z7416 u80 80),(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3620⟩,⟨⟨(R u65 Z840 65),(R Z5353 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,Z6891,Z1723,Z1723⟩,⟨Z2665,Z7683,Z2665,Z2665⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4423 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),(R Z5644 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z7055,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z421 65),Z5027,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z6720,Z1358,Z1358⟩,⟨Z2233,Z7262,Z2233,Z2233⟩,Z3455⟩,⟨⟨Z638,(R (R Z5167 u20 20) u84 84),Z638,Z638⟩,⟨Z1555,Z6811,Z1555,Z1555⟩,⟨(R u121 Z2547 121),(R Z7464 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩,⟨⟨(R Z888 u20 20),Z5406,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1764 u100 100),Z6914,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7741,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4103,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z911 u84 84),(R Z5415 u120 120),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1773,Z6922,Z1773,Z1773⟩,⟨Z2735,Z7752,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4439,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5653 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7061,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u64 Z3088 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5057 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,Z6727,Z1370,Z1370⟩,⟨Z2239,Z7270,Z2239,Z2239⟩,Z3471⟩,⟨⟨Z649,(R (R Z5181 u20 20) u84 84),Z649,Z649⟩,⟨(R Z1577 u63 63),Z6819,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2560,(R Z7472 u80 80),Z2560,Z2560⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),Z5479,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,Z6946,Z1827,Z1827⟩,⟨(R Z2847 u63 63),Z7815,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z298,Z4559,Z298,Z298⟩,⟨(R Z1207 u20 20),(R Z5682 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2097 57),Z7145,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u76 Z480 76),(R (R Z5082 u20 20) u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1393,Z6750,Z1393,Z1393⟩,⟨Z2295,Z7318,Z2295,Z2295⟩,Z3527⟩,⟨⟨(R u7 Z707 7),Z5245,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1611,Z6848,Z1611,Z1611⟩,⟨Z2613,Z7548,Z2613,Z2613⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4235,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,(R Z5527 u100 100),Z1072,Z1072⟩,⟨Z1897,Z6984,Z1897,Z1897⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z326 71),Z4716,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1271 121),(R Z5750 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7180,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z535,(R (R Z5113 u20 20) u84 84),Z535,Z535⟩,⟨Z1459,Z6775,Z1459,Z1459⟩,⟨(R Z2347 u125 125),Z7377,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3589⟩,⟨⟨(R Z754 u80 80),(R Z5310 u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1692 65),Z6872,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z7630,Z2652,Z2652⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4364,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u94 Z1110 94),(R Z5596 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z7023,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z363 71),(R Z4988 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1325 94),Z5858,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2207,Z7223,Z2207,Z2207⟩,Z3425⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R (R (R Z5135 u20 20) u84 84) u100 100) u120 120),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6795,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u112 (R u104 Z2485 104) 112),(R Z7434 u80 80),(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3649⟩,⟨⟨(R u65 Z851 65),(R Z5370 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z6897,Z1744,Z1744⟩,⟨Z2671,Z7695,Z2671,Z2671⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4124 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,Z5437,Z915,Z915⟩,⟨Z1790,Z6926,Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),Z7773,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4460 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5660 u100 100) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z7070 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨Z447,(R (R Z5062 u20 20) u84 84),Z447,Z447⟩,⟨Z1376,Z6732,Z1376,Z1376⟩,⟨Z2245,Z7288,Z2245,Z2245⟩,Z3489⟩,⟨⟨Z653,(R (R Z5188 u20 20) u84 84),Z653,Z653⟩,⟨Z1585,Z6825,Z1585,Z1585⟩,⟨(R (R Z2581 u54 54) u58 58),Z7505,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4166 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z5500 u120 120),Z1032,Z1032⟩,⟨Z1834,Z6957,Z1834,Z1834⟩,⟨(R Z2851 u63 63),Z7829,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4590,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5695 u100 100) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2112 121),Z7154,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3319⟩,⟨⟨Z491,(R (R Z5089 u20 20) u84 84),Z491,Z491⟩,⟨Z1401,Z6756,Z1401,Z1401⟩,⟨(R (R Z2316 u46 46) u61 61),Z7332,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R u7 Z716 7),(R Z5252 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1616 64),Z6853,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2626,Z7593,Z2626,Z2626⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R Z5556 u120 120),Z1076,Z1076⟩,⟨Z1903,Z6990,Z1903,Z1903⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4908 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5786 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,(R Z7188 u80 80),Z2164,Z2164⟩,Z3378⟩,⟨⟨(R u76 Z576 76),(R (R Z5118 u20 20) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6781 u80 80),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7398 u80 80),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3595⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5337 u120 120),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨(R u65 Z1700 65),Z6884,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7639,Z2658,Z2658⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4387,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1125 u118 118),Z5615,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 Z1954 104),Z7039,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4994 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1338 u122 122),Z6713,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2220,Z7240,Z2220,Z2220⟩,Z3441⟩,⟨⟨Z615,(R (R (R Z5145 u20 20) u84 84) u120 120),Z615,Z615⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6800,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u57 Z2512 57),(R Z7442 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩,⟨⟨Z859,Z5380,Z859,Z859⟩,⟨Z1757,Z6901,Z1757,Z1757⟩,⟨Z2678,Z7708,Z2678,Z2678⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4130 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5444 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1814 u100 100),(R Z6934 u80 80),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,Z7792,Z2764,Z2764⟩⟩,⟨⟨Z267,(R Z4490 u100 100),Z267,Z267⟩,⟨(R u71 Z1174 71),(R Z5666 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z7075 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 Z3255 127)⟩,⟨⟨(R Z462 u12 12),(R (R Z5068 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1381,Z6738,Z1381,Z1381⟩,⟨(R u112 Z2269 112),(R Z7295 u80 80),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3503⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5205 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1591,Z6833,Z1591,Z1591⟩,⟨Z2590,Z7514,Z2590,Z2590⟩,Z3737⟩⟩,⟨⟨⟨Z35,(R (R Z4182 u20 20) u84 84),Z35,Z35⟩,⟨Z1046,(R Z5509 u100 100),Z1046,Z1046⟩,⟨Z1871,Z6967,Z1871,Z1871⟩,⟨(R u127 Z2866 127),Z7838,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4614,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5702 u100 100) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2121 121),Z7167,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3326⟩,⟨⟨(R Z517 u12 12),(R (R Z5097 u20 20) u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1426 76),Z6761,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2332,Z7345,Z2332,Z2332⟩,Z3563⟩,⟨⟨(R u7 Z723 7),(R Z5274 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z6860,Z1637,Z1637⟩,⟨Z2642,Z7605,Z2642,Z2642⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4295,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5587 u100 100),Z1088,Z1088⟩,⟨Z1911,Z6999,Z1911,Z1911⟩,(R u121 Z2956 121)⟩,⟨⟨Z334,(R Z4934 u120 120),Z334,Z334⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5808 u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7194 u80 80),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3385⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u94 Z1475 94),(R Z6785 u80 80),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u112 Z2429 112),(R Z7404 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3610⟩,⟨⟨(R u1 Z819 1),(R Z5349 u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1712,Z6888,Z1712,Z1712⟩,⟨Z2662,Z7663,Z2662,Z2662⟩,Z3835⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4408,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),Z5630,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z7046,Z1977,Z1977⟩,(R u121 Z3048 121)⟩,⟨⟨(R u1 Z398 1),Z5010,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,Z6717,Z1349,Z1349⟩,⟨Z2226,Z7251,Z2226,Z2226⟩,Z3447⟩,⟨⟨Z629,(R (R Z5155 u20 20) u84 84),Z629,Z629⟩,⟨(R u94 Z1547 94),Z6808,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2541 121),(R Z7454 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3666⟩,⟨⟨Z883,Z5395,Z883,Z883⟩,⟨(R Z1761 u100 100),Z6909,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2694,Z7716,Z2694,Z2694⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4138 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R Z5470 u120 120),Z958,Z958⟩,⟨Z1820,(R Z6938 u80 80),Z1820,Z1820⟩,⟨(R (R Z2770 u118 118) u125 125),Z7806,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z294,Z4530,Z294,Z294⟩,⟨Z1197,(R Z5672 u100 100),Z1197,Z1197⟩,⟨Z2083,Z7121,Z2083,Z2083⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u76 Z470 76),(R (R Z5073 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1387,Z6745,Z1387,Z1387⟩,⟨(R u112 Z2280 112),(R Z7300 u80 80),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3519⟩,⟨⟨(R u94 Z686 94),Z5220,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u127 Z1597 127),Z6840,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7523,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4202,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,(R Z5522 u100 100),Z1058,Z1058⟩,⟨Z1885,Z6976,Z1885,Z1885⟩,(R u64 Z2883 64)⟩,⟨⟨(R u71 Z321 71),(R Z4698 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5715,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z7173 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u76 Z523 76),(R (R Z5102 u20 20) u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1436 76),Z6769,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7359,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3569⟩,⟨⟨(R u71 Z746 71),(R Z5289 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z6865,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z7614,Z2647,Z2647⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5592 u100 100),Z1103,Z1103⟩,⟨Z1921,Z7012,Z1921,Z1921⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z339 7),Z4950,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1316,Z5826,Z1316,Z1316⟩,⟨Z2189,(R Z7200 u80 80),Z2189,Z2189⟩,Z3413⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5129 u20 20) u84 84) u100 100),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1487,(R Z6790 u80 80),Z1487,Z1487⟩,⟨(R u127 (R u112 Z2435 112) 127),(R Z7419 u80 80),(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3642⟩,⟨⟨(R u65 Z843 65),(R Z5354 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6892,Z1724,Z1724⟩,⟨Z2666,Z7689,Z2666,Z2666⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4424 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1145 7),Z5645,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z7056,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z422 65),(R Z5033 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1359,Z6721,Z1359,Z1359⟩,⟨Z2235,Z7263,Z2235,Z2235⟩,Z3456⟩,⟨⟨Z641,(R (R (R Z5169 u20 20) u84 84) u120 120),Z641,Z641⟩,⟨Z1565,Z6812,Z1565,Z1565⟩,⟨(R u121 Z2548 121),(R Z7465 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3707⟩,⟨⟨Z897,(R Z5409 u120 120),Z897,Z897⟩,⟨Z1767,(R Z6917 u80 80),Z1767,Z1767⟩,⟨(R (R Z2716 u84 84) u100 100),Z7744,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4111 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z912 u84 84),(R Z5428 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1787,Z6923,Z1787,Z1787⟩,⟨(R (R Z2740 u54 54) u61 61),Z7764,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4447,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5655 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7065,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u64 Z3089 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5058 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z6728,Z1372,Z1372⟩,⟨Z2240,Z7274,Z2240,Z2240⟩,Z3472⟩,⟨⟨Z650,(R (R (R Z5184 u20 20) u84 84) u120 120),Z650,Z650⟩,⟨(R Z1578 u63 63),Z6821,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2563,(R Z7484 u80 80),Z2563,Z2563⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4151 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R Z5485 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,Z6948,Z1828,Z1828⟩,⟨Z2848,Z7817,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),Z4566,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R (R Z5684 u100 100) u120 120),Z1210,Z1210⟩,⟨(R u57 Z2099 57),Z7149,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5085 u20 20) u84 84) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1394,Z6751,Z1394,Z1394⟩,⟨Z2306,Z7320,Z2306,Z2306⟩,Z3531⟩,⟨⟨(R u7 Z710 7),(R Z5247 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1612,Z6849,Z1612,Z1612⟩,⟨Z2619,Z7581,Z2619,Z2619⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4242 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1073,(R Z5528 u100 100),Z1073,Z1073⟩,⟨Z1899,Z6985,Z1899,Z1899⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),(R Z4723 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z5759,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7181,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3373⟩,⟨⟨Z545,(R (R (R Z5115 u20 20) u84 84) u100 100),Z545,Z545⟩,⟨Z1461,Z6777,Z1461,Z1461⟩,⟨Z2401,Z7379,Z2401,Z2401⟩,Z3591⟩,⟨⟨(R Z779 u12 12),Z5318,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1694 65),Z6879,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,Z7631,Z2655,Z2655⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4371,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 Z1113 94),(R Z5605 u120 120),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7036,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4989,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u94 Z1326 94),(R Z5860 u120 120),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2210,Z7224,Z2210,Z2210⟩,Z3427⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5136 u20 20) u84 84) u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6796,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R Z7436 u80 80),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,Z3651⟩,⟨⟨(R u65 Z853 65),Z5371,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z6898,Z1746,Z1746⟩,⟨Z2672,Z7698,Z2672,Z2672⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4126 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z916 u84 84),Z5439,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1791,Z6930,Z1791,Z1791⟩,⟨Z2757,Z7774,Z2757,Z2757⟩⟩,⟨⟨Z247,Z4463,Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z5661 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z7072 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨Z458,(R (R Z5063 u20 20) u84 84),Z458,Z458⟩,⟨Z1377,(R Z6733 u80 80),Z1377,Z1377⟩,⟨Z2250,Z7290,Z2250,Z2250⟩,Z3498⟩,⟨⟨Z654,(R (R (R Z5190 u20 20) u84 84) u120 120),Z654,Z654⟩,⟨(R u127 Z1586 127),Z6830,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7506,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4170 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R Z5503 u120 120),Z1038,Z1038⟩,⟨Z1838,Z6959,Z1838,Z1838⟩,⟨(R u127 Z2862 127),Z7830,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z314 7),Z4603,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u120 120),(R Z5696 u100 100),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2115 121),Z7155,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321⟩,⟨⟨Z493,(R (R (R Z5090 u20 20) u84 84) u100 100),Z493,Z493⟩,⟨Z1407,Z6757,Z1407,Z1407⟩,⟨(R (R Z2318 u46 46) u61 61),Z7333,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),(R (R Z5255 u100 100) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1623,Z6856,Z1623,Z1623⟩,⟨Z2630,Z7595,Z2630,Z2630⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4255,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z5557,Z1077,Z1077⟩,⟨Z1905,Z6994,Z1905,Z1905⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),(R (R Z4911 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R Z5793 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2166,(R Z7189 u80 80),Z2166,Z2166⟩,Z3380⟩,⟨⟨(R u76 Z580 76),(R (R Z5119 u20 20) u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6782 u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7399 u80 80),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3596⟩,⟨⟨Z811,Z5338,Z811,Z811⟩,⟨(R u65 Z1701 65),Z6885,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z7641,Z2659,Z2659⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4391,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5622 u120 120),Z1129,Z1129⟩,⟨Z1957,Z7040,Z1957,Z1957⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z387,(R Z4996 u100 100),Z387,Z387⟩,⟨Z1341,Z6714,Z1341,Z1341⟩,⟨Z2222,Z7241,Z2222,Z2222⟩,Z3443⟩,⟨⟨Z620,(R (R Z5146 u20 20) u84 84),Z620,Z620⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6802,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u57 Z2518 57),(R Z7446 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩,⟨⟨Z864,(R Z5387 u120 120),Z864,Z864⟩,⟨Z1758,(R Z6902 u80 80),Z1758,Z1758⟩,⟨Z2680,Z7709,Z2680,Z2680⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4131 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R (R Z5451 u100 100) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1815 u100 100),(R Z6935 u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7799,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R (R Z4504 u100 100) u120 120),Z268,Z268⟩,⟨(R u71 Z1175 71),(R Z5667 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z7079 u80 80),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z464 u12 12),(R (R Z5069 u20 20) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1384,Z6739,Z1384,Z1384⟩,⟨(R u112 Z2274 112),(R Z7297 u80 80),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3505⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5206,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),Z6835,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2596,Z7515,Z2596,Z2596⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4183 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5518 u120 120),Z1049,Z1049⟩,⟨Z1873,Z6968,Z1873,Z1873⟩,⟨(R u127 Z2868 127),Z7851,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4631,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R Z5703 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),Z7168,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3341⟩,⟨⟨(R Z518 u12 12),(R (R Z5098 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1430 76),Z6762,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,Z7346,Z2334,Z2334⟩,Z3564⟩,⟨⟨(R u7 Z725 7),Z5275,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1643 94),Z6861,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2643,Z7608,Z2643,Z2643⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4301 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5588 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,Z7002,Z1914,Z1914⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z335 7),Z4935,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5811 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7195 u80 80),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3386⟩,⟨⟨(R u76 Z587 76),(R (R Z5125 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u94 Z1476 94),(R Z6786 u80 80),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u127 (R u112 Z2430 112) 127),(R Z7412 u80 80),(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3611⟩,⟨⟨(R u1 Z821 1),Z5350,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1713,Z6889,Z1713,Z1713⟩,⟨Z2663,Z7665,Z2663,Z2663⟩,Z3837⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4412 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R Z5640 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z7051,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z415 65),Z5019,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,Z6718,Z1352,Z1352⟩,⟨Z2230,Z7253,Z2230,Z2230⟩,Z3451⟩,⟨⟨Z632,(R (R (R Z5162 u20 20) u84 84) u120 120),Z632,Z632⟩,⟨Z1553,Z6809,Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z7459 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3670⟩,⟨⟨(R Z885 u20 20),Z5403,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u100 100),Z6911,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7728,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4139 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5471,Z961,Z961⟩,⟨Z1821,(R Z6939 u80 80),Z1821,Z1821⟩,⟨(R Z2771 u125 125),Z7807,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z295,Z4548,Z295,Z295⟩,⟨Z1198,(R (R Z5677 u100 100) u120 120),Z1198,Z1198⟩,⟨(R u57 Z2086 57),Z7130,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z476,(R (R Z5075 u20 20) u84 84),Z476,Z476⟩,⟨Z1389,Z6746,Z1389,Z1389⟩,⟨(R u112 (R u76 Z2281 76) 112),(R Z7303 u80 80),(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,Z3521⟩,⟨⟨(R u94 Z695 94),(R Z5232 u120 120),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u127 Z1598 127),Z6841,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2610 u122 122),Z7524,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1062,(R Z5523 u100 100),Z1062,Z1062⟩,⟨Z1893,Z6978,Z1893,Z1893⟩,Z2885⟩,⟨⟨(R u71 Z322 71),(R Z4699 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),(R Z5722 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,Z7176,Z2131,Z2131⟩,Z3355⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),Z6771,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7370,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z748 71),Z5301,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z6867,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z7615,Z2648,Z2648⟩,Z3805⟩⟩,⟨⟨⟨Z88,Z4339,Z88,Z88⟩,⟨(R u94 Z1104 94),(R Z5593 u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1923,Z7014,Z1923,Z1923⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z340 7),(R Z4963 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1317,(R Z5835 u120 120),Z1317,Z1317⟩,⟨Z2194,Z7211,Z2194,Z2194⟩,Z3415⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R Z5132 u20 20) u84 84) u100 100),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1499 u125 125),(R Z6791 u80 80),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 (R u112 Z2437 112) 127),(R Z7421 u80 80),(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3644⟩,⟨⟨(R u65 Z845 65),(R Z5357 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6893,Z1726,Z1726⟩,⟨Z2667,Z7690,Z2667,Z2667⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4431,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5647 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z7058,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z424 65),Z5045,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1364,Z6723,Z1364,Z1364⟩,⟨Z2236,Z7265,Z2236,Z2236⟩,Z3458⟩,⟨⟨Z644,(R (R Z5170 u20 20) u84 84),Z644,Z644⟩,⟨Z1574,Z6814,Z1574,Z1574⟩,⟨(R u121 Z2550 121),(R Z7466 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3708⟩,⟨⟨Z899,Z5410,Z899,Z899⟩,⟨Z1768,Z6918,Z1768,Z1768⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7745,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z4078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27826 ok27826)
