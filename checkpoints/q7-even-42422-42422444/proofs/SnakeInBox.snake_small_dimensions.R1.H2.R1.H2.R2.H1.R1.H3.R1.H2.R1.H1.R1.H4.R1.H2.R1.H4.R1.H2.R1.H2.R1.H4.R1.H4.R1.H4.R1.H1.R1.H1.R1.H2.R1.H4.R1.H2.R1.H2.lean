import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s37974 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 8560036935707285307424) (lf 90117)) (node (lf 123156108132496) (lf 136349643374616) (lf 123156108132496) (lf 123156108132496)) (node (lf 8634058124478226456714) (lf 1080992560946429996) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15638257893) (lf 9371972930014716657754) (lf 15638257893) (lf 15638257893))) (node (node (lf 1138699) (lf 3506559) (lf 7305766433879904206896) (lf 1138699)) (node (lf 3154468903) (lf 8855464059666025971736) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9372026953419035902006) (lf 6107619411) (lf 6107619411)) (node (lf 16175136944) (lf 96764875882544) (lf 16175136944) (lf 16175136944))) (node (node (lf 1204243) (lf 17046683659) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 126457528238156) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867253227672) (lf 1144026463994478656) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1711434936395595868) (lf 8191020978444014092300) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101715094446217) (lf 981896878281670732) (lf 101715094446217) (lf 101715094446217)) (node (lf 11953940561512599404548) (lf 116553870164012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709957996704) (lf 9371972922318135263308) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244331) (lf 7010555462912068419604) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3375461) (lf 8560181050895361425440) (lf 1204359)) (node (lf 8338730055520019054755) (lf 9371765728147973521432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 1144014369366425654) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288167125515646877738) (lf 9371981940512506298464) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112159850864778) (lf 981868290979348504) (lf 108864000081990) (lf 112159850864778)) (node (lf 62126769446957) (lf 15033172012) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 1053954470104891450) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395718072385586) (lf 5903624711100845686792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5704458261) (lf 131948911886343) (lf 5704458261) (lf 5704458261)) (node (lf 11585104751532957843482) (lf 125358687682646) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 1080983764853276736) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 2214813717) (lf 1117009265149542484) (lf 2214813717) (lf 2214813717)) (node (lf 125908377182341) (lf 128649974513708) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930430972003) (lf 9371927890719907987540) (lf 59930430972003) (lf 59930430972003)) (node (lf 3391803) (lf 828750302432985110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 828755801064947750) (lf 2483200005)) (node (lf 1035923583015338118) (lf 1080947480969347096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 8265096208204882935862) (lf 7449862223) (lf 7449862223)) (node (lf 7315497005) (lf 9372026979807314968678) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302667) (lf 524299) (lf 1302667) (lf 1302667)) (node (lf 1499315) (lf 128655075131446) (lf 1499315) (lf 1499315)) (node (lf 14967038151) (lf 1026940568519524410) (lf 14967038151) (lf 14967038151)) (node (lf 8523800679) (lf 828750301493461000) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 1116992772475125814) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 140200551833775) (lf 136354475212896) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 1117021358502264896) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 8560054939110678544396) (lf 3211535) (lf 3211535))) (node (node (lf 4228112411) (lf 1080987065200279648) (lf 4228112411) (lf 4228112411)) (node (lf 13356277897) (lf 1026937269984591916) (lf 13356277897) (lf 13356277897)) (node (lf 1044961022799544484) (lf 9372026969911710318676) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178821) (lf 891813891356016662) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3473785) (lf 999890384124100646) (lf 188423)) (node (lf 26941055131661) (lf 8634040080386325397528) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 8486511180285328752694) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 747685507328426016) (lf 1974385) (lf 1974385))) (node (node (lf 3288473609) (lf 15301640203) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 13690830912) (lf 1499191) (lf 1499191)) (node (lf 1843415) (lf 1080990361923141690) (lf 1843415) (lf 1843415)) (node (lf 9372063017957162926262) (lf 7453367386077380771848) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143619768329) (lf 139647305891898) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 139654620758136) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194702) (lf 8265123241897275113548) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3375389) (lf 5903651739295679725588) (lf 3375389) (lf 3375389))) (node (node (lf 1318945) (lf 1144046255204073483) (lf 1318945) (lf 1318945)) (node (lf 1044949476048404616) (lf 1080983764853276716) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1108013067185963206) (lf 9371981935014948159574) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3490125) (lf 7674566195271317061658) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 7453277327278972731424) (lf 155659)) (node (lf 2617548835) (lf 981868287690637336) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 1144046255204073516) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 8855491117547673960538) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 614411) (lf 10201653272) (lf 855780693606121520) (lf 614411)) (node (lf 7449468967) (lf 9150620972045170425880) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 117653516058682) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 999903578733396030) (lf 974965) (lf 974965))) (node (node (lf 5570224147) (lf 9328607276) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 139651667968076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 1053958868151468096) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529086) (lf 5903633720499123699724) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416458905) (lf 1080976070084001868) (lf 12416458905) (lf 12416458905)) (node (lf 117111747289283) (lf 125351036928044) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 9371981929517390020684) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 7231979442191768993812) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3506533) (lf 1044923081863004192) (lf 1597579)) (node (lf 15369281669) (lf 963853888912834584) (lf 15369281669) (lf 15369281669)) (node (lf 112713499443340) (lf 981884780365217846) (lf 112713499443340) (lf 112713499443340)) (node (lf 15772434602) (lf 9372026976508780085344) (lf 15772434602) (lf 15772434602))) (node (node (lf 385041) (lf 1080947482781679640) (lf 114361558220880) (lf 385041)) (node (lf 11216124826914795126800) (lf 16107044908) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 981901273039798330) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859795) (lf 5903633718300100444168) (lf 1859795) (lf 1859795))) (node (node (lf 14295441557) (lf 139647305891884) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244527) (lf 139652339056726) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 1053965465221333056) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 828750301761896460) (lf 3514795) (lf 3514795))) (node (node (lf 2214764557) (lf 1117010364661170262) (lf 2214764557) (lf 2214764557)) (node (lf 12027736546106338197510) (lf 954875276826345516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139018789) (lf 8634103163766457532500) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 8560009908611962896406) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 882806693175001126) (lf 10000343173)) (node (lf 1400875) (lf 8412634115505134338072) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 9150539923744552026166) (lf 13893198023) (lf 13893198023)) (node (lf 69826572574823) (lf 9372063010803357253738) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433735) (lf 14227767307) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 524346) (lf 12282388627) (lf 12282388627)) (node (lf 122609976631495) (lf 1117012562409111610) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 8560009900915381501960) (lf 7986798647) (lf 7986798647))) (node (node (lf 100615985504407) (lf 119856096297018) (lf 100615985504407) (lf 100615985504407)) (node (lf 139650796011678) (lf 131956697071716) (lf 139650796011678) (lf 139650796011678)) (node (lf 105785658228184424395685918) (lf 8265096220299510841420) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326223) (lf 999900281742016524) (lf 3326223) (lf 3326223))) (node (node (lf 6375858207) (lf 1080989264223535204) (lf 6375858207) (lf 6375858207)) (node (lf 1908935) (lf 1117009263874179116) (lf 1908935) (lf 1908935)) (node (lf 57731273482311) (lf 8855419057754612645974) (lf 57731273482311) (lf 57731273482311)) (node (lf 3211591) (lf 101165136986134) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 3219847) (lf 8560081977201117233194) (lf 1237127)) (node (lf 26941055082509) (lf 8265123213309972791320) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 8486529194683838267446) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 101165808181280) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 15436177510) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 15033172032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761433) (lf 1144042956669141050) (lf 1761433) (lf 1761433)) (node (lf 206716307161204) (lf 5682263784414951669772) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1261025489527685128) (lf 117656804573248) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14161584323) (lf 954863182198259756) (lf 14161584323) (lf 14161584323)) (node (lf 9371954918370892693662) (lf 9150566957436944203852) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3522845) (lf 7010456383720266088468) (lf 3522845) (lf 3522845))) (node (node (lf 4362346521) (lf 100065759117336) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 1053965465221333036) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108013067185733798) (lf 9150666042126304673878) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3293521) (lf 828759098794573850) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 792721502729797664) (lf 548883)) (node (lf 11476967587) (lf 1080947480969183256) (lf 11476967587) (lf 11476967587)) (node (lf 51132727140365) (lf 954863182198292534) (lf 51132727140365) (lf 51132727140365)) (node (lf 1117024664621465828) (lf 9372026973210245202010) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1663115) (lf 83572212203544) (lf 891817192172601406) (lf 1663115)) (node (lf 12819243183) (lf 9372062965723380514840) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 126450682822714) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 5903588682303826657288) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 117653515894795) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 125358553464916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1026938369496236096) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114775742) (lf 7231799293808627335180) (lf 17114775742) (lf 17114775742))) (node (node (lf 6107389979) (lf 963886877818667092) (lf 6107389979) (lf 6107389979)) (node (lf 15369609413) (lf 139646432919596) (lf 15369609413) (lf 15369609413)) (node (lf 15369789603) (lf 9150666036628746534988) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 7453367392674450538516) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7010528450110397169700) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1080947480969297944) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465223) (lf 1080963973643763766) (lf 5436465223) (lf 5436465223)) (node (lf 7315742821) (lf 8855491123045232099428) (lf 7315742821) (lf 7315742821))) (node (node (lf 647179) (lf 1138732) (lf 8560172060188781084734) (lf 647179)) (node (lf 131953275027600) (lf 12214337590) (lf 131953275027600) (lf 131953275027600)) (node (lf 47834326425623) (lf 1080980466318344250) (lf 47834326425623) (lf 47834326425623)) (node (lf 991349) (lf 7305586267904576503816) (lf 991349) (lf 991349))) (node (node (lf 30238247673875) (lf 963870384875814966) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823350956087) (lf 128657491050586) (lf 69823350956087) (lf 69823350956087)) (node (lf 761933) (lf 1053967664244621376) (lf 761933) (lf 761933)) (node (lf 3227913) (lf 8560009903114404757516) (lf 3227913) (lf 3227913))) (node (node (lf 1279072873453092876) (lf 1035947770391609434) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15503777987) (lf 1026932871938015276) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076771388835266596) (lf 8634112170965712289876) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 7010501420816051503126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 999900283486847014) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 9150503878454858579992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192783) (lf 8855401025763917086774) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076833839) (lf 666609718919331852) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695919) (lf 14362435670) (lf 1695919) (lf 1695919)) (node (lf 1466533) (lf 14630469690) (lf 1466533) (lf 1466533)) (node (lf 122609976533143) (lf 1080987063388209210) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 6494019600652427411464) (lf 16712130775) (lf 16712130775))) (node (node (lf 6715326495144419672198) (lf 126453166161978) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356162593) (lf 131956831289446) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862871) (lf 8855392030659290234956) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277079) (lf 8560145011103226118156) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 1144039659006836836) (lf 14966595743) (lf 14966595743)) (node (lf 15638077637) (lf 1026938369496236076) (lf 15638077637) (lf 15638077637)) (node (lf 61029808136231) (lf 8855446079352376918102) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 7674737329858134196246) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9739988966106397196292) (lf 3441021) (lf 855777395071238186) (lf 9739988966106397196292)) (node (lf 11068532859376786292748) (lf 9150566928849641881624) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206673) (lf 9371972910223507357750) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695729) (lf 1044923082735419424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14026940557) (lf 16107233392) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957911) (lf 16107044928) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101239449) (lf 954875276826345536) (lf 15101239449) (lf 15101239449)) (node (lf 1040507) (lf 6272559594774731063308) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 126453166161984) (lf 10268893333) (lf 10268893333)) (node (lf 15235342531) (lf 1026920777309929516) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457348688) (lf 8634085144969901506636) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 828750302298767380) (lf 3162407) (lf 3162407))) (node (node (lf 6510092321) (lf 116558433779736) (lf 6510092321) (lf 6510092321)) (node (lf 120410416455883) (lf 1035953265466703916) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755045) (lf 8486511200076538052698) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 7453340374375221149722) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 999900283084193824) (lf 1138821)) (node (lf 12013854883) (lf 8412535036313332006936) (lf 12013854883) (lf 12013854883)) (node (lf 100344827939107644646129676) (lf 1026920777309962294) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076604459) (lf 8855464099248444571744) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 83571943931928) (lf 104465953570878) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 13690830892) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 954875276826345530) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 7231754255613330292744) (lf 1007699) (lf 1007699))) (node (node (lf 12013756563) (lf 125351036813323) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475160) (lf 136353669906516) (lf 136351858475160) (lf 136351858475160)) (node (lf 122060489179290) (lf 1117010363385823296) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162371) (lf 5903651734897633214476) (lf 3162371) (lf 3162371))) (node (node (lf 981871590588432522) (lf 1026937272601968724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15369543813) (lf 119852807749676) (lf 15369543813) (lf 15369543813)) (node (lf 15772442819) (lf 8265123246295321624660) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 828747003898052630) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3457387) (lf 855785095276511268) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 963853888912883736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 8486421108292781178934) (lf 6375989323) (lf 6375989323)) (node (lf 7584194637) (lf 9372063007504822370404) (lf 7584194637) (lf 7584194637))) (node (node (lf 1187975) (lf 475147) (lf 8560289158177139441734) (lf 1187975)) (node (lf 1466419) (lf 119858981978166) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1080981565829988410) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8523817079) (lf 828747002958528520) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830836371475) (lf 1035927978913873974) (lf 47830836371475) (lf 47830836371475)) (node (lf 69823216705567) (lf 125359358771296) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690001999) (lf 1080990361923141696) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178765) (lf 6494019602851450667020) (lf 3178765) (lf 3178765))) (node (node (lf 2214846487) (lf 1026943869671735392) (lf 2214846487) (lf 2214846487)) (node (lf 8486466157489704943750) (lf 1117004865827602476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 8855491114249139077204) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 8560054944608236683286) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 7674701309857208188966) (lf 13221798021)) (node (lf 128654538793098) (lf 8043744270026546003992) (lf 128654538793098) (lf 128654538793098)) (node (lf 12396716465226540220432) (lf 8412697182392592056374) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 110620845065368920025317422) (lf 1044912087619141644) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 15033491552) (lf 2214731789) (lf 2214731789)) (node (lf 1515669) (lf 15704342586) (lf 1515669) (lf 1515669)) (node (lf 15101255893) (lf 1053967664244621370) (lf 15101255893) (lf 15101255893)) (node (lf 17114783927) (lf 936849886690279432) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551422750854) (lf 131948912001035) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047604256) (lf 136355146301546) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612367) (lf 8412679180088710447180) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490073) (lf 5903633724897170210836) (lf 3490073) (lf 3490073))) (node (node (lf 12819095703) (lf 1117021359777448042) (lf 12819095703) (lf 12819095703)) (node (lf 1908945) (lf 1144031961552699436) (lf 1908945) (lf 1908945)) (node (lf 135805324288167) (lf 9150611998930776129622) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260747) (lf 828750302701420570) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188963496839159814) (lf 3359103) (lf 936849889374634032) (lf 1188963496839159814)) (node (lf 3288719403) (lf 9150593950447406153752) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 8855491097756464660534) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 101166881873968) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879587985) (lf 16643981323) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 117661435084876) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040033) (lf 1026932871938015296) (lf 2040033) (lf 2040033)) (node (lf 1007725) (lf 7231790286609372577804) (lf 1007725) (lf 1007725))) (node (node (lf 101715094462601) (lf 136348502523968) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042021443) (lf 1116992771199516716) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321425) (lf 8486529206778466173004) (lf 15101321425) (lf 15101321425)) (node (lf 3309863) (lf 7674566191972782178324) (lf 3309863) (lf 3309863))) (node (node (lf 123705863905425) (lf 125354526933016) (lf 123705863905425) (lf 123705863905425)) (node (lf 129206509461699) (lf 1144039658134208556) (lf 129206509461699) (lf 129206509461699)) (node (lf 1621361844068098150) (lf 9371954915616207143002) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359063) (lf 8560027928508030550048) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 6494019613846566944800) (lf 155653)) (node (lf 1008894837821472912) (lf 139648178307096) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058123378647646346) (lf 1117021358502264876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 8634112174264247173210) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 106507) (lf 3539327) (lf 7674701315354766327856) (lf 106507)) (node (lf 4228243499) (lf 9150611964845915668504) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 9372062982216054931510) (lf 14430150867) (lf 14430150867)) (node (lf 132506722107568) (lf 104465953628222) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1543675923) (lf 17046790270) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 128656551526476) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 981901273039798336) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 8559955859918876213260) (lf 2089087) (lf 2089087))) (node (node (lf 10268876937) (lf 1008918476045942860) (lf 10268876937) (lf 10268876937)) (node (lf 11953940565910645915652) (lf 117653516009516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859683) (lf 8634112166567665778764) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 8560081965106489327636) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3391845) (lf 8560226086891635212320) (lf 1335431)) (node (lf 1351717) (lf 83567179153432) (lf 1351717) (lf 1351717)) (node (lf 114362968260804) (lf 918834384642506806) (lf 114362968260804) (lf 114362968260804)) (node (lf 109412288176132714901618730) (lf 9150639026026098540640) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 112159649513604) (lf 1008889888475185176) (lf 1044946176573243466) (lf 112159649513604)) (node (lf 62125695672337) (lf 15301640236) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308438262509764628) (lf 1080976068271767610) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023651) (lf 6493920521460625080328) (lf 2023651) (lf 2023651))) (node (node (lf 10268876947) (lf 131950724382764) (lf 10268876947) (lf 10268876947)) (node (lf 11585104749883086422042) (lf 126458199326806) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 1117012562409111616) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 7305604284502109274124) (lf 3350935) (lf 3350935))) (node (node (lf 2214813709) (lf 1008923973335646294) (lf 2214813709) (lf 2214813709)) (node (lf 8412670172895966150788) (lf 131948912050220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139264581) (lf 8412724220483030745172) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440955) (lf 7010483406417541988374) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 828759099599880230) (lf 4630683653)) (node (lf 1035927981061849222) (lf 1116976278525181976) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 8412670160794827784246) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 9372063008604333998182) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 1138752) (lf 1433739) (lf 1433739)) (node (lf 1466531) (lf 131953610063926) (lf 1466531) (lf 1466531)) (node (lf 14967038103) (lf 1035947767908483130) (lf 14967038103) (lf 14967038103)) (node (lf 8523800663) (lf 7231844327605877866504) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 1144014369970962486) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 140200551833759) (lf 139653010145376) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364418639) (lf 1117024657037197376) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244303) (lf 7010555458514021908492) (lf 3244303) (lf 3244303))) (node (node (lf 6375596059) (lf 1053967666459263076) (lf 6375596059) (lf 6375596059)) (node (lf 1712327) (lf 1035944469373550636) (lf 1712327) (lf 1712327)) (node (lf 125909249589412) (lf 8265123247394833252438) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195205) (lf 936849887629803542) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3506553) (lf 828759099868315690) (lf 319495)) (node (lf 59926672416811) (lf 8855401009271242670104) (lf 59926672416811) (lf 59926672416811)) (node (lf 16174948559) (lf 8855446061760190873654) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 792721503199559712) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957257) (lf 15301959780) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 14227767360) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950551) (lf 1117019159478976570) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 7674728314962298044424) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 112159514787904) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 100059450884140) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 8412697194487219961932) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391773) (lf 6125012668180596998164) (lf 3391773) (lf 3391773))) (node (node (lf 4362346527) (lf 1144046256076603504) (lf 4362346527) (lf 4362346527)) (node (lf 1663051) (lf 1117012562409111596) (lf 1663051) (lf 1663051)) (node (lf 1108013067185963174) (lf 8855491115348650704982) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3178833) (lf 720660610156855322) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 7674638256163890004000) (lf 286731)) (node (lf 2885984291) (lf 1008889885857513496) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 1144050653250650156) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145189) (lf 9150639022727563657306) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155211) (lf 10200743947) (lf 8560226095687728234544) (lf 1155211)) (node (lf 7449600047) (lf 8855491081263790243864) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 119852807749690) (lf 14698602707) (lf 14698602707)) (node (lf 958563) (lf 1044939575409836094) (lf 958563) (lf 958563))) (node (node (lf 10134659219) (lf 9328656428) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 117661971955796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584816600607743361050) (lf 1117009263874179136) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902398014) (lf 6051207673089068548108) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393353) (lf 1117004867103031372) (lf 12416393353) (lf 12416393353)) (node (lf 125907840311491) (lf 128649974464556) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 8855491109851092566092) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 7674701299961603538964) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3539301) (lf 828753601907441700) (lf 1335443)) (node (lf 125355399856260) (lf 981868287690752024) (lf 125355399856260) (lf 125355399856260)) (node (lf 114362968211596) (lf 1008906378532094006) (lf 114362968211596) (lf 114362968211596)) (node (lf 15772237994) (lf 9372063005305799114848) (lf 15772237994) (lf 15772237994))) (node (node (lf 647185) (lf 1116976279532273688) (lf 1044957171689521246) (lf 647185)) (node (lf 11216124835161333678096) (lf 16643981356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295802005) (lf 1008922871206674490) (lf 14295802005) (lf 14295802005)) (node (lf 1859763) (lf 6124994647185017716744) (lf 1859763) (lf 1859763))) (node (node (lf 14295408773) (lf 100064618348598) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 123159932829786) (lf 35738356244511) (lf 35738356244511)) (node (lf 794717) (lf 1117015860944044096) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 7010483400919983849484) (lf 3383707) (lf 3383707))) (node (node (lf 6241394701) (lf 1144031961552699403) (lf 6241394701) (lf 6241394701)) (node (lf 12027736550504384708614) (lf 963882476215304236) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 59930162274341) (lf 8855464092651374805076) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 720658411133599766) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 891813892429758502) (lf 11074084997)) (node (lf 58827831877675) (lf 8486421091800106762264) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 9371900852629469298742) (lf 14966972619) (lf 14966972619)) (node (lf 62129856897071) (lf 9372063014101892137072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695879) (lf 14228217940) (lf 1695879) (lf 1695879)) (node (lf 1515699) (lf 13690830906) (lf 1515699) (lf 1515699)) (node (lf 122609976631447) (lf 1144034160575987770) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 6272631650169745866760) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 123154631229498) (lf 118209782161559) (lf 118209782161559)) (node (lf 139650795946142) (lf 136354743648356) (lf 139650795946142) (lf 139650795946142)) (node (lf 105785658223678075989245982) (lf 8412670172889455689804) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162391) (lf 1044936278015803404) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 1117018060974129252) (lf 10805829787) (lf 10805829787)) (node (lf 1630345) (lf 1144030862041055276) (lf 1630345) (lf 1630345)) (node (lf 61029942616135) (lf 9150566962934502342742) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 7674701301061115166742) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3375485) (lf 855785095679164458) (lf 1368199)) (node (lf 59926672416781) (lf 8412697165899917639704) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432081) (lf 8634103147273783115830) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913457) (lf 891800695404544032) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940489) (lf 15704580202) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 15301640256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711868569) (lf 1117024657037197370) (lf 16711868569) (lf 16711868569)) (node (lf 206716307144808) (lf 5903624713299868942348) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1261025489527668744) (lf 119856096297024) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15235326147) (lf 963870381587218476) (lf 15235326147) (lf 15235326147)) (node (lf 9371950412022486253726) (lf 9371927886321861476428) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3178785) (lf 6125039689778361270292) (lf 3178785) (lf 3178785))) (node (node (lf 6509830169) (lf 10201022488) (lf 6509830169) (lf 6509830169)) (node (lf 99739700883462732043010058) (lf 1080987063388209196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 9372026971011221946454) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342673) (lf 8560081968405024210970) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 855785095008075808) (lf 548899)) (node (lf 12013838499) (lf 1116976278525018136) (lf 12013838499) (lf 12013838499)) (node (lf 59928551661581) (lf 963870381587251254) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 9372063002007264231514) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 819738704125280280) (lf 936853188446388286) (lf 1155085)) (node (lf 11745452199) (lf 12214255660) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 128649974513722) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 6051162634893771505672) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 119856096297004) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 126458065109076) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 1035945568885194816) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243140798) (lf 7453160222693544607756) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738707987) (lf 981901276328181844) (lf 50031738707987) (lf 50031738707987)) (node (lf 13758931077) (lf 112155286831148) (lf 13758931077) (lf 13758931077)) (node (lf 15772475619) (lf 8486466160781729382484) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 7674728321559367811092) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1089541) (lf 3359083) (lf 8560054952304818077732) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1116976278525132824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 1116992771199598646) (lf 6376005711) (lf 6376005711)) (node (lf 7315742797) (lf 9150639028225121796196) (lf 7315742797) (lf 7315742797))) (node (node (lf 647199) (lf 12214919222) (lf 7674737351848366751806) (lf 647199)) (node (lf 131953275027600) (lf 112162400469046) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232641372183) (lf 1117009263874179130) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 8191029983444245594120) (lf 958565) (lf 958565))) (node (node (lf 30238650343447) (lf 981884783653765174) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956079) (lf 131956025983066) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 1080989262411497536) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 7010501415318493364236) (lf 3260681) (lf 3260681))) (node (node (lf 1279072873855746060) (lf 1053962168901124186) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 15503843527) (lf 1035940071326973996) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304034852) (lf 8855473099850629562452) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375425) (lf 828753600967917590) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 1044936279760633894) (lf 13221601413)) (node (lf 129204361715875) (lf 9371864807339775852568) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192781) (lf 9150548930943806783542) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 720652914045222924) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7600842271574581133446) (lf 14630838362) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466517) (lf 15033172026) (lf 1466517) (lf 1466517)) (node (lf 135804653068439) (lf 1117015860944044090) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 8560081958509419560968) (lf 16712130743) (lf 16712130743))) (node (node (lf 7895918115861830975622) (lf 128651921014842) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 175926223028272) (lf 136354877866086) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862863) (lf 9150539935839179931724) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 7453367388276404027404) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 1053968765970890854) (lf 10671579287) (lf 10671579287)) (node (lf 14027366537) (lf 1035945568885194796) (lf 14027366537) (lf 14027366537)) (node (lf 128108608643271) (lf 9150593984532266614870) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162443) (lf 7674755344256643710998) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 3473789) (lf 8560199070791429079082) (lf 9739988966106397196292)) (node (lf 11068532857727317475340) (lf 9371927857734559154200) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16174948497) (lf 8855473083357955145782) (lf 16174948497) (lf 16174948497)) (node (lf 62129722499121) (lf 101166210785318) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10805715081) (lf 16107044875) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091751) (lf 16643981376) (lf 105015777091751) (lf 105015777091751)) (node (lf 2040021) (lf 963882476215304256) (lf 2040021) (lf 2040021)) (node (lf 1007723) (lf 6493920523659648335884) (lf 1007723) (lf 1007723))) (node (node (lf 88520954929289) (lf 128652189450304) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161633475) (lf 1035927976698888236) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348640) (lf 8855446073854818779212) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3211559) (lf 7010483405318030360596) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 117657945423896) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410282221763) (lf 1053967664244621356) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642343) (lf 8634085152666482901082) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473749) (lf 8191210137324945391642) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1044936279357980704) (lf 1204357)) (node (lf 15235080355) (lf 8486322012608304431128) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 1035927976698921014) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261609034) (lf 9150612004428334268512) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112709673787525) (lf 918817896196046872) (lf 891820490707484740) (lf 112709673787525)) (node (lf 35737416622125) (lf 14227767340) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 981896874993221690) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 811091) (lf 7453115184498247565320) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 125353654517804) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 139652204838996) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410617757850) (lf 1144031961552699456) (lf 120410617757850) (lf 120410617757850)) (node (lf 3187075) (lf 6125012663782550487052) (lf 3187075) (lf 3187075))) (node (node (lf 119857371897994) (lf 1035944471588290644) (lf 119857371897994) (lf 119857371897994)) (node (lf 125908377247941) (lf 123151745286188) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772442787) (lf 8412697198885266473044) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 7010456384819777716246) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3162479) (lf 7231979450987862016036) (lf 4630585349)) (node (lf 127005875298467) (lf 981868287690801176) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 9150503894947532996662) (lf 7449731147) (lf 7449731147)) (node (lf 7584194605) (lf 8855491124144743727206) (lf 7584194605) (lf 7584194605))) (node (node (lf 1302673) (lf 1138746) (lf 999907976310145094) (lf 1302673)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 14967038163) (lf 1117010363385823290) (lf 14967038163) (lf 14967038163)) (node (lf 8121147495) (lf 6051252706886319079432) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447049751) (lf 1080963973643681803) (lf 47832447049751) (lf 47832447049751)) (node (lf 96111964126363120197550110) (lf 126458870415456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701911) (lf 1117019159478976576) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195149) (lf 828755799320117260) (lf 3195149) (lf 3195149))) (node (node (lf 4228128799) (lf 1035951068658057312) (lf 4228128799) (lf 4228128799)) (node (lf 14027382981) (lf 1144026463994478636) (lf 14027382981) (lf 14027382981)) (node (lf 128108474179749) (lf 9150639019429028773972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 8560081966206000955414) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 8560145025396877279270) (lf 7231862348606289805445)) (node (lf 128654337392778) (lf 8265105198911463276568) (lf 128654337392778) (lf 128654337392778)) (node (lf 12396716473473078771728) (lf 8855419040162426601526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 110621361578709332567638062) (lf 720658411603361814) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3288473613) (lf 15033171979) (lf 3288473613) (lf 3288473613)) (node (lf 12416491669) (lf 16107044922) (lf 12416491669) (lf 12416491669)) (node (lf 1761493) (lf 1080989262411497530) (lf 1761493) (lf 1761493)) (node (lf 16577781975) (lf 999900281473581064) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 131950724382778) (lf 1253401) (lf 1253401)) (node (lf 175926222913568) (lf 139653681234026) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612319) (lf 8855401037858544992332) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522841) (lf 6493929535256949604372) (lf 3522841) (lf 3522841))) (node (node (lf 14966579351) (lf 1144042956669141003) (lf 14966579351) (lf 14966579351)) (node (lf 1712265) (lf 1008926169741606956) (lf 1712265) (lf 1712265)) (node (lf 128108608413863) (lf 9371972927815693402198) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 7010483408616565243930) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10268778629) (lf 3383707) (lf 1044936280431722544) (lf 10268778629)) (node (lf 3288719399) (lf 9371954879332323426328) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 9150639002936354357302) (lf 5839167571) (lf 5839167571)) (node (lf 13577312604388730732592) (lf 101166881923120) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14027071633) (lf 16644137080) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841239) (lf 119860458373196) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843353) (lf 1035940071326974016) (lf 1843353) (lf 1843353)) (node (lf 1007709) (lf 7305577262904345001996) (lf 1007709) (lf 1007709))) (node (node (lf 10268893321) (lf 136348770959424) (lf 10268893321) (lf 10268893321)) (node (lf 55531042086981) (lf 1144014369366392876) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321377) (lf 8634103159368411021388) (lf 15101321377) (lf 15101321377)) (node (lf 3326247) (lf 8560009907512451268628) (lf 3326247) (lf 3326247))) (node (node (lf 88521290481808) (lf 126454038577176) (lf 88521290481808) (lf 88521290481808)) (node (lf 129207314768067) (lf 1053968763756265516) (lf 129207314768067) (lf 129207314768067)) (node (lf 1621361844068098148) (lf 8486529214475047567450) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408215) (lf 828753601639006240) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3440987) (lf 7231916398394055458848) (lf 286725)) (node (lf 123156108083344) (lf 83567179038744) (lf 123156108083344) (lf 123156108083344)) (node (lf 8634058124478159274122) (lf 1144042956669141036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175145191) (lf 8855473103149164445786) (lf 16175145191) (lf 16175145191))) (node (node (lf 221195) (lf 83571943604235) (lf 8191210149419573297200) (lf 221195)) (node (lf 7449468971) (lf 9371972893730832941080) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 112155286831162) (lf 14698586323) (lf 14698586323)) (node (lf 16174940336) (lf 104465953677374) (lf 16174940336) (lf 16174940336))) (node (node (lf 1812111379) (lf 100064886702124) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 131955086458956) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 1008922871206674496) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 666609718046916620) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349897) (lf 1026932874555457612) (lf 101715631349897) (lf 101715631349897)) (node (lf 14295802051) (lf 119852807700524) (lf 14295802051) (lf 14295802051)) (node (lf 6913040483) (lf 8855473095452583051340) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 855785094202769428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3424613) (lf 936836690805915680) (lf 1204363)) (node (lf 1315075282931302404) (lf 918817891968040984) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 936861435992506508) (lf 954863182198341686) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207851638955) (lf 9371999954911015813216) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 139275) (lf 1035911486239457304) (lf 999913478834339920) (lf 139275)) (node (lf 62126769446929) (lf 15435874348) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916741) (lf 1117004865827602490) (lf 14295916741) (lf 14295916741)) (node (lf 2023635) (lf 828743704423596040) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 136348770959404) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 761947) (lf 1144034160575987776) (lf 761947) (lf 761947)) (node (lf 3449251) (lf 8559982881516640485388) (lf 3449251) (lf 3449251))) (node (node (lf 6241394715) (lf 1035945571099918422) (lf 6241394715) (lf 6241394715)) (node (lf 1630279) (lf 136347495432236) (lf 1630279) (lf 1630279)) (node (lf 59930162520133) (lf 8634085149367948017748) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506491) (lf 7305631311597431685142) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3342703) (lf 7010555472807673069606) (lf 4630814725)) (node (lf 1035927981531652230) (lf 1143997876692058136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 8486457137089800208438) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574827) (lf 9150666053121420951658) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695883) (lf 13691347020) (lf 1695883) (lf 1695883)) (node (lf 1466515) (lf 136351656640566) (lf 1466515) (lf 1466515)) (node (lf 16577650887) (lf 1053962166686400570) (lf 16577650887) (lf 16577650887)) (node (lf 8523800631) (lf 7305631303900850290696) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 9328656442) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 126459138850916) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825364418591) (lf 1144050653250650176) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260687) (lf 8560081960708442816524) (lf 3260687) (lf 3260687))) (node (node (lf 4228112407) (lf 1080989262411497479) (lf 4228112407) (lf 4228112407)) (node (lf 15638077639) (lf 1053958868151468076) (lf 15638077639) (lf 15638077639)) (node (lf 127558718357668) (lf 8412697199984778100822) (lf 127558718357668) (lf 127558718357668)) (node (lf 3227973) (lf 999900282413105174) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3539321) (lf 7010555475006696325162) (lf 581639)) (node (lf 24741897609229) (lf 9150548914451132366872) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353743) (lf 9150593966940080570422) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 792721503602212896) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3288604689) (lf 15436144742) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 14362001472) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101255833) (lf 1144040757645852730) (lf 15101255833) (lf 15101255833)) (node (lf 1693419988264583272) (lf 7674755336560062316552) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261025489527685140) (lf 116557292929088) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 13356277955) (lf 100059853537324) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161194654) (lf 8486484170782192386124) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3440925) (lf 6272586620770541846548) (lf 3440925) (lf 3440925))) (node (node (lf 53328528793625) (lf 1144050654123114616) (lf 53328528793625) (lf 53328528793625)) (node (lf 58829174317131) (lf 1144034160575987756) (lf 58829174317131) (lf 58829174317131)) (node (lf 1044962122311188646) (lf 9150639020528540401750) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3211601) (lf 828753601236353050) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 8191147090228696973344) (lf 548875)) (node (lf 2886000675) (lf 1026904284635430936) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 100059853570102) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016101) (lf 9371999951612480929882) (lf 16712016101) (lf 16712016101))) (node (node (lf 1269899) (lf 10201686040) (lf 1044931877956026416) (lf 1269899)) (node (lf 11879702699) (lf 9150638986443679940632) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 123151745286202) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 5460866824533992112136) (lf 958547) (lf 958547))) (node (node (lf 10403094675) (lf 116553870049291) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 119860995244116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 1144030862041055296) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 6272568601973985820684) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6789122479188201341064) (lf 1144026464867303500) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125908377182403) (lf 131948912001068) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772459235) (lf 9150639015030982262860) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 8191210134026410508308) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597587) (lf 3228009) (lf 6494019616045590200356) (lf 1597587)) (node (lf 56628540137507) (lf 1026904284635545624) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695823) (lf 1026920777310011446) (lf 1695823) (lf 1695823)) (node (lf 129207784521898) (lf 8855473108646722584676) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253963) (lf 1116976279800709144) (lf 127555697754216) (lf 253963)) (node (lf 11879694480) (lf 17046683692) (lf 11879694480) (lf 11879694480)) (node (lf 117112082825364) (lf 1026937269984591930) (lf 117112082825364) (lf 117112082825364)) (node (lf 1728691) (lf 6493929528659879837704) (lf 1728691) (lf 1728691))) (node (node (lf 954846693886673028) (lf 918834388870463542) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956091) (lf 125358956118106) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241820749) (lf 1144037459110920256) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 7305631306099873546252) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873855795220) (lf 1008926172627337306) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 12027736550504854511622) (lf 981896874993221676) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 107598678076773038304280644) (lf 9150611997831264501844) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277119) (lf 6272631657866327261206) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 909828290939273254) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8633995044390051610648) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 8412679167994082541622) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574767) (lf 720650715424620552) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (node (lf 12416606373) (lf 14227767354) (lf 12416606373) (lf 12416606373)) (node (lf 118211661586583) (lf 1026943867054456890) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 6493992579054663139336) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615985488019) (lf 125351036928011) (lf 100615985488019) (lf 100615985488019)) (node (lf 1144019320927797406) (lf 139653278580836) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025195735) (lf 8486457149184428113996) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 7231979437793722482700) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 1117018061242564708) (lf 10805829783) (lf 10805829783)) (node (lf 15637995657) (lf 981902372551442476) (lf 15637995657) (lf 15637995657)) (node (lf 61029942616103) (lf 8412724221582542372950) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 7453367393773962166294) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3391869) (lf 1044936280029069354) (lf 1630343)) (node (lf 59926403915789) (lf 8486484142194890063896) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353741) (lf 8855464076158700388406) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 936836691678330912) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 15704612970) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503480342) (lf 15435874368) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843413) (lf 1144046255204073530) (lf 1843413) (lf 1843413)) (node (lf 16712016057) (lf 6051198665889813790732) (lf 16712016057) (lf 16712016057))) (node (node (lf 84122774184073) (lf 123154631229504) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624729795) (lf 981884780365135916) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 8412724216084984234060) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 6272613642368306118676) (lf 3277089) (lf 3277089))) (node (node (lf 4362346513) (lf 10201071640) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 1117015860944044076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 9372062999808240975958) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 855785094605422618) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 891813892027105312) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 819738698957897752) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947140) (lf 981884780365168694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61030211084331) (lf 8486529217773582450784) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 42334217707533) (lf 83571943882776) (lf 999903583229689918) (lf 42334217707533)) (node (lf 12819226795) (lf 475180) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 136347495432250) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974899) (lf 6272523563778688778248) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 123151745122315) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 128657088397396) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244874) (lf 1053959967663112256) (lf 122060489244874) (lf 122060489244874)) (node (lf 17114579134) (lf 7674521151578461880332) (lf 17114579134) (lf 17114579134))) (node (node (lf 85232590957989897410068490) (lf 1008922873824018516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15369674949) (lf 116553870213164) (lf 15369674949) (lf 15369674949)) (node (lf 15504007363) (lf 8634040113371674230868) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 7674755343157132083220) (lf 3309873) (lf 3309873)))) (node (node (node (lf 872488965) (lf 3391851) (lf 7010555471708161441828) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1143997876692008984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449747535) (lf 7822338321638029361206) (lf 7449747535) (lf 7449747535)) (node (lf 7315742765) (lf 9371999957110039068772) (lf 7315742765) (lf 7315742765))) (node (node (lf 81605370723245044590002182) (lf 12214255627) (lf 8560181067388035842110) (lf 81605370723245044590002182)) (node (lf 131953275027600) (lf 116560447045686) (lf 131953275027600) (lf 131953275027600)) (node (lf 65426780905495) (lf 1144030862041055290) (lf 65426780905495) (lf 65426780905495)) (node (lf 958549) (lf 8559964864919107715080) (lf 958549) (lf 958549))) (node (node (lf 47830836387863) (lf 1008906381149601846) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823350956063) (lf 136354072559706) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034775) (lf 1117018059967332416) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293449) (lf 8560027917512914272268) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 1080983766665396314) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 1053954470104891436) (lf 15503909063) (lf 15503909063)) (node (lf 128108474425541) (lf 9150621005030519259220) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 7674593214670058078230) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3539315) (lf 101166210727974) (lf 11074183301)) (node (lf 95668988559498) (lf 8043735262827291246616) (lf 95668988559498) (lf 95668988559498)) (node (lf 62128917192721) (lf 9371909859828724056118) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291503) (lf 720652914447876108) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 14630871130) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 15301640250) (lf 12013838485) (lf 12013838485)) (node (lf 135804116066455) (lf 1144037459110920250) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 855785093397463048) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026202252887867526) (lf 128649974464523) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 175926223028256) (lf 139653412798566) (lf 175926223028256) (lf 175926223028256)) (node (lf 140202833862815) (lf 9371900864724097204300) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326231) (lf 8560226075896518934540) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 1117019160485757030) (lf 12819095707) (lf 12819095707)) (node (lf 1908933) (lf 1080981565829988396) (lf 1908933) (lf 1908933)) (node (lf 128108608643239) (lf 8486529212276024311894) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195211) (lf 6125039693076896153626) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188959098322862084) (lf 3506557) (lf 8560226092389193351210) (lf 1188959098322862084)) (node (lf 11068532859376786243596) (lf 8412724187497681911832) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353681) (lf 9150620988537844842550) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129454063665) (lf 101166210834470) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 16107266160) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 17046683712) (lf 105015777091735) (lf 105015777091735)) (node (lf 1745049) (lf 981896874993221696) (lf 1745049) (lf 1745049)) (node (lf 1007707) (lf 828743704692031500) (lf 1007707) (lf 1007707))) (node (node (lf 101715631349911) (lf 131948912050187) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235375299) (lf 1053942375476805676) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457250336) (lf 9150593979034708475980) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227943) (lf 7231844334202947633172) (lf 3227943) (lf 3227943))) (node (node (lf 87046201075363972919787536) (lf 119856968712216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 129206375243971) (lf 1080989262411497516) (lf 129206375243971) (lf 129206375243971)) (node (lf 66528037642341) (lf 8855446081551400173658) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490133) (lf 7231862355198526914592) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 101165808074784) (lf 1335429)) (node (lf 12013887651) (lf 8855256894083166552088) (lf 12013887651) (lf 12013887651)) (node (lf 114912724082829) (lf 1080963973643714614) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261609002) (lf 9371972933313251541088) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 79174300680324) (lf 954846692946640920) (lf 1044942878038360132) (lf 79174300680324)) (node (lf 62126769446959) (lf 14362001452) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879316) (lf 1026932871938015290) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 811059) (lf 7674476113383164837896) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 126453166161964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 119861129461846) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999919527894007962) (lf 1008926169741606976) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139))) (node (node (lf 119857170497674) (lf 1080980468130512980) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289221) (lf 125351036977196) (lf 117111747289221) (lf 117111747289221)) (node (lf 8634112179769926238370) (lf 8855419056655101018196) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424567) (lf 6125039690877872898070) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 7305766427282834440228) (lf 2483134469)) (node (lf 127005875364007) (lf 1026904284635594776) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 9371864823832450269238) (lf 6375989319) (lf 6375989319)) (node (lf 7315693645) (lf 9150639029324633423974) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433745) (lf 524295) (lf 1044957166723465310) (lf 1433745)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (node (lf 14430134471) (lf 1144031961552699450) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 6125039683181291503624) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 1080963975456096310) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251527134608588390430) (lf 128657893703776) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690001951) (lf 1144040757645852736) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244301) (lf 7010528436916257636364) (lf 3244301) (lf 3244301))) (node (node (lf 6375612447) (lf 1035951068926492768) (lf 6375612447) (lf 6375612447)) (node (lf 1630405) (lf 981901273039798316) (lf 1630405) (lf 1630405)) (node (lf 127558718603460) (lf 9371999948313946046548) (lf 127558718603460) (lf 127558718603460)) (node (lf 3522881) (lf 855785094336987158) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 3424633) (lf 8191246172719034187814) (lf 1105927)) (node (lf 1053937981793255562) (lf 8412679151501408124952) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448525) (lf 9371927874227233570870) (lf 14027448525) (lf 14027448525)) (node (lf 110621361578709332299202606) (lf 720658412006014998) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5435957261) (lf 15033524320) (lf 5435957261) (lf 5435957261)) (node (lf 1351829) (lf 16643981370) (lf 1351829) (lf 1351829)) (node (lf 16711868629) (lf 1117018059967332410) (lf 16711868629) (lf 16711868629)) (node (lf 16577781943) (lf 1044936277747367944) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 136348502523962) (lf 18143619768341) (lf 18143619768341)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 9150548943038434689100) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195163) (lf 828744804740546580) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 1144042957541720170) (lf 14966841503) (lf 14966841503)) (node (lf 15638077577) (lf 1026940568519524396) (lf 15638077577) (lf 15638077577)) (node (lf 127008828350631) (lf 8634112172065223917654) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 7305631313796454940698) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10268844169) (lf 3408255) (lf 101166881816624) (lf 10268844169)) (node (lf 4228259887) (lf 8486529178191163850776) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 9371999931821271629878) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 855780694075883568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 17046683655) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 123158993305676) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950489) (lf 1053954470104891456) (lf 16711950489) (lf 16711950489)) (node (lf 958573) (lf 7453151215494289850380) (lf 958573) (lf 958573))) (node (node (lf 12416393367) (lf 139647305891904) (lf 12416393367) (lf 12416393367)) (node (lf 55531042021381) (lf 4295442476) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025113761) (lf 8855464088253328293964) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 7010501419716539875348) (lf 3162411) (lf 3162411))) (node (node (lf 1008894837821472912) (lf 128653061865496) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8043708269824413548682) (lf 1080990361923141676) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404901) (lf 8855464095949909688410) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424599) (lf 7231871362397781671968) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 7305703374689027883040) (lf 548869)) (node (lf 1335331) (lf 918817891967926296) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 1117024657037197356) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 9150621008329054142554) (lf 16712016103) (lf 16712016103))) (node (node (lf 352267) (lf 117656804573195) (lf 8560145030894435418160) (lf 352267)) (node (lf 4228243495) (lf 8634112137980363456536) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 116553870213178) (lf 14295916739) (lf 14295916739)) (node (lf 132506722107568) (lf 127555697860712) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1812127763) (lf 3892674571) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 136353133035596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961290) (lf 1026937269984591936) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902529118) (lf 5682272791614206427148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780617) (lf 1053954472319729740) (lf 10805780617) (lf 10805780617)) (node (lf 15369543875) (lf 123151745237036) (lf 15369543875) (lf 15369543875)) (node (lf 7181475939) (lf 9150621000632472748108) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 936849887495585812) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3457381) (lf 8560289137286418513952) (lf 1335435)) (node (lf 15369281699) (lf 954846689523875864) (lf 15369281699) (lf 15369281699)) (node (lf 114362968260748) (lf 963870381587300406) (lf 114362968260748) (lf 114362968260748)) (node (lf 15772434634) (lf 9150666047623862812768) (lf 15772434634) (lf 15772434634))) (node (node (lf 253969) (lf 1053925885017407512) (lf 1044949475108126800) (lf 253969)) (node (lf 11215908654132681342992) (lf 15704342572) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916693) (lf 1144026463994478650) (lf 14295916693) (lf 14295916693)) (node (lf 2023603) (lf 8559955857719852957704) (lf 2023603) (lf 2023603))) (node (node (lf 10268876933) (lf 139646432804875) (lf 10268876933) (lf 10268876933)) (node (lf 35738356244535) (lf 136353804124246) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 1026943867054456896) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 6272613637970259607564) (lf 3482023) (lf 3482023))) (node (node (lf 1812111373) (lf 1117010364392734806) (lf 1812111373) (lf 1812111373)) (node (lf 12027664488512300269574) (lf 139646432968748) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 59930430971973) (lf 9150593983432754987092) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 8191075027137100775446) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3408241) (lf 855785095410728998) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 7896125281440327368728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 8855392018564662329398) (lf 14966989007) (lf 14966989007)) (node (lf 62129856929871) (lf 9372026982006338224234) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 14228185172) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 139650191573046) (lf 12282388643) (lf 12282388643)) (node (lf 14430036119) (lf 1080983764853276730) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 8191075019440519381000) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615582834835) (lf 112159514787898) (lf 100615582834835) (lf 100615582834835)) (node (lf 139650796011694) (lf 128658162139236) (lf 139650796011694) (lf 139650796011694)) (node (lf 105785658228184424664121374) (lf 8043735291414593568844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293455) (lf 855785093665898508) (lf 3293455) (lf 3293455))) (node (node (lf 6375596055) (lf 1080989262411497483) (lf 6375596055) (lf 6375596055)) (node (lf 14027382921) (lf 1080980466318344236) (lf 14027382921) (lf 14027382921)) (node (lf 1892455) (lf 8634058128869695373398) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 1044936278686892054) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122439) (lf 3187075) (lf 7453277332776530870314) (lf 1122439)) (node (lf 59926403964965) (lf 9371909843336049639448) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206733) (lf 9371954895824997842998) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946225) (lf 101165808132128) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5436088337) (lf 15435874315) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 14630469696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2040023) (lf 1117021358502264890) (lf 2040023) (lf 2040023)) (node (lf 1693419988264583272) (lf 5534689831825006821388) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261021641035644936) (lf 116557561364544) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 13624713411) (lf 918834384642424876) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918371161129118) (lf 8855419052257054507084) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490077) (lf 828747003763834900) (lf 3490077) (lf 3490077))) (node (node (lf 53330676293663) (lf 10200907800) (lf 53330676293663) (lf 53330676293663)) (node (lf 58829979623499) (lf 1026943867054456876) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 9371999949413457674326) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244369) (lf 6494019610548032061466) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 8560081971703559094304) (lf 286739)) (node (lf 11208532131) (lf 1053925882802307096) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 918834384642457654) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712081641) (lf 9150666044325327929434) (lf 16712081641) (lf 16712081641))) (node (node (lf 1400971) (lf 83565836697611) (lf 882809992917844030) (lf 1400971)) (node (lf 11879702695) (lf 9150666008041444212760) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 125351036977210) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 5682227753418909384712) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 116557561364524) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 123159530176596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 981902372551442496) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114775774) (lf 6493929530858903093260) (lf 17114775774) (lf 17114775774))) (node (node (lf 1269787) (lf 963886877550231636) (lf 1269787) (lf 1269787)) (node (lf 14295867589) (lf 136347495383084) (lf 14295867589) (lf 14295867589)) (node (lf 15369789635) (lf 9371999943915899535436) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 8560145015501272629268) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597603) (lf 3309929) (lf 828755800930730020) (lf 1597603)) (node (lf 56628540203047) (lf 1053925882802421784) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 1035927976698970166) (lf 5436465227) (lf 5436465227)) (node (lf 7584194667) (lf 9150621013826612281444) (lf 7584194667) (lf 7584194667))) (node (node (lf 385035) (lf 1143997877296545816) (lf 7674728344649111994430) (lf 385035)) (node (lf 16107577518) (lf 12214288438) (lf 16107577518) (lf 16107577518)) (node (lf 1761367) (lf 1053958868151468090) (lf 1761367) (lf 1761367)) (node (lf 135255098540210) (lf 828744803935240200) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 954863185621057590) (lf 1237015) (lf 1237015)) (node (lf 35738356211743) (lf 126458467762266) (lf 35738356211743) (lf 35738356211743)) (node (lf 761941) (lf 1035953265466703936) (lf 761941) (lf 761941)) (node (lf 3211529) (lf 7453205258689818394636) (lf 3211529) (lf 3211529))) (node (node (lf 1279072873855795212) (lf 1026940571136852058) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 98531217821735768159698950) (lf 1008918473160097836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 107598678076773038304280612) (lf 9371972926716181774420) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309887) (lf 6493992586751244533782) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 936849888703545382) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 8855355973274968883224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 8486466144289054965814) (lf 1712209) (lf 1712209)) (node (lf 69826438324327) (lf 666609718516678668) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695903) (lf 14362001419) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 14362001466) (lf 12416606357) (lf 12416606357)) (node (lf 135804653068487) (lf 1053965465221333050) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 828753600028393480) (lf 16712130791) (lf 16712130791))) (node (node (lf 118209782145171) (lf 125353654517818) (lf 118209782145171) (lf 118209782145171)) (node (lf 1144019320927797406) (lf 128658296356966) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862875) (lf 8634031101774372962380) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 8191210129628363997196) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 1144039658134208523) (lf 12819112095) (lf 12819112095)) (node (lf 1712325) (lf 1008923970718318636) (lf 1712325) (lf 1712325)) (node (lf 57731273252903) (lf 8634085150467459645526) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 7674728322658879438870) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 3416479) (lf 7453340383171314171946) (lf 1122313)) (node (lf 11068532859376786292772) (lf 8855419023669752184856) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16175079633) (lf 9150611981338590085174) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 1044923082332766240) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11879456909) (lf 16107044871) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957927) (lf 15704342592) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950549) (lf 1144050653250650170) (lf 16711950549) (lf 16711950549)) (node (lf 136905708339384) (lf 6124985642184786214924) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 101715094462613) (lf 125353654517824) (lf 101715094462613) (lf 101715094462613)) (node (lf 14161600707) (lf 1008906378532012076) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 8486511192379956658252) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195173) (lf 6493974571253223391252) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 112160387203096) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 1144037459110920236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 8412724223781565628506) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391829) (lf 999900282681540634) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 936849888300892192) (lf 1106053)) (node (lf 11476983971) (lf 819738699360550936) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947084) (lf 1008906378532044854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930565173291) (lf 8634103170363527299168) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 5167751181) (lf 83572212318232) (lf 1044939579503476798) (lf 5167751181)) (node (lf 12819226791) (lf 524332) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 139646432968762) (lf 1744981) (lf 1744981)) (node (lf 1007715) (lf 6493884492663606050824) (lf 1007715) (lf 1007715))) (node (node (lf 14161207443) (lf 123154631229484) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 131955623329876) (lf 16711622809) (lf 16711622809)) (node (lf 122060489244826) (lf 1080981565829988416) (lf 122060489244826) (lf 122060489244826)) (node (lf 140204243140798) (lf 8559964867118130970636) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 86871821664394) (lf 1008922874092453972) (lf 86871821664394) (lf 86871821664394)) (node (lf 14295801989) (lf 117653516058668) (lf 14295801989) (lf 14295801989)) (node (lf 15504007331) (lf 9150548947436481200212) (lf 15504007331) (lf 15504007331)) (node (lf 3326257) (lf 5903651740395191353366) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1409359877) (lf 3441003) (lf 8560081973902582349860) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 918817891968090136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 8043699250522946633782) (lf 5302214727) (lf 5302214727)) (node (lf 7584194661) (lf 9150666049822886068324) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187979) (lf 12214951990) (lf 8560226103384309628990) (lf 1187979)) (node (lf 16107577488) (lf 117659958689846) (lf 16107577488) (lf 16107577488)) (node (lf 12618104422856248672326) (lf 981902372551442490) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023543) (lf 5903651732698609958920) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 1008906381418037302) (lf 47832447000599) (lf 47832447000599)) (node (lf 69823216705591) (lf 139652607492186) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 1144039658134208576) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326217) (lf 828753600296828940) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 1117012563684425818) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 1080976068271767596) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425509) (lf 9371981933915436531796) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 6494019608349008805910) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 7305766428382346068006) (lf 13221666949)) (node (lf 1053937981793255562) (lf 9150539907251877609496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12396644407632502292496) (lf 8265123229802647207990) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110621361578709332567834670) (lf 855760903269236748) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1140957193) (lf 15033171975) (lf 1140957193) (lf 1140957193)) (node (lf 1515685) (lf 15435874362) (lf 1515685) (lf 1515685)) (node (lf 9076798001593970114710) (lf 1035953265466703930) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 891813890416492552) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026205551489900678) (lf 128652189450298) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1441187619047604256) (lf 131957099724906) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612375) (lf 8043744298613848326220) (lf 140202699612375) (lf 140202699612375)) (node (lf 3424537) (lf 5682272796012252938260) (lf 3424537) (lf 3424537))) (node (node (lf 14966579355) (lf 1080992562758418538) (lf 14966579355) (lf 14966579355)) (node (lf 1613961) (lf 1117010363385823276) (lf 1613961) (lf 1613961)) (node (lf 135805324288199) (lf 8855464093750886432854) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244363) (lf 6272613645666841002010) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188963496369373188) (lf 3539325) (lf 855785096081817648) (lf 1188963496369373188)) (node (lf 1433647) (lf 8634085116382599184408) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 9371981917422762115126) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 855777395541000234) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14026940553) (lf 16644104312) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 116561923440716) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711852185) (lf 1008918473160097856) (lf 16711852185) (lf 16711852185)) (node (lf 1007675) (lf 7010429357724455305228) (lf 1007675) (lf 1007675))) (node (node (lf 10805780631) (lf 131950724382784) (lf 10805780631) (lf 10805780631)) (node (lf 1613893) (lf 1080963973643681836) (lf 1613893) (lf 1613893)) (node (lf 1585320401323032608) (lf 9371954907919625748556) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260711) (lf 7305631310497920057364) (lf 3260711) (lf 3260711))) (node (node (lf 123705863954585) (lf 123155503644696) (lf 123705863954585) (lf 123705863954585)) (node (lf 129207314784459) (lf 1117018059967332396) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621357445551800420) (lf 9150593986731289870426) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3539285) (lf 7305649331493499338784) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8560172043696106668064) (lf 1597573)) (node (lf 15235113123) (lf 9150404799263056248856) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 1116992771199549494) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133265261412394) (lf 9150621011627589025888) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918813498284261508) (lf 963853892201398296) (lf 107764488454212) (lf 918813498284261508)) (node (lf 35737416605713) (lf 14630469676) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544308434414017740820) (lf 1035940071326974010) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 679987) (lf 5682263782215928414216) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 128652189450284) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909018) (lf 123159664394326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 1026940568519524416) (lf 6510321755) (lf 6510321755)) (node (lf 3252619) (lf 828747003226963980) (lf 3252619) (lf 3252619))) (node (node (lf 981871590588432522) (lf 1117009264881107028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311429) (lf 126450682822700) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 9150566961834990714964) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 6493974572352735019030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3260783) (lf 7674701308757696561188) (lf 4630618117)) (node (lf 819750800901554310) (lf 1053925882802470936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 8043735279319965663286) (lf 7449731143) (lf 7449731143)) (node (lf 7315693613) (lf 9150666050922397696102) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695889) (lf 1105984) (lf 1695889) (lf 1695889)) (node (lf 3959840803) (lf 126456051843126) (lf 3959840803) (lf 3959840803)) (node (lf 14430134423) (lf 1008926169741606970) (lf 14430134423) (lf 14430134423)) (node (lf 8121147447) (lf 6493974564656153624584) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 1116992772206690358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96114251522628260181950494) (lf 131956428636256) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701855) (lf 1080992560946430016) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 7453250294686092181516) (lf 3162383) (lf 3162383))) (node (node (lf 2080595991) (lf 1053965467436007520) (lf 2080595991) (lf 2080595991)) (node (lf 15637995717) (lf 1008922871206674476) (lf 15637995717) (lf 15637995717)) (node (lf 127558718603428) (lf 9150666041026793046100) (lf 127558718603428) (lf 127558718603428)) (node (lf 3547567) (lf 882806692101259286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3449251) (lf 8560289140584953397286) (lf 73735)) (node (lf 26941055131685) (lf 8486466127796380549144) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595533) (lf 8412724203990356328502) (lf 132505178595533) (lf 132505178595533)) (node (lf 110621361574202983892762670) (lf 101165137092630) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214731785) (lf 15301927012) (lf 2214731785) (lf 2214731785)) (node (lf 101167016476820) (lf 17046683706) (lf 101167016476820) (lf 101167016476820)) (node (lf 14430150809) (lf 1144039658134208570) (lf 14430150809) (lf 14430150809)) (node (lf 16577650871) (lf 101164197462024) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 136348770959418) (lf 13745439023113) (lf 13745439023113)) (node (lf 4765294659) (lf 139654083887216) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579551) (lf 9371909871923351961676) (lf 140202699579551) (lf 140202699579551)) (node (lf 3277083) (lf 8559964871516177481748) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140627843104918) (lf 1117024658312331376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1908873) (lf 1053962166686400556) (lf 1908873) (lf 1908873)) (node (lf 135805189808295) (lf 9150621006130030886998) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457357) (lf 7453205266386399789082) (lf 3457357) (lf 3457357)))) (node (node (node (lf 684626317392527492) (lf 3441023) (lf 7231979457584931782704) (lf 684626317392527492)) (node (lf 7449485359) (lf 8634103130781108699160) (lf 7449485359) (lf 7449485359)) (node (lf 5704933443) (lf 9150666024534118629430) (lf 5704933443) (lf 5704933443)) (node (lf 16175136976) (lf 1044931878828441648) (lf 16175136976) (lf 16175136976))) (node (node (lf 7674638256168252833928) (lf 17046757502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 125358016593996) (lf 105015642742935) (lf 105015642742935)) (node (lf 2039961) (lf 1117004865827602496) (lf 2039961) (lf 2039961)) (node (lf 893021) (lf 7674512144379207122956) (lf 893021) (lf 893021))) (node (node (lf 10805780629) (lf 954875280517398604) (lf 10805780629) (lf 10805780629)) (node (lf 11953868503918561476612) (lf 112155286781996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101206689) (lf 9150611993433217990732) (lf 15101206689) (lf 15101206689)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179))) (node (node (lf 123156108132504) (lf 131951596797976) (lf 123156108132504) (lf 123156108132504)) (node (lf 8634004080183119200394) (lf 1117019159478976556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835916005) (lf 9150612001129799385178) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490135) (lf 7305658338692754096160) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p37974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc3a1886710ae1cb43e58073000e0e9a202c091080948665a88b570c9e2d7a90bc06b051e034a909c1c1010a484a90ac2e30ef1484e08382e32365484605f82b4a41f167c115520d806a0262905c0e1086e1c7a904c42f00be0d8c1d4520780be0ea2901d203016948163f18458a4071d0c39880748e931d2405a52018e0a0cfa8ffc05f02c204fa8fec61907dd47ee170823ea3bb15bc8ee51f98e621f9a38fc05f0e3d47de39083aca3eb1cfc05a516fa2de08ca428c86f10a21a828f9c32d155d01c602f803900e147c63988792a3df058406f827b0ef147b6189830aa3d7017c01d8072a3d30d4415551e78ade116a8f2c0bb019a1c1432e917b8cc20ad23bcc05f2336204c3bc8231001e00148bd519b80be1cd43a9919aa323464411b51e3865a30523d6c8410f59478633e82b0a2ff005405a917f0e391e16409878484bb023c12e51df80d2076c26181528f8b215c3e247d18f621f4239cc73901691d063a080b4a1d302d48748456a3bb02d422d90e9a1d21cfa8edd1cd06b54766398873ca3af147c24085350a11475629a8e1ca2bf01ac8af424d810e09328e2c6b12389474e1968352a3a321f43d0c86f0f41473e07782aca353022c07791a8a39b21743db51cb851e08fa373c6e723931c0442d886f10d91ba6358847d0a421ba2394c7290fe9457e147915ea38f44242b951c58d721b9a8e1c87d100721bc4015151a32a1e023cfc79f10f6454242ec85f10b91d1e3a380b4a3831ffc40f88808fdf21bc3f751bf86a61cae395879e8e171b0c29d870aa37b17c486e51bb85760cdc18f51b981da462a43cc87b10f2452a391c0eb0e45459605d80c122c91dfe12780b522fe1dfa3bec8670ef946de10685d1047146d642b87748e63215c39851b380c202d48c98144a36321ec3cf51af81f615fc10147918efe1e44154473b90d21cea8b4d16905514386350870121c2213a8d6d1750e1546ae358914b22eb1c04870887890431a848ba8820a353014404e519f810e018c106919f049e1dcc8d3c8690efd46468c88774a31b018c8cf47398e7e219c39c477181b609a415447238116011c04e47218fa202d439187488e371dc43bc871b0e421cb43e7918ca34b1d0c05a471f816a1cfc3a1871b0e3e1cb43e5918da31a01d28d1c8570f9546863bc88130f9d467e1068232a33b0d8c25983aea33701c4001813c8f2321a43c851998122110c0695197a32602d28c7d18f0169465642b874ea3271d3c8c8c8570e85463e3a290fb02791e563908794a31b001c1d4518b811645923a5c8670e954626030803901be05848c3c07122cf02d48b3872c8ebf21043af5177a2ee1dc28c2c1bf0279460e4338770a303019c03f475d90d21d7212ec21104b91f1e43387c6a2ff21a43a0419b811a066a8bec0bb05591d463a888410eed45ee09e807122f31d2c8bbc8670e5945d643d884ea2db023c8b650f7812243da8b9c7210ef145c643e883590de20d28b7c779016a1c843a3516d852a09620cfc08d033d45ae1068230833f044c0cf5169816a1e3c8b3c8670e7d4596027809ca2c702ec05e834ea2c301ac14b915f841e08fa8aec3150ddd21260358297041e0902393c7271091456e35c870922b343443725157889e108a869c08d033d0d2635c90d2868f0d240668346a2ab086410d86ae8dd312743fa86e90e531ca443151538a5607ac2b951518f660d528a7c14b061945360c881aca2971ae48985123a2461e7a392c85d0e4a1edc1a9514985320d4a8a3c0d10ad1451640e872922871eec1aa5141842600c2395c72b0f6544fe362870aa27b0d54175913b8f661e6643d8798a273183c33f51378ae244d63f7886f102d44ce0f88354a2631bc4385512f889e19fa896c6b10dd144ae09b82ea8ecb1d943f8c85f0fe12006400887b0ec144a636687108eb31ca43ac51279012207c3d2512590f62002891c87b10b1448607c82aca23f1c943ce82eaa23b1fb43fcc87b0ff1446e015802d0b39446636581370971445e14a8254a22b0a4c12b51138736108a888c37f002a1f044338718a21f0fdc211510d8dca442e2b8910990ba217c40c510784220952882c4d109920472881c06701ea01fa873c36d21cd4406048844906da10126bccd79220217bc2fa8d86a20336442f88d849af335fc6be85f31af11ea643387a8a1ff02fc06781fca1fb1f3487dc8410ea1175e2e985d70d5d43e606280cb00610856380882510be21c2109c213042a1aba87bc44b080943d60888494a1e7111c878c1d10ac50b5616a86ae82e703cc0e6817303f906160798067030a01fa406c8671019081605c80c7040107fe10280bb03fd43be0668200a1db03e415a50eb88ae1f1c874c8670fc5439e048844907f91596048836721cd15862b280cf0ac1439e20d844307f94396380835310da21bc3da50e38452089c01850e190f621aa86fc21704a9437635886e70b5e436e42d882390de208a86cc6f50a46190413790d78e021e2c4258872a1ab1bd429183e70a1511c628f850888c3118423880d2a1a71b9c38490d190b2433e43d8878a19b1ac435e86e88333046c0cc50cb8d621afc37450c9890e122401850c7955218d45ab467b8c760a8433d50c58dee0aec193831ca187085c1498246a183147c37a85350902141a20ac6390a52105285fc2a10c7609ba372c6b10dc9) (ReplayFast.packedGroup 6 0x1962961c119032d1536245854d0a294b0608692bf8396065a95ec0dd007e103c04c52bb832e066c08d85148f23097c1058790a4f703e493d51fd8502083418d82e323f94ae607e82b4a48f166c92352b78e0615aa95ac1cf255d4ace2ce86aea563056c957c0f903f54ab606681faa5571b6438752a981f207ec06682ac86e30dc41b786aea54f1f441d352a5a2ee08ca8a8d15104a145f6066917ca547082403892a1a2ee08c294fc0f5055946868d08234a3c303f48f0529d889a0ee294dc433103d4a66077918aa52f01a40ec80d2a52b00d403952938dae1544389527b839a49ea0c0c0f503014a4600d9180a51f16342de418180920602916c06924594a360ee8344a5170a440ee874ea513164c316528786be0e9a942c29105594a0e3d8877a8607004c1d442fb86060bec357528184f617343358658a4ff163431651a1a3420eb293ec72d00e90b3616686aea4f705d40fd5275903e1d2439687d124e949e6109822aa4ef1cc403c527580ea49ce00383a6a4e312cc0a25205903e48120c0c181230149be409865aa4db0bd41a2526b86ca0ee2934c531245548be8c1922f0461499e25785c7077149960708078a4c7012c8c05261a4b20d1a92fc5cf24bb0d7c1d4525b8afa080292cc6d70e1d495e0858150a4ab1ef4380525388de1a1a928c4690d0d1e4613c8791049d493e31b883aa49b1f8c22b522f85c20d12210c0f10842027a915c70106d71ef41aa436986d60da435752258386207a90dc07322f24612909c6d7241b1544387520b80924602903c871103a15c28ffc73100e947f61288781236a08c28fdc161230947d6078809c861f014404e4307860e1a9c18751ef846e47a68d083a88e8701ac3a151e5888247920b6c08302d945be031916ea323018c8c851ad8de246b28f3c0e9245546ee044920a8e4310dc390471b80ca1c6a8c4c1b923111dd60318774a36f038c22b51ab8866479a8cfc27d23d1467604491fca2b70224912513f8882486a43dc287242521de03291b690eb10e48ce48738de246aa1a4c6f1069121be03691fa90db06e48ff4869837247ba433c431240d217e041920c90af0a048cf484b8dee46ea422c6f122b5210e378913e80eb017c03a407780be01da039c05f00e501e602f80788c471bcc311461f8de6187a310c6f30c411876379861c8c371bcc30d45078dea141a2d8c6b30b6108c603182308133020c04c424f810e093a0cac08503290eae03283aa875301941d443ed81120fb21d3c065074d0ebe03283ae875b01941d6423580c608d211cc063047108ce0318232846f018c11b414580c2051209fc061027d05060308140828701840a1413d80c204f21f5c08907d510562298414893f1ad424f44a38d6a128a250c6b50941127635a849c84a3021c12843ef81120fba383c6f10e0d0c7637b831c8a171bd428545098dea1422238c6f508e10c8e37b832286431bdc190431f8dee0c7a375c6b10dd5126e35a849a8e131bc438445b38d6616ca2d6c6b30b5916be35985ae80ff01a403f484182ea48ba3fec85f0ff91e7642f879c8eaf217c3ab482590be209241dc86f10d91f7643787dc8f1321bc3c4476390de1d8a416c8571059207e43391f48e33219c38c47d390ce20ea3dfc8670fa51ef63df87bc8f4f1efc3d3478d8f7e1e323b4c7bf0ed11d6e3df875a903b207c40e4809903e20223ffc81f0ffd1fd640f87f48fc3207c3f04767903e1d9a41cc84b10711f7e42587de904f212c413471d90f61c72419c87b10651ec63d8884490631ec441847eb8f621faa409c813108520be409882e90232104408476d90821db200ac86900291f0e43487c28edf21a43b7470190ee1c02438c8750e0121b6436870090d721ac380485590e61c02429c8710e011a8642a86a0909f214c350471d909e1a8200ac71d00291c6638c8014a443018c9105185820e01848c2524b81d6011c8c051cb80d6472a8ebc6f523ad1c2e378870aa22b023c88a5117811e445a883c08f220d0ff604883fc8147022c051423f80d608fa1ffc09107fd100e0488402848f01ac123424380d6090a120c06b04810916035824484ab023c12a4257811e095a12cc08f04b1437e04790de84b7023c12d415180d205420abc06902ad05660348158813f022c04f40a1811602820aac06902a9054e0348152833302340cc4197811a065a0cec08d0339430e03590c2a49301a40e6817502a1491e2cc80308f17212c3c55245839a07ea04ec08b0139490e13e80e506a20a9a879c57d21e549060e8923f8af607f291ec57f03fd0ee603683b8a477056c91cc57b03fd48de245851aa2d7466c3d7c8130f5d1dd614381c1063645ac19f877510ae1eaa5e6c53b17991f6e3d887daa207012c881407f809201fa91ac469084548ce01683a2a46302340eb874ea45f01ac0e682f702a148b60e680d28e8b083c11540b58e8a02d20c2c04b030947ee07e844501a51d3e07e8739888e034a0b6c739013101fe0b6807e8e87017c05a805f0e86215c3a791fb027948ae3368458a4532a5c54a832d1559489e3e3872c8e43017c0448721241148961b191fca44738346f9853b1b8d46468c880b4a4430a048b5521f8f921f5643487d4a43b023c14680d288030244200473f80be02d439f88670e5a01d4002916ea4371c142a55193816a464c09f47cb816a)) (q (ReplayFast.packedGroup 6 0x190c2c4861aa8130e1c1cc8030a80f06cc3b284a0a467006c919540586620d52a01c05301455006048808f25114ffe29d9094a7fb4104826861920a923a62f988e8a54b4a9403a53fb8de64f0c4ab53f9a0da3d2c130907aa7ef0244047864f0c56255a9fac7ed0ff212e29f9c52f02424d5a9f8c6010b794fbe364858921c14fb636a8710a7d70c943884fcf84d23cea783c6331e0d3c562c286b321c13c467e78f1508123c427e7c40b081a3f3a903c453240d4fa69bb8572909f213c9f3c7f509354f9629692fe9ec719047b153e38a6621ca7b3cf711ece068c77a53e188ce109a9efc091011e18f4319891b24fe247a9eec5310a4a2602275cf651e560c6c27553dba0ca09a479e53d98cba4f5e409874686931ac419b8348a7ab238c2f888e889d7022c04684eb1e554f4e32092fea7a3099412f8f42a7933ccc1309034a61f0244045846d084d48de2c385aea257092c7b24f6d812202342a785189ecb023c7b2912b0346069c7b6512b9eca022c0478ef103423c9a7eac5271fa93fb62f685be9fab1ac443888530fea4c3a7b1c091011e18d431f93c89eaf11f424e49e5812202344f24f1b8d9644aa783c58704960f9c31049e5890a146a275cf1b05c63d5c7cb81a91e0d0bae7b182eb11760094060815102b2030c1a293d11faa13ac15d8091011a27943d3831f032248dc4db49e5811a220c4f289b703223fb24f2c091011a122c9e3851d13ca14cc42153d1804a03040a8815909d625027eac17502de3caa7b1c2eb11760094060815102b213ac9e84f1b811602347ea8f6303523c6a9e8c941064e25ea9e7c855279b209c2d64f658116023c0468f1d1fae06a47b253cb864e24b296bc43725ad4bee97d861ca2eb45d438453c9930e49fc4c253c78122023424585570a394f0e048808f0c554eee9dd89d70c76247a9ddc62f0c6a248a9d7c5f511e944f637b93ae9ee73dcc31b863113ad3dce4e1862f13913cae045808d1e433cac79042eb91760304012815105d605f40bb8171278d0bae01280c102a205640b893c305d53cae9dd8f73034e3caa175c8bb12661afc15d812f01860304045834512d60c9c89e82eb27760c7c3d0879aa23f447c43f4f219e423f6a9e3c191011602347ec8f1f03523d9a9e2c5370a114f0e048808d246d476601a807323b2217a89ec6bf05760c9c89e53c18e52127298ad31510a54efe9a5849aa77b1ac4372885b1ed3208c41d86970b5d3c867b481a91e414eee0d081a31ded4ee630282b4a76f0a4c10b8240a76b47ac8bcd17902794ece14793a8a7631bc431a864f107621f49cd53af8c6a092c43591b10639087610e821f0d5d4eb686085351006205c2b953ab810e09e43a353a9841e09029d3c569017611da90fc43706c60ebc90f83eea74b15ec2b4471980c6082438c53a388760d8c2e883aea74317441d6539f811210e440f539d8c26095a9cdc6c10e114e6607c81cf01a54e5e33e82aea72b03e49c9c1d101a54e461469106a71f00b49b390c90259498e0799262a71b18dc9ac487990f221629c5d0db0dc94e262c385b0a70f102c2048ef8a41b483418c53858d6247268e490caa7070a8487253818cf24dfe3938860a41b1b44906537da5920e9a8e1d1c30a110bb607d80ed1dfd0b9e173869505d91e4630c8790a41b073c1a2920d017a080a9bdd1f908b14de614b8344a6ef20744385375811e0a5406953738c5244029b8c103020e3ba29b7c29106894db600a872ea6d702f41a2519380c2464a9b4c059006148369068346a6cf16549b2c6dd0d5d093e13c820b04be093a9b1c43f0b960ea29b0c66d0555465e0e9811302b1050e0dc919702854d7e0ea829506894d7614782b0856f03bc04f42af856e02f4157507184961914838535b866e432c8689130a6b316142d7535788f612729aac81d11014d4e36986090ddd4d462458516a69f03c404f534d8d4616fa9a5c7f510e14d2629b93478a3e15ca2a6c3f70a994bce31892f2a68b1fbc41185ad0d36126a992c62f26494d0e24284aca6830cb4190533f8b1a4cf630585bca677163499cc3f70c4d4cde1ca84aca66b12141cd84ac8c3f18d443588330c3d4cce36f84d6a6631b7c185532f90aa20e4310532d85820b7a995c39b0b854ca60868196a64f1b7c0a5830aa6334c6424e53258c8a187a3d1c7f10f454c8e2c68626a6430fdc28a531f8ece21c298ec8170ae14c6e2c88030a6331fd498bc86322594c563f8849ca6271ae48965311902e20643f7930f90ba1274349912ca61b16442c78030a5df14ac977530b890a1452984c1d5032d4b9629092e4a60f1af4982d12d260747341aa530183c21602138c2a104e14bfe8e4912ca5fb075495d52fb9072215297cd1b10ec14bde380868f22594bd62c685bea5e7022404392e6a5e3217441b52ef810a020c976c1f1035d4bae8eb880525d3217489652e78b0e1882972c47d0a154b8e36b8716a5c3018c3e791a322e646940058232a5bf022421d881ea5bb022c07680d2a5b7014c04f52d986360cfa92dc0fb24b54b5e1b192d58752489c03a50fd8396143a39cc1d101f61ce243ac061096621d487e8144867709f41a8833aa5a700ec968c0e100e94b3e2c98626a59b09f41a887470f5e0cea965c03b07524b269138072808f011c04f52c783a6044c0cb450f8a1e0662962c6690b96) (q (ReplayFast.packedGroup 6 0xfae1b0840907d5445610b9114a4db075414a926ca90b01142d48380a5570d2c9558344a907112c2888566a90316641fa8626a8ff0244034830505fa45543578375006151f62f285e1060a1b6c0ac547b83b20d32a3cc6a30d524554a3bc28f048151d6029809ca8e70d7c218840f007e4af40b6873d026a468c1d354718c7a16b2a0dc6bb0b0a506c37253f78ba24fdaa37c52108fa126aa36c70721a244b2a35c209289d518e39286eaa6ef4ddc2bb54618af2140c2b1545985c24d7a9fac4950d5d4c5e1ad8577103a1eea980c6a50d5a0c428c6c15b23194b560e39215896604fa3ffc2a106b512de35e84b70ffe4c5a8c6c0c7017207ea89ac5bd217b1aa42564fab87363eaa85dd37f0ced405e36d84d6813309a404c4fdd8a664c027d5c58b0b793e9643086ea9f3b08241184f5784964312796c06d00d21aa435184d6910f10f402e81c70966221c791c0e104f6207c8c9872d000601ca772c20d22dd3b1e09a816c9d7b0a048c64eb784924312759c87923893a76772840d1d393aae2908f569d5312ac0964e9f8dca1c7442c4e918f9a468c87d91a5001204fa747c5870c6216ba4d2c58b0b7d25e60f889789347162c2e149698a22434a49ac7d50ee517a614392148bcb17a435185e48b7716ec115492f925e3f740d38f2c925f06a40d08f2292571ae438348a38daa405a44cc32d229515d61b183ea893f127c7508e8d03463a7a24fc49f1d22069c75b449f8352068474742e5a8c6519417286ed09ce22cc45f80c70172056c101849f03e6236224fc0691f4204dc46642e589ce13cc4518899125604dc172815f02c215d4227806d00ce0f841bb8935093e5194497449f88f6127c3f7881712c924d6a32893492cb149c2b9492b85ca2264451815f02c215d4227806d00ce268c27983e1131e0ddc2938573226a128a451c2e5018e02e444c815b040615d4227806d00ce228c495816309e60f844b2837728b21b2c23d93f5093d24ae071806d00d601a47d48fa51f3a10c42e7871b127224ac11949398026001496a48a38aea0b9407180c7017222640ad820300da01ac03488a31f523e947ce84310b9e1c6c11b892b85123eaa172c0c7017222640ad82030aea113c036806900ce0b947598ea92176516427983e106ee228c03480671d6a01b4758806b1d56173c17086cb12710b9606380b91132056c1018575089e01b4035806712560b8409b89691346516427983e1217a3b2475e8ec506ee42ec2e782e5127317a44d2492b818e02e444c815b0406019c4958ec72176019c764806d1d8a01ac75e85cf0bd2519449c492b9132228ea32892a9133228ca349461018e03241a680cb09ce13fc44c8569115e224c1989094a8d31b3437748a3862e15d4227806d00ce228c44c84e709e60f8444f889d06ee11ec293849b0fde205c0f88572a2ff1f0c397506180d2019c8304131826604c48bf511d8e5a1f1c1d349bb8c6e4fa24d2c939133626ec4d2852708f604dc88e546788f6126aa32c6d3062a514a965c35f259547c68f882a8a177032c06386d121754ffe3e1837ea17b031c05c806702b607cc1018ec6a1771b342b450619eba4184752806900ce42e60ae8eaea0c301a47ae80671d813dc6010801702593d767b8816102c63d727b8cf7102be3e8282fc2390ea205127d3c161203115d6a31815b0aea032c06380b909ce15a483090a5040601a482f8fa6a14b23640f988bea0c3031c2ba80cb09ce15a485293fea0bf056c18a9454a0bb42e482f905d0b96418285cd0bd2172173485d50bd8b9e174485e50a58dda0f64852546389fe2222a30c0c9018e01ac034834b060d517e198884328bb0d4ca2dc7bd110524ae49a81f312551fe63fc9118a8b3268c0f98968a02f01b403585e88aeb405c27f84e709e6222446688d9118e11ec45f81f30aea20643fe9119062a22ca4cac3271129259644e899503e6259289bd1370935447625c911d0935405e27f86cd0dde0f6480b545780da01a40338fc11dae058480a54559112233409b88b2a02f031c05c8203202e2222a29c06b00d20b04186501780d2019c7e18ed902c2405a40ac58b0bcd1fe63fc8814a7ff22fc46688d90196032406386ef0da61b3445988ff069a15a419893fea8a31ccc3e683a7000e01ca19dc1bb0675513e13d916ea89b1c6c119513ba2760d52a25c1d3098e05ec0a9544984124fde1448232a3ff47fc3f352898f8a1f5a4a8c091011e18649fb895725122542a23c5930bc151161b383fca8871b64388544184fe036c8d2543fa2aa08faa1ec505032948060e4828b240150ee0df8107028950e603081c70e8d50de246943586ea1abaa19c51121cd50c61408238a85f015c25583a2a85b045c266815890af07140a242a381121864106916f0466215c3bd82a30f6219629ebd3d70cb150ae0f99429a6061baaa13c7f10f6d1e9627087a4a84b14942978d9c8f4b1af435b87a51b92508e2a7870e8f4b1af434a86b70d26508c65c870f064a14cc0c8831f0f4a20242928508a8471adc38848079072201aa10c1530621507e0348153004a034aa0ec06b0482009c069541b90b6208c2d64801900206baa03c097280d506636a870ea82f1aec37254158906504e36f86aea823161c2d645b1839e4dd224cc69b093216c2a07c3f708514fc62c593f0a81b147c29b8506a817) (ReplayFast.packedGroup 6 0x363e60286411b1d362e6c586350c5e3022600cc012b9b18cc31a862f176d42ee85d91c4ab97572c704863517c1572e317863b17bd391e72386350c5e301aae4d5c90c6618d45dc55c9980619046c655258a765494495545da8ba1c229c0d3812389571e32485f30ced571629d9158ab871bc437a8e0cab0b1bd4ac255c190761ed41ad441788a6025c20b55bf8e460f82adec3750b79391e722863b1805362e723863b180930064028d8b0c823002402c6390c762ed23fec7fd100938c6718863b0c6e2fca63ec6b90d7e31f2718ce310c7e3002a65c52b2995506e31f941aaa4314dca904f09826e3c22addc3310e1556e630185e5051e1a02adbd5b70a46147c6ba55b79bee14a46b455b58dba56ce2cb86aeab6303bc04e55af8a8214dc6e955ad8a5614946fb55ab8d521a9411d85ea8dcf1ac437355a98a823732ad3d1c72259569604b92ecab4714ac69555a18b1617f42de559f8d763882acec6b90d763622acdc6db0d5d56063189580a2871d9c8a155998a6214ac6ba55978a56565a67bc52b0a6233daacbc5311ad935de29585311aed5656242805900aa12b2ac9c33121c95646292852b1b311c9639286e4ab1f0a643425587a21647129c5c631271650428b8d56522e2561aac6c63f10754f9ea088829a7ce20a2ac5c47d2a8711ec6e5552faa5e1b92200d5430801438689785708b47168c87055898c7a0dec9df55878c9e1b04383558588fa4efaac1c37b26893586290852d0a4e3582ac0c635173955fe41787ceaa8f551c414557d8a761c1a8dec5850d7646f298dc5c50b7e0e7c98d557b8dba0c32a72c53b29c94efe35a93beaaf303bc341557788da1602abac6030ddd1d6e3fb875b02c955ce236867eaae311a4302867ea27311a489c556f8d9a1c3aa9fc6bb2a7d55b6aa183feaad70144051556985321a0aa1ac3732869559e304867eaaaf18c4aab554381a202fcaa155658b12193c30d55638cfe1a04147956181fa0ab2aafc46f0cfd557604b8272a71320949c4555b8532556622786869af735ec31f863d176935ee5f986411af5555e31a86331761550e15695428fc3435c1394419812e21c43f08418aaab182c2df55538a5e14ac2988d48aaa314c46a94cf18a6233c2aa7c1f1245555362278416aa970cc491551498f7a4522aa4c6330c6235faaa3c7f5094555162c585fd0b7d550e2218684aa83110c1ff553f8be21b929a5d34b094554f636d85e0aa7714ec9f4553986da11241ff553786d6220aa9ac6f30b0e18c4a99c2150b5d54c636b86aeaa5f216c40190c0aa5b07c40f48a74aa571b6c2f55529a18229aaa93c53527d154969aa8570aa471014221842a9b9f15046e755218a763712974c6b925d1547e0f8951d864e536aa8dc1f12a330cc4a6d5517a24e0c8aa8ac6bd25fd541e31b9506aa2711ac06951dba3b644b2973c63125cd52c636283310e114cbe1ba8404a24b1284346c7f510511a2e892868b0d1a1884403850aa24b21ac99791252961544636a85eaa94b1aeca52940aa9b317cca7f94d910fd543e2f99416aa1b0e449f8419f83a6067aa85c81d0aed54262338580aa0f17d4a82c83b10b61baaa1bd4370809540e98f81b2aa031fd425054ff8d82192438354fd9b7219246d854fb8c8a193c6d954f9a1ea1abaa7bc48f0d5d42562a09094a9eb03a490254f38c62349aa78c1210dd153be92a8356a9db03341015109a2121baaa75d1090aed53a63218db690f321e489646238b12193c31154e78a7615caa72c70b26aa2592a71c60f24a153863fa88632389537e1c885c2a9bb11ac1c9842aa84f509ca5d54dba606432aa6cc85d23894e6e324939aa9af072c069414380c2050a997c6f3265d53560f89376a9a71bc441d885b238953463178e36a99f216c37254cd83d628f2992c3d703194bc69789324a99707c40d654c987b20f0c2f254c78d9a1c4aa62c1f11a85530e0e58200a983474438454519c8a18dc71954078a5e501a9adc6c526b5506e2f8941aa7a3038ca2853c9a7a24f22a20c08328814d860749360a74f111c9d34875838e21d296cc28325b14b1621f92c4a97f10d48f3472181c61c829c4c6312711026601e8098a87b070ca1e53a1887e4e829ccc29127314e960e893a4a357039c8d5519f81ca467a8cec43b2339456e21b915aa27f072489f4877850a21daa55c21929550fae21783eaa907075ca41544b8226512aa05c62f28154d7607a935ca71b17bc9c654bd8662210aa5dc52726ad496e0e8925a90bf035c42f54798baa51e2a5cc295220d4f7e32093dea7f71bdc9fd450f83ae143a86fc29321bd52de20083ff090a0d9c25654b582ee43faa59c5d1289952c634d850a8e531ca486645ff8bfe1bbc2f185e1052e0bcc1de85c1295f083c11f54ad851e09123e5c7cb000200349be54ab85de090aa54c20f0485529e40f800d074d5296978912ca94705842f454a181c25132a4fc6ad0619527607880a0a487097c921544d92725132a18c20d28614d462ab9350a9371fbc24e4cd78bea17cc66b506da14642b430c906ca7130dec9c45499978a18ec6dc54978d8e1af43618e4294ab149452a54958dba524e2c585e0a92303d415a548f9b6a0dec6c3404781d6011aa46c2110455522e2428516a913075c994416d81ba10d40b6514d8a4a4532a43c5970061456635c91590e0d)))) (q (q (ReplayFast.packedGroup 6 0x170aac8c39527e14eb628f93aca6c309fc9b052d983824b62a39c52f2b21504631894108133036c04c53ef8de25aaa674c6f119d14e3e017938ea7a30184a39413180c204c29bec6f327dd479614591e493771acc4dd518f80c2463a966c1bb2599187e379861e9d23018474845ff8d9e17fa8f4c5d123d24fda436c16127a243ec436801100064df2ac6c6b32b195b4637b852726971ad49a54f698d663da2b67c52310a55b360f496c4ad9715542c056c9862e07ea981d3030dc95b1e2f6955eac7b17ccb1e56c58a4a11f4090849d0eca4532b61c54f0b015b060f8852b0ae55afeb5f8e450c723632b5fc62f0c663642b5ec53710855aee31490df0bd5389604580910851383604680910a35379e6f38e250a6a3832b5cc14706195ade35286a702395ad62c7838d0b795ace290852d1301561629095849d5b058c0ae8eacad631aac351830a942b0cb450a45e78dba179ab29c5292c5153b605e94ecab5f56bcb298df6acef59dc6a254978b2255520b6c03f02d93786a4b8de0a1730b049b34f5dad221a12137c24b04dd3a967ae8ec121723a92b57c39b08555ab612f835299d31bdc3798ce8ad571bd437b8ccaad530e3424384acad4f190431a8ca0ad4b1a548984cfd8c8218d467e531d907614cc98e56a3839e598410156a1849218a2817d02f1b4e14a46a9502f8a4e14b46ba4fcfa0c63f3c817569fa792419479e826920615a06048968096c70cc41968b62ad3b0cb418f569b959614b45665699888e15a2b4bc5270aed5a5605b80c305595a4e1468258a827122ca09568781a25a1ab48c28d0c515a3e1468254ad1b074c0a9568ba0ee3d1c1349038ad1301642de5687817e0ab29e9c6b127a55a160e9811302a15a0e1b98494ad030d9c018567f8a663acab3ec103027d59ee14a8256ac5b0dcc1fe54f7861a0c240ec8152891b59c4a7b848ca29f02ecb16414b8296453c9989679852e0902aeed5dd0a35597eb2f8c0aacef33bc1938c82aceb1ac4a825673865a0d52b38c2c1282559be1f98422acdb092c1395543a1aa550c6cf566b8c822c22b2ac6dd08421abab24d6492ca959a6b2e86ae8c3b20cc30e5667958e2b7c1938af4a3e7595c8f98ab0accb0c34b31c1170d5d598605e80bb0695597e724824b19dd53de36f94f6acbb0b0c1628030acb31ac4aec92fe88430b1cb2c405380a61082b2dcbef17ca14d45ec5659859200c2b2bc331066e2b22b02c6b92c090a8e14482a2a8db1ae4a364f2380c63c8ab2acc95066e30cab29c53b1b955946673864f19c5593e36f848f05921aba8a7c6df229d0c8619694c10641304e196833118255936196831c946b0c9c51a564b9daa3e140b19012ac27584c534854114b529ce5398a678a6a299a3e5c0650f953096643833718495926198832d183d32de23d8cb6ac8f322c2a08c88ac8b043c08886ae98a71ae4629564383a215a2b20c1cf069558fe196939aac7b18e43734de18d7637829f2c6b127c958ee24883fe99031ae435f8c80ac731b742f1563786620d4a687c47d08f6343aa83c6b32a0d58ce36283312c6558d636184b90e0d58ce32282a128b9314e36186c518a558c6a2d8708aa6f0cc4a9b94b0ac5f1f543f2562d817e15aab15d38d1a75435623e84811b2d19e62f786430cf1201e40390d4ac531ac4a8a54878b2a521a91ac38f2469589eada8030ac4b15045e752e9871212b28e0c6c3026e52f425cd1c1097121e635c88789f4b3e942d7487f8e164ba443f52378c6248da3fec4810ff9588e0ad8318ac4318fc3188c02ac3718fcb0d56118bea0a843925535a8321a04945867e9f4b209c7d246798c7e1acc41d886b2a6a211c419867904be584286dd0db0dd5587e2f88b3aa7131acc3799388a46f1b9486dd0db246d1ff636581370a6a1ff2b0ec3e325cd1ff63fe8508a3871b0c2408541238644c2b0dc6b32705586629991acaaeb1b4c18a9574ac2f114c9bb4d6185423582718ce310c5e18d43188bf4ac2b14dc29d8dc8979b14dc5e656138a6e14ec52c56118b0e1872415c6f3042a50423c6c2730f1a20aab07c325225158362ac83f10a311ff63fe84b8ac17112c2b1551388ba544ab04c8070c35555e0178494a7134e244294d7baaae35ea1b8c3710771581e3599534ac0b44b48688708ac071c9c3dc52eb8d7a4baa2ffc58b0bfd123624690e28ff31fe42b8560185422b8aaffc48d2a61455e1f19156abfb05742b950e1902e4382afdc2a115cd57e63229380a1c314ec87054ff8a7653fa426c81d109957de19294c6a233120429a9118abeb0a8433c55f395420a8457455f1907621f438355ef8de21bcc724550f88960ffa9bfd5c726fe543aaf6c58b2bcd57ae231867eaba30844ae855e98b161702af3c3b52a79442e29987129ac307cc1ad4d499ac235223f9c7df0fe53666885912c9a9f353c32086331789353e6a78635175135266a485290a3e351a6a4cd490a4636629b2c58b26c9570e37995c2a78b11f49e255e5abca18cc31a8baeabcb35c43208be8a93352643178635178d578e35f86bb1889578629385211bed577e22383f1084557762258568abb7147c6cf55d98d721afc35d8c76abaf1624321861cabab1ac497f55d3817e158a908c0d124214bde43292f6aa47548c21455d1851a095a903c529240d573e1b383fe9b1f363c31986351775) (ReplayFast.packedGroup 6 0x23c04680971e7e3c741f3819112ad2286045808f11422604489809713663c9c0f4896aa12b11a484a53dd8122022c2348426935b26b44f289bf8a5e14c4295897f261e265a4d6c52b0a4a4f7498789ac91c723b493f88e2937b1b4404789bf24fe3c7c4dc85f113793dcea008f72ad670e6c71249858da226242fa8984ad3f1bd437b8948a7bf4f7c4c1851f13014f7e291852913594f569ea86d09ec73d8c9ef8a98a1b3030405b81fa93c71b444b785f512ed2746368894f0bea256a4c9d6b31326148c4bf48e98da2278c2fa89d08c3f49fc36886b111aa23b447a88bb1162092c474950d118a0f9c86c85230cd6187a9d7c8e3275e1b42b04c9e5004a00640965383af4e257a8aec4690cfd44de1f386332c12141a84ac09101160e442124f2b8a4e024404584271c4a113c1bb91369d9b0decb6847878d4e1aac2f0461d84de092c30e87868bf700d42fd974910621cda74bc63b2705240e8d890c491a3404c0b08fbc916f057c7c246d191f6457445d86d1116e230c06180c1064e0d14468890305b63caa481c0c1016e5b22468c0c301820d1446188b7064e02dc156908511611b462f694690dde1b44bd180c1018a15ac061834d118622dc48188bb11aa2344193909493bb14ac37b81f12b8125864b0824b13b93a561c88e249367252412589b29d273a547668e9304be3a5a766c26104ca3b32a6ac52b29a94216045808f2d3d41c6196808f054241c484289bf0a6e26cabd3c24b12495e9677685a91df15e8e048808d0d4a146a8aec6d322b95e868d183a8a2bb17b48ae4ed19246275c125895a9d97030c06083449d2b3a5476582691da15e7e36a9446af3b030c060834aaf3711a41c8860b2f3310ac2e291a924a142f61cd90bd26555e5e37986330a6220eaad9c6d52b655e56295852f19555e4e01684911eb7146c7ad85149a0b14ac68257918a4a14bc654578f8a4a14ac65f4df98a5637e2bc6c52b0a4a347293fc08f012249fa6f9c52b0a4a37cabc5c6f30c5e5752bc4c55724b158c619696312ce55e1e295883aaf0b29e42298a50af07040c0e3813eaf031444878414182060502913d2272dd554fe8e6953e904320842d6577fa44e01da3e0c7c70f815df621890eb2dd55dee0e2967caef3038c8f551278422449abbbc32d10e520ae318882aa6071afc98157758aba1c3abb9c5ef1b6936ce6d585f11b65584e239868694e7584c5398a7aaee31b74188576f876a54aabb5d76b0cfd5db630495672ed75d2c3405769a95a1a029a9c31526a55d9e0ee8562aecb1bdc87257638c0e51a2bb0c297287d5d7e1a18152aebb0dcc2868404a913146ca448514a7d74fac1a95345a68a533abadc04f014517fe2ff9128aeb31b5c2af8712aeaf112c96757558daa178aba9c4ed07453ac602f8eb0aea32e9c5cf939b17453ac603080651d615d2eab7928b2251443635e8535221912e636184b922614a261b083ed25120e029a7c051269d3f6619b82bb06393c7e2c986288edf5d2c7ec8f1e844b1dcc3b78224ae9f04340888516ae9b11b4211574b83523c7a8f7d0910b9e411a69ec5cf050e47ba648cd3d19220cdc61754b3887e52caba4c0d700e95d1e0dd80e70e9146fe8628327237d516ea2d9404ae8b1ad4297883aae873be47778efb087e08241af91e89e3f3ca40d08f1e9fb3069c7ec5741ae7e2d2c5ae85ef16a55cfeb9f8b490be62d12b9fc5f10bea2d42b9ec8e911e95cee122824105f24552b9cc107027d5cde10e8254ae6b112c2889444ae67112ca225731843a445a7cdc1bb1f355cbe1b184370751573e22195ceae5b0f8c28a572b85760c7a7adc1d7032d3ab60ed81569d473d6c7568ea2ae5329446ae8137187547f677b8ee71dd23bbc8fe8ef0ae4f09e41555725842e0a4c11f568d82265a32b91c0f304055c86224836d077151262e694490ef620c42fb571fa5c20ea4b8ec00d002645bab8dc63b0c6a1962b8cd6fb0a36145c2e083672a1d5c5e220865eae2b0fdc28d57138a9e145a0b7c16f2e23042c0aa570f83b2055ab86c52f2ba947c607091f100e94d1e29a9346ae1721648665709885e1162b83c52f2e0b04842515703862a5c0636986eea9c311eca70849cadff1acc9de86910d1e54cab7ec6b90de25752b7dc6a90a2e146c1ba950eaab71fdc3f787bd102e0d6caad8576adf31b5c38785572def112c1fe43498c9217cc1a456f58b26178ab79c525107557de358853129a5541635885312a09449e02c968082970c4c0a54707902e21f42b886690e0d142689385088fe720ec9f487b50a6657dc1aa44158a5a10543f99466adab5b5498954a184f65282b78ce330c7a3632901c05f24055bbe1b6910126e6164c1dc56ed811e0a4c06956eb886e0d8c1d3421f84b2095410f8626a4e3071c9384f5b82c605847ad56e98b1a18a2885c32522155b9e3998072a23f1b0c88f870a9f8b516cb394fa78a5220ea76dcfc51f4e3b6ab72d0990ba24242ad3c3e30c4d254e37b86f312a5475e0c891d682130424081849c915f22bc29d889e92870e5499e422f926214ec4a14215842a51c2116c5272b4d04c6117822d02615b8e31f8fa4adc3057c0ae8ec8adbf01ac03486ab0d460c32b6ececf0ba23b5a38cc0390e3249f29b6d36d00e95b6e9e086e4adb30aec19382e8adaf14b4a3356d590b61fbca3356d3a17a)) (q (ReplayFast.packedGroup 6 0x6d42698eeb249205d408981571dd207049068ef689a706dc0de81bb1dd23c0477b91970996134c4e497611ddd27268cb84d124da3bc477d968502f23a34257815b1e0a27249d080072591272621f820d23d1270e93d8eea925327048c083cd00363bec4948150938305e477a49bf812a19a43358eff1de60a4443749bd8ba20d7c21f83ae9373034c38784470d092586379896093670274215499d941a264e3208a48931b18fc31e8bba931318f4503476f8ede3d9a4c3cc9119ca0c9c63b498398e234dc1938cde898b13146168337191d1316198832d1831120e6488331090512f626284bd0d5d26064be8b6516fa0cdc5d3497d96c62dec1938b9092ef1324267915492e323b451a8a4491db23b4510496dac9259da4b5cc2b066e32324b3c96704ca097c78749679e1609847d749638866481226ac4d50d5d258637a86f71989256e9c38f9292a325447ca840d1dfd254620784091df9252e4a5902d04fa40c24a5c279050640d24a4c0e323fe248a4a3c409251124f6017821b2aaa0e8a49bc35f26c524cea478e2e925b154c387492b81ae4762494c2e110ed248e2049708923b0a2439f491788824622489c52b262d242e36796f4802300441d34909a95a2416b928f1e91db285450b48cb91aa232a474c32d0662305a46ac1eb03d22ba2465c9f703e227b2461c28f0559229e31f90e49137312c65a83271a19224665e8c55064e346a3efc1e92a6d1b46b48868089070cb460d43e5a7865dacab7867f0a6615e4172434b8a5e14c46a64095812a030c05b85ed055a1a02139c4832b3509be35890e483631ef48e94095a75e09cc93f81b1080e02520d8d27f0362261ca86834a836306c44c4950d114d06c613981b10da222441f285f324fe4eec37a86b1018602dc2f682b30fbe0a844358855117646c43c5824b04de4314111889711d224b244bc3910b8922462818e9513250f9636885f307ca24723efc9632a1a25c21f2d50d15310d2e36889d70be6274a0d8d6b324fe09cc04ac5030362056c06180c1016e024404688ed05660d1417588cb11760ca404a8a99120a0f9c19381911fe10ca6448890a812b0244047824b012a262449e83e7064e41ba139c27313ca2352139c0b701860ab44dc8f6306524fec36889bf07ca0d2c1398091011a244c4848f6d1252146419693e2869725ac4b389631eda25f435c93e484e70ca41f289bf13723d8c9fd86d10d62030c0608091011a17b441d885510fa1f7c9e182731eda0d2c28c85331136025c44b896110e624ac19689512a9a1a0a44bc08b011e3cf479c8351112d226e4a397771319225e045808f1e4e496c34342739372260404b827290730c4c996427392920ca49fd89bf0da21ac442a878b10d646c40d8808b011e225c4d990c504e624cc111889a87cb0f941118329137e26e47b193fb0da21ac443591b10362022c04788b1107225b44de894b0496431449b889b86263f3a41cc9b9065226fc7b186d10bda20e40f888c290734fec44d43e593720ca44df93fb1ec61b44358883b102e17b41f2890b122e07c4aac857687cb26e419489bf27f63d8c36886b110aa1e2c2f6883907ca226eaac86b126ed225e93f88969073260c4de894b012e59b21f2c1f112c6226caae4329937223540d8815b0da21ac406180c1016e20e493f82b311da0d141758923119622ec46188b1012b092c048808b0102023c04682a1012a4f2c83240958496419c7f38fb71e7241941f281bf020e02541948327231d248e4ce898912ee256c49e89d7124614b44c2c2bb064e44f2476c0b701860acc93f81b10116023c18988e913123b4449180971e7523a60d88313011e230c46588b1054222ec1259062919749fc47648399196261429689d10dee229c7b986d10d62278c41d881711d220e42968091011a146428d853308f215c49df845306f62722474c8a71ee61b443588091011a3db447485190d720cb4b0c49b98122022c04693dd11aa146c23c85190a663a544658f2b27c220e641c86d0936b1af49f249b18a52585a4abc6f70de6255a41cc9c10bea26e230fc4530aed06c60d889c310721b442f68f3f2c12187c4da85f3134a26c279fc9c31176167c86c88e2836322ec86c81b11386167c4714f2f84963c6615091be91c722c489588e28c3f270c41c82230c3d06c608f86f5138649fc41c86d10d62009400c8525032204b49dd88710ece06c4b5988b1012e23124e1c839275d266623e894f824212724a2ced11ec9232e368899d0bea2662453d73d0da120e686c88392c12229c4a2888d11761b4486c81e9129e2794465494fac12279437180c30182022c04681211ec20c6c790834b1eda4f1c2804945a1b220e4b048f64923f432c89190c4914f3d9444dc945113649fc4b9824b1215226e4a2808f113622c478f824b12e522464b9896b12c622844a24839935a4f74448889727f61b443588f6310aa20e445888c5114e26bc4a788a11385229e46a88ed1e0e22ea450c24b1e39226e368896f0be225c244bc08f1e3e4f52448d27f27ba436445090d90122023444b8a99123e224448483e703223f7c0f4890a912f4364048808b11363cfc04b88a7112e255c1f38f2f03d22512453d0d9011602340c8824b1e32229c0f489729e7f251c12589869137023c0468f1d128e226c0c88fd703d2258a78ec0910116) (q (ReplayFast.packedGroup 6 0x245c77d942d09a9245e2e5977f075904fe0e781dd1dd6245c7804015842e083c14b8597002a3bec2ed83c11e061704bd282ad1ecd005600e8f391dd6460410b8ef11e0a0a14043823b041e0a5c2cb802b004e171c1d2843f002a0eb409f8ee703b251f4a4785d907ba455477f84bb01ce3c040de92c4827f1f3487d815b1e723bac14b81b91d2204fc07280e726e23bcc77f81d5242e118c95c4015805612bca478ee7002a12cc0ee8f00804718a4bae40159dda3b9c2598f01040e009c011801d01a6111c2258eff1dfa005474681399a1a460200ac36300ca00e490487210f9204e400a548f83b20562648d4491dee47fc6488ef0a8930a2c78253e582b601e29f1c15b027a06e40c48eea9187071414145bb81ea230a182d47908620a3c07183050a1f3cfc019803900763bb477c820f0b750c16032872d0e621f1c1d485c7276e09041228ef104320bfc18286af1dee0a0c0e481c11e02143c77453e1847e00ac0aa53dd81f248b21e6c3cd1e054f561b183a8a7973bb4bd29448a78f0f2c77d4f3987be3c0c1ed8eff07963ce477d53af8b9a3c129b4c5c7262e3bfc1498ef1051e3bcc782806104ee4eac14188132346418c32e866b1e06176c9aec3ad1df5418e06880cd0e061c148318f00a62f0a4c7788087051e3bcc782806104ee034406680e9086a19b43a487410f621d7432c865d0c321c0c3828efd1e0215ac28185111dd24dc418d8194801f071403082e320be46948d991b5001e08e282fc0090016417a964c2971da23bba962c4af0b8e0ed477d806523ed4a9692d8eeaa51309dc14782911dde3bdc10682e3250708e43a8943aa4f719b4a7a42a388760a8a936c1b90376490677382ff1ded483608a9662a3d303f44f18efea3cf03d474680f91dd603f477f80bd23ce3bbc90691e90481483607c8eeb01ea3a340b081b9010e017c06a80710e5a207c8ffc2851e0947a6217843108663bf477d8f0112ee5c828f3c0870502278c8c451dd82b605848ecc1511dcd3e4e25784b31f2545de2688f00a2df10cc8ee514b87863bfa51ac461146a10d477f4a3584fe15b42308eff0cda116c51a8658a257146c2b5512387be3c0a86cc06701ea034a837c1bb04fa207a833c1971dd10a0e0438283234905d60ba8ef4a0cb05f477a50638af215a2816d17700f13fc677a82f71ddd3f7e1b493689faf01ac03880731dda00cc107803b00620da477c4fcf838a3ebe77a82f71dcd3e560ed815285533bcc074827f0cda4edc154825f1de13e4e0ac8ee69ee7083c10b83cd1e06086c1e085c12f4a3d9c1e3867f26b93d9e7788eed1de6097c5514f6586be3be27b0c18724813cfe07180749e573cac1d44f3987ae3be41af81871e0a079c3348ef322063ce279ec25f05513cee17b8ef48f2f1e5c4334f398b965e949b18f2baafe17da793d4af1dd93c3e35686a50b8e172c1b88efa9dcb05241854c91ae4a15161798ef4866b021c77242ab9de24d7c77441858556039477581851de90aae1ee8f030cd60a2421f85d11a9a20f432e879301ee019c14c971f055606d419a8ef70a8a3c04223937519213c2e1ee8efe9da3079c7818cc507be3a326a6c5d1087e468c8da83a91a37004c9fb4d0d83163bd2662c0e9197b0a24a594c919de63bc414083db1d1a0384a59441b8836573a63bc51122012eee05385cd1d7a1dec3d888310c26186477e8bbb2201151613d85cd1062184c61582330ef61fac3e8866b0882096432e853f0a8a116c1d68eff078e3bea615c207041a59ec7784831864a19ac2e6827b2502195c22087031e020774615820d1de20a54418823718970b841a64c2b8cd6173413d823310631dec41888790bf1096633585cd04f6305c043800b1de208cc14a877b04b21ec43098658982f09ec8b7946b041a3bb4a5c8ef0923b17344eb891c977706d40598a21089e2eec1768eeb036e06f460b4bbb889201b433585cd04f64dd47788ebd0ef6460c3d8872d0cb2184ca9c841b1df24b4c1e38e8c944302cc77f81e71df62eec6158a211ded30ae0e481c1182f3c042888ee897770db4224866b21ce1014203861308b24a0451ac8130fd1288677f81e71df60db403685cd016606d404a827b14423ba40db81bf03863bac7738f0109a21434b90817702a6055c00d82e12caa08dc2c9877b2df61fac20391e69443144478081c71dce2856089930893c710d478249d78002002c95249d3811210bc39f49d180f23a324e4c7030ad120b694182328f2f0d7c77c81e707aa3c0a0f3c79726c21e5c2e5827f0cda03a421880651c9e394415481e707521f3c8d1882f10261f9c2fb85f9258a1974b8d91e708b614a4ac6886b10fa20cc97991a5066a14fc8a541e78cda09fc07487970552172c2188065001a079c1d687cf234620bc40987e7234a17e432e971b23ce116c19a853f0a5221ca0f3c00d0cda09fc07487970552172c21880651c9e079c3f3883d234a479c22d865d2e3614a429e86c3066a46b20f3c35f1df2004c003800d0cda09fc07487970552172c21880651c9e394439891b5105a01d411985f71d1a3bbc2cf863f009a1d14776825f1de2445430992c50f621f4c3a487e323ce116c29481e70a7a4fa23cbc5cb04fe19b407484310f261e3c3cb91a30fa61fac9b183ad258a19748f3845b06ba0d8c29d8613080e3bf4a878f0089a7) (ReplayFast.packedGroup 6 0x10c477c8139002a3ce407c8e8d242e15ec77785d12596056c101476982ee46ba09fc5d1276e3bba026d173286100560268eff027200542198f010ed204fc74647698ed24f1a0dac3bf1df100560268eff002a04e607180e7027100563b48efb002a0f2c74640158ed23bec00a8eef036a0f2478187a91e091da60268eff002a3bbc0da84310ed23b9c0ec81d3039a3bdc7748eeb050e0214073891d1d1a51342e78f0307aa3be401d920292ef01cc00383a8923b013477f84310ed23b9c0e98ee9010a06d400a8eef00c6073477580e703b23bdc14391a5234625da3b4c04d1dfe10c400a8eef00c606d43b48eeb01ce24742598f0103ba075c77b8ee926e20a1c1718085234a463c8d181611d1a25de1ef83d71e06497c77c491d809a3bfc3b48eeb01ce10c400a8eef00c606d44bb8ef703aa3ba4042891d23ee005477789c185123c1248ec04d1dfe1da4775843101ce21b47468015123a3bba4bbc04d1dfe1da4775843101ce21b474680151dde0a1c007891d8b9e448a3b4c04d1dfe10c400a8eef1e72072c0e881cf1d1a3ba47808ef701c612cc43d404d809a0f6c746404d809a050e1ec8f02809b00547778143009a037c77581cd1dce074478081cf1dee3a4417185cf096634f400991a0809b050c00a8eef036a0f0c77d85cf2e3e0a1c77b891d0ed2013248ec1cf03b23bac0b08ee68f530a2448e4143815604fc780843d1d2104fe00a8eef036a076c0ee81d11dce3bdca518eea81c3039407081399dd63ce4746404d836a07640ea81dd1dce4dc490a8f00802b00540268e8d1e7604e2026c04d027e3c12026c04d002a073477580df00be076c78081d91dee06d4039873102865c94778828308823c120a1cf3b0029013600a80cd018e030401c803b1dda3be41078241047e1b7417e814d1fbd005600a83df1e0a02ec78187a91df6172c02681428f533c0c09c8f051dce01840668f73048216ec36e85dd1de619ac77a8f0504fe3ce477580e505c206d417982ef1dee1abc1a8919f0f1e1ea496f833d1dfa1c14780850d078e439c1e0842a828704e41708f391dd63c1477385bb1de603940a187938a8a3bda0efc5db048100567828ee71d1a04fc00a81de8ed343ec3998078809b3c0c0ad91810b76012c0268ef31df25e941ed835f1dfe19d42188f2a84cf10cc90141f7887a34320efceeb039e3bdc0e88f0103963ba406681f7048208fc2e382e11e0a4614220828b0ea64a5c40980e103bd07de77581cf1dee072c7748e4f1ca2083c10b8eed1de20c6c4f581f715a614ac0d987690e02099c54a40159e0a3a340b080df036a3c3c00a87930002000c01c918f1dda09fc1428ef327223bc23c9c161002a037c0da879300e600248bc4793827e017c0da80df002a486c8c38ee90516075477b41398176033411f801d027117664e09180827f176409f8eea8bb325dc781815b019a05847738ef50f263bbc17b824527c208fc2ec84bf22a91e4e78789771e06058477383c91df6037c0da805f03b23bdc14581d31dd202148d291a30f260f547b283a88f271744876413f9e1e25dc78180cd039a072c0e881cf1dce3ba47808ef7027e3bbc8c480e101c61e4c779518990f612cc876c3c91df525de77a8f0f0bda056c06689771dde04fc77382f7047e09149f0821b098e54f2787c43f086a452c77d49778b9a0a240da89771dce073477580df123925de14481b502c23bac0e581d1039e3ba47808ef7010a0b8c11b91910ef603843d881dfa3ca3bca09fc1611dd6074478084411dea0184066897701c2038c7798eff23c23c0c09f81df107a468c6868e9187863bea686c4b3075925de0e78ef70516074478087050882072c7748085036a033405a87490f5a1ec40ef8f0312ee19742e38245276e0b8496c8ef092ef033433090ed1de619b41ec8efe83bf073c77b828b03a23c0438284410176033409f865d0cc219ac15a8ef2827f033c06685c70b960904a55973b1df6086c25e8f0e802b0b8405d80cd047e5c94122820f1de23bb4043828503be04fc00a8e8c83bf0b84b928ef1050a021c066823f041e3bb400e824501763bd40ef818b2301077e74681df23123c0c21f85db1df51e4e8f08efe828706d4145843f028612cc78081d71dd24dc4042918e82873a440a180870b63003477883af0b8e4eda0efcf051d1a037c77b81b5019a16c40ef8ee903ae3c043828d0d1de619ac4bb919f05c21e4ca57873100e23bb2686ce8d01be077c77481d70b623c042208d0d05c2457c776918922d75c940438ef09a1b3bdc78087050882037c0da919b102647942e38715276624048c48eec92ef037c1a8916b0679077e2d881b51d1a02140ef8efb0b9610fc38f41df83c204bc0c781df010a16c40678e8d1a1a00bc10d820f042e25dc77683b90bbe46248aa843b00463bf2686c1070b6203347469297086a3bfc68681b5019a3a34a5782e1276a0eec77c5297820e02140da80cd0e8516c606780bb019a031c74680a9050a0a2c13f8ef11dee3bcc10b85b103b207547758ee71dd205849c88d0d9dda00e490d8bbb85c208fa4e9c06d012a034c9ba829705223bc47778ef3010e08349d780e11776513a48bc289085a113422284490cba3c0477f8efd01c6274c29f845a89ab00ac04a81d9052e086c10c820f05fe4a5c776948f02a210b401c84af02b6))))) (q (q (q (ReplayFast.packedGroup 6 0x9400a916f1dde0f7406980d51e0a0d3c77e84d31df60fbc77580fb27ba3bcc0bc81c31e0213441dc8a210bae3c0a0bcc025004200541ee80d307de3bac1768f0527ba3bcc21a80d502f23bdc8b78eef02263ba4042851d182d0fbe2698efb069e3bf47828025004200541ee80d301aa45bc28e83ef088210d4728919b23123c0477f8ef30b26184c26883c5146a5d54a898473274d0fbe0898ee9036e14747828025004200541ee80d301aa45bc7778063010a43b4015874710260fbc19a854a8a3b134c77d834f1dfa171c263972087df044c77481b7010a43b40128021002a0f7406980d522de3bbc03187490fd6134c77d834f1dfa3c1408a870307de171c2e686492e423c0c88283c51e0246ac77f43efa2de3bbc0898ee9010a43b40128021002a0f7406980d502f20fbc77b44d39e0a0094010801507ba034c06a916f1dde044c77490ed0ba210fc28e8eeb036e5c7a1a7cf05004a008400a83dd01a603548b78eef00c6044c774808521da00ac21d834f0e06134c77d85d10a3a3bac0db8747066a204c2a5cef1273a197a28ec0d51e7252cc74644d3869e1c0c782843b002a0f740bc8ef722de3bbc08b811521da00b426983b90b8e1b5435785930ba63c0c4df865d107a46d4615823289a70d3c3818f0508760094010801507ba034c06a916f1dde018c0898ee9010a045487684af220a3c040e18505016a20442a5434f802a05e477b84d3029e0d3a269c51d1df63c1421d83e3004a008400a83dd01a603540bc8ef722de3bbc0898ee9022e43b401683b90b8e134c8958f008a3b3c148b78eef0ba20094010801507ba034c06a916f1dde044c77490ed086e5c7c0db8eeb1e72513474644d3810a070c1f7cc4b23210f768b78eef07ba134c77881131dd2045c3b48efb089a1124780851d1dfa3c140e185050c320fbc5984769a2de3bbc1ee84d31de23c14106842d02263ba487693f70ba21dec19a87d103861e0c780836308963bf21eed16f0226045c00a81391dfe111c221851d07ba3a3406f87691dd50f7677481391dfe110c77e84471e0214142228f050eda0f742f2476d9dde04e477f84451df6174459744d382f23bdc3b68ef505ea134a3b6c42d22de3bbc03181131dd202148768747234a45cc8d18f050eda112477d85d11a361e0a3ecd17b0cb11e0e21683a88edb044c774916f1dde00ac12b83ef9dfa3c14216808521da018c3a487db234a468c30983ef0a0a3c042268efb0ba24f521f7c42d07de0d8c1b08efb03df0ef477c417982263ba40e0916f1dde43b4010802500560054782817901aa04e40698eff088a111c2218efb1e023bf42e887050a0a07bc41f87d92e2e456c30982571de107be09c8eff088e3c042218efd0a0a02ac40885470ada07bca5a8eea82f33c140898ee9038245bc7778063010a43b43b6919b234a468c0bc84af098e4e8477d417982263ba404290ed038245bc777806323361d243ed8747102605e478087830ba2173477d8f032e420f1477e83bf1dfe14141f58ef88f071c1487697170c261e0a0bcd19b005a4a7477d8ef522de3bbc2e8806302263ba404290ed0382469439891a323423ab40ad817912ee3a328d0d16f1dde17440898ee9010a43b40e082e12321466e08a8113088210fc21d8f011df63bf488297208edb3c148b78eef00c6044c0108025002a171c8cd86db0daa1b740ab87830eda10b422084351e023bfc23085688edb184c2e38f051dd2070404290ed0e8e02d4409875f0eda197c3828f012eae056c0e081010042009400a80d30ad615a4281856d03f20654775832d03e91e0e0898ee9038245bc777806321da00ac3c1519b8b8e3c140898ee9038245bc7778063022e0454876802b0d5e164c3c1c2571de2083418d878304a2186477e8335231300b40108025002a10b421a83ff2a263bfa3c1c08521da04043c191a70ebe1d040ca843f0876140c77d91011df945be79d916e8bbf17742ef86aea1db43b4782518580560902876d0ed04ee00ac11f828b1dee1514876516f805608fa891c8751dcd43b677782871dee0a04778802b222d439e3878f738d46189a26ac53305ea09dca3d956f063112f60e484d305ea3bda10cc4d50432086c25e44d5805e0ee4b9080bf089a3bf478280891ee63bbc1e482171de20a141078eed1e0204e478183cb1d1a00e413381c703923b9c26a8ef69ee702242268f010272081c031828907923c0c33489171d1a3ce47758f65837a45ba48bc5cd051208cc3bd87eb0f62245a163c2c72b5656d2795c289096617449414e51886a10fc21d8eff1df63bf4048886e9c9f04040cb937080130714030813902c23944795872d0e621d2c09e80091c9d3cae09c80729ca3071403081390002000c09e91951c9f3c1469ec435051646924e1cef7038a3b9c0dd89c2827f171c09f491d9df624742e59122923b3bec1af84310752468c3f391ab0cd2448a182cef91df60d7c2188065012204e400a844b1e0a2474775830500ce03d486c9217243a0a447778ef11dee17440dd97a105050c16048844b1e0a24747758efb1df2113c00a8e8d07c20c142e385d11dde4ecc147921728f23bb402d93b7295a0904778802b23ce008ca3f8ee6860b0d7c218806502724b2c1d4815b02c21f4477a8ee709860c14756968d1dde0bd477482891dee0214ba3491d9df6) (ReplayFast.packedGroup 6 0x3bcc77880e1066902d60da83e901560b840bc8ee700c200ac2ed91cb2e4a08fc7828f031de63bc414b866b01c23bdc0e280b527560c9c3ca97268a9705e47738021004a00542a543e987d2452a2a5d28b01fa3bdc90b82e31ddd0fa6016854b07720fa42ecc4c11e01175e3368f048ba700ec09c894908b23bf4203943287d304e40bc8ee7038e10cc05582e10ba63bbc1f48f048ba700ac121454b81560b840bc8ee700560344216844d088a091c7808eff1e0a3bbc0e3813907d30f2c74687a905470f2478140ab82f23b9c03090ed015610b42268449088a3c0477e8eff1e0a071c04481390e921fac1de83c91df23c0c334892284b346bc77540ab84b243ec39983cb1d1a02ac77782a31de60ef49698ef8869f038403c42a3802a0a8c147834e81570f2c746825921f61ccc3a9917321da14741f48ef301560a8a1f4d0ed07d201d228ed2d107d30014118425982f23b9c00a83e91dee147405380b3038e06e47808eeb1e723a3412c8eef0982152c77f82ed1e0a0f144e98f028a970a8c77990ed005a00541dc85c7046e3c143bd866d0fd61ec422d865d0ada272212cc29704b114761f48ef702f23b9c8768101005a00840128145027a12bc1e583b91d1a171c0b083bd07860f247758ef51df23bfc7819399007604e44f18ef3067619d4777920305e61a0c49d43e982f23b9c87681c507963a341de83c307923be477f8f0313c600ec09c82a31de619d4901868311e50cee4eb9190854705e4773806121da0404016833b051e0a441468eef1dee3bc40e280870546469409c914a87bb1d44a18433b82f23b9c87681010042009400a80d321b2035407c8e8d1dd605840dc813d231e43ec00096e684b305e4773802b038e06e40df8f011dd63ba487e81190bbe090205ac08702f23b9c8768101004a00540e282591de60cec777828f016a485c86c80f91d1a3bac0b0833f231e0d3e7288f04867f0a3c0158bba816b0964779833b1dde0a3c0bc8ee7038a021c03090ed005610b42268449016a1d1c7808efd1e0a1eb4409861924021c14170865f0b8e091a19dc1791dce0714043806121da0b8c19d842d089a02d47808f050f5a480219dc1791dce0b8c10681c5010e01848768101005a0a8c3c087ab234a09441f4833e84b305e477381c5010e01848768101005a0d3c77e82591dde0b8c1ee82a30f56469419d842f08723bac77f84d3a4b63c021eec42d089a4eac78084d31e09096612c8ee9023604640bc8ee7038a018401585df07ba0344216844d048e4eac7808f0505c2134e3d7920087bb096477481190236177c1a78efd010e0f741f7c43b1e090d3e12c8ee902360464043802d005611241a78eef0bbe0ee41ee84af078e05e477381c521da040442b874d0ea643ec8d387af0e660cfc19d8eeb1e723a341f48251000a01d21f4c6531e090d3e22482591dd205e477381c5010e01848768101005a083417182a30f021eac8d28251067e184c63b92211e021ddc2a190fb10ad0a8e8ca91b5028a499ca18425982f23b9c0e28325049204040c78259032a140c1f7834f05463bf4880861323f90a8e08081791dce071412c819521da021c28183ef069e3bbc171820d005a0a8c1dc84af236650ec1f491508547171c1518f0487df11342248f010a0a3bf21a7c08721da05e477381c500c209240c7834f2756204c78283dd0b8e17742ed93731e063bf433586190cb10f760bc8ee7038a43b4080802d00560ee425783cda3660f1e1708242869f10b4782844108763c0477e96ef26e61aac882425982f23b9c0e2808700c243b43af80b5036b3c1421a914a82f33c140bc81b51de60a341478ef11dde09643b9834f0b8e3af21a7c2590ee605e40da8ef3051e3bbc1468ef1041a0d3c9fb8efa869f05e40da8ef3051e3bbc03183dd02263ba404290ed04b2466c3a081391dfe0a4477b828d1de20c6c08a80d1005a0ee488292e3078a3c0478187050b9a339212cc1131dd205e40da8ef305223bdc1468ef106360a3c777820d07ba03448768101005a469c3ae8251032a184c30c8503080a3bf20dac17901a2045c08a802d005606d477782591df6177c1dc814f048509660da8eef01c20964746843f1dea044c77483dd010a43b401582f70486171c38f425982f202f400d85d8836b03841ee817902263ba404290ed04b23c0422081b51d1a0d3c77d83c70b9a0f321e3c34f1df63ce4775806301c21d1c3ca83351de20a5477b919f0cd60f321a7c0e10ba251ac7768ed1030a3bfa0dac3dd00c6044c774808521da46948d1874722e600540da8efb0ba24fdc8c88013000a0b841d79187095e056c0ab41b587ba044c774808521da480c3d4803b036a3c0a12cc01b0056096421a843f23363bfc77d85c707760f1c1e28ef91d1a3c0c33592d327961cd4417920f0bed096603180e107ba05e40898ee9010a045c08a90ed005a1d1c3ca917304b23bdc1a78e8d1e723bac8cf866b0cda3c2c781434f87ba018c0898ee9010a43b48d2817901a200b41a78d4d1df50d3e26883b90b8e1cfa12cc0e101a202f400a829504b23bc4781820d12524fdc746834f1df50f760bc80d1017a044c7748117022a43b401680a70166070c0db81c11e023bac77b8f39052e3c147468eef069e52cc77d434f802a274c2688f030bae0ee20bcc1131dd2045c08a802d0042)) (q (ReplayFast.packedGroup 6 0x46948da8f0501563bec87685d1046d046e0528f0102f23b9c03090ed002a046c0688293052e0a3c7788ef71de63c1404381c501c21d243ed83af03ea3bac18084af0af6158a180c3010b8e05e4773806102360a3c77980e121da0a4c7788087052e3bdc0e291a5234602ac9ae41f582360c040528f0105263bc4782808721da0a3c77980e102f23b9c03082971dee07143a487db075e207c3b587470f5e034400a835103ea4b149b44301814a3c0408d82931de23c1404390ed051e3bcc07081791dce018414b8ef7038a1d243ed83af103e1dac3a387af01a20404015801506023bac1a883cd03eb071425785630ad615b438181f5026e0cf21d7c1b51dd202ac77d85030a22456c77e430182360a4c778808721da0a3c77980e102f23b9c03082971dee07143a487db1e0a03440528f01036a3ba40558efb060212bc2bd83c721e23bf4281915a8603046c1478ef301c205e477382971dee07141498ef1010e43b4080802b0799046e08d80ab1df605e47738101005646142e383ad0f9a43ec11f82e110ae1e4a08dc301014a3c040da8ee901563bec0bc8ee721da00ac25783af026a3c1408d8e8d02c23bac2bd83c71dfa16c439043af86020ebc7468f05023706d4774811b01563bec016801b00420094015823f048259542ea8f030b76079c77943af82f23b9c2578301014a3c0408c90ed020200ac1d78743038a3bdc01583e8878f112cbc043af814a3c040da8ee9005a005404480011dfa01cc225851107fa1cdc2b184070fd60cfe2b68456860302947808119036a3ba40bc8ee721da040401080250056005477f8739088e3bac06981b901ee3a340b08301095e15e42b185111dfa02243a1430181563bec87687ca82330084012801501aa04e406984471dfd029601580a51dde0cfc14b8bbb014a3bbc19f829702f23b9c0e380ab1df612cc0da8ee9023604648768101005649c43aa87d1078e46cc0438089001a3bc477e83af0b8e4454123862506021aba1e3c02b078d0cfe0528eef00563bdc19f83dd01c23bcc14783c7878e16c62e3824087bb3bdc1ee80ab1df604040bc8ee7067e49c43aa87d1232a029477781c7096606d4774811900c243b401591b30506003477883af0526171c1238f0506164cc436c870513550f760558efb020205e4773833f24e21d543e89195014a3bbc0e384b300c243b41ee91b3050616c21eec1b51dd2046c0708ef3051e5cec2e383c6867f0294777833f1de6038417081791dce071c0558efb096614cc0da8ee9023600ac121823f202e4da2052c1791dce0f7417180a51ded0f762ee8ef301563bec78285d107ba05e477381c7096643b408083c720be46ca052c0a51dd6177477980ab1df63c142e883dd0a6606d477481791dce43b40808021004a00541708ef526be0d34778956f010e1d4406a813901be034c77f8e8d08c652423a8c1c70966588c8c940a58bba3bcc0558efb1e0a17441ee81791dce071c25990ed002a1d44052905f001e0b843b647518bba3bcc0558efb1e0a17441ee81791dce00543af8751078d0f760558efb02f23b9c080828d05223bc477b82e307ba49c23afc0ab1df6177477981791dce071c25990ed0202005495891928ea30b843c045dd81c205e477381c701563bec25990ed047217447824239a5c25c741d741b59e0a06d477781791dce06fc0558efb21da174421f87510ebe3bcc070823905c6177477b475f8ea203440558efb036a3bbc2e881791dce06fc0808015051a0a447788ef7041a4a2418d82e31e5612bc43b82391e021dcc09c875d1dfe51840ca475181563bec0da8eef0ba205e477380150ea21d7c1e3878185c61db61a28ef68ebf05e477381b51dde08e41718ef70ea2194a11cc0ab1df610fc0bc8ee7037e43b404280610e921f443a39173036a3bbc2e882388ea302ac77d843f036a3bbc2e881791dce06fc042806121da0b841e383038e8e1d248b987d104730c0c11c43c781563bec0bc8ee702020084012801501aa04e40698eff088e110c78088751df906d601581b5078e0384a3b8ef2878f06d43a8802b0eda0a4c14b828f1de23bdc77983c70ebd1db60da91848ed315e42b1475181563bec3a7c43f1e0906d601581b5052e0fa62a2823e836b06d478183e90272038477f8ef3051e47821f4c5c71dee06d478185d507d202ac77d8f05087e05e477381bf010a018487681010042009400a87470e9246cc3d787d1095e12cc78087510ed23bcc3a783df1dfe3a349048efd07aa0c123b4c1791dce171c77b81b51e063c142ea83e900c202ac77d843f037e43b404287470f5e04048d984af0ea200ac3af82551de11d7e0558efb02f23b9c04281bf020243b48d984b31e02463c0ad806106364b3491c8eea8ea306fc14993171de23bfc83192d887d302ac77d8f05087e05e477381bf010a01848768101005a00ac00a82e1067e3bcc070823f2e4a1d043a3874901a23bc43ae88130fa20c6c0ca85030c52101477e83630c3250f41d7865f1e0212bc95b41b5831e02ac0bc85ed2d6e1e1c2f086a9023902d62228efe81570f2c74683e90b8e02ac17081791dce43b405a8eef05c63bdc0da80a7037e04cc774935f1de2083481682328e7f1cb403c41b582f23b9c05580b51dde0b8c77b81b507d2171c17090ed002a17741a24653802a0d122eec291052a) (q (ReplayFast.packedGroup 6 0xa4475e8ef70eee460c408872d00f2056c08d8ee7038a0b8c787833a800707bc78280950bda06147468015242e10b41d98efb0f0e0bf477f8443088e324477e8f010006457c776813f06d9000e0c28e8d06c64d8c3e887370112025400a86dd075e000c38f807701be056c9578eea85fb06147468095001e04e41b68eed22be083c36e8fdf1df20f7401d87d10e6e3cfa0f7c095030a3a3400a81ef1dde0c6c14793b31dda0bf41b68efb10de0d4477f43d3a2aa09021b6c1851d1a00e4216800f002a4b5c03a8efd0e5a112c3e38f01075a34347d78f9283df3c1404a81851d1a00541448305243a034c778813d1d7a460c39681ef1df610fca2641ef830a3a3403a803b03dd0c161448095030a3a3400a80d1085a0bf4a268efb10de3bfc3348917041a3bc49c882091dd90bf60c2813f1d19000e0c28e8d001e000c01d80391df23bb48af820f1fbe0b8417e9122830b0614782428580620d941b683e91df106161ef8f03030a172c9e3418587960c1477f83d3050a0614ba18eec830b0c1477f83cb1df610fc1e98ef906be0ea43e79173050a3bbc07b8067002a061477984d11d7a3bc2268d21d051a1342142c54b11ce0f2c77d843f07be3c0c1828eff07a63be41af83a90fa203dc03280951e723bac00a93b71de20a142ca926d0e9203842a28ef28b2b4edc77894ad29523bcc776825f1549152e1e58efb087e0f7c78183051dfe0f4c77c835f0752468c03280951e723bac033800f002a17942a5804b041e00c42ca85e128fa1b74773915f2e4a45840dc8ef31de23bdc07082828a970f7c1e585e51df610fc78183051dfe0f4c77c835f0752468c07b80651e723bac03380152bd2152c2dd97252dda3bcc23180e10cd623cc936856584fe46922a5c3df1e060c1477f83d32f4a03dc04a80151ece151690b828f09a3118c158430587963bec1ef8f0303ce3bcc33481391e723bac1eb8ef907ba24748d18f010fce0c141f4c9231df90f76218925c879b3bcc33a80e108923c1477e8241041e085c77687911de10ebe0e381c924810d469d98eed00720d442248f051dfa08647818669129207ba10cc21903bd0d46004801528390cf622683bd09823be41dc9721079200ec0148efd1e060c6c779867512910c6e00a8009242d0c0e180926d05c23bcc070800f002a15141818ef505ee0be41778ee71fae393c8bc43039dee3bc40468ee9063622ea180c1611f5d0026a5680f91dd603f477f8ef505c20bdc1798ee700123bda0fac2f3068906d601c819f81aa01d20bcc27b01c2017c2e389d713c6207a0bac58d0b8505160bb8152827f037c775813f03123bd209fc1391dfe005406f8258827b038477981391dfe0a3c1468f051dde3bc42e68ebd0ef61f4409e8efb26c60d7c1e78ef8827b3a340708ef3051e3bbc78285cd051a3bc475e877710220a4477b80df1dd604f40ba811b801e00540a98151095e13441708f010e0a44fc3ba8503023504f606f8eeb02723bfc00a8ee7027a056c8d7413d81c23bcc1478eef05223bdc1718f050b9a0a347788ebd23061cb43bb90fb014e04f400180768233207c0df93091dd102ae1b1843b0f8e0ea42e88eef0b8e01943df877d0112003c00a80ab1de2456c30c850302323bcc1478241040e094418d811ba1a63ba208cc0e1103e07140e08ee7033e3ba2055c36308761f1c09f83a8814b06f49cf404d87763be401d83c51e060254222806d089e0054069886f2a2603541768ef32a7201d4775866b0c261cb439a87d30f2a20c48cf8ef6801f02ac77d874f1e0a0294780800f023207d40da8ee901563bec0bc8ee721da040400d8021004a00540268ef324623bfc08d8eeb037221b474690d901ea112c8c08efd02b602248c9411b801e02947808021009a3bcc0129687272901360558efb02363bbc2e880a51e02003c08c81f502f23b9c8768021004a08e40dc8eeb1e721ce47468cc51dfd003e0fa811b1dde02ac77d81791dce43b4180804d1e0a17440078ef705220a547798ef125923af477f877b0fa24e8c4de8efd0aca3be2026c0d103ea046c77780a51e0202ac77d81791dce0404053813901c23bfc779854b051a05147828ef10ea6174402643019e0a0c040da8ee9014a3c042888efd0a0607d408d8eef01563bec0bc8ee721da1744007921f1dee186414a8ef0860303440fa80a51e0205e47738101014e04e40708eff1de6152c14681451e0a3bc43a687d5075d07d608d8eef014a3c040558efb002a12bc0fa813901c2046477f8ef301a215e42a5828d0ac63c1477885d1286224d41d741f581563bec0bc8ee7095e046c77780a51e0206d47748101004200940fa81b902763bac79c857b1d1a0f1c7828efd0ba20d8c18087391dfe33144338ef30f9a4e5487d90ff27c63bd2180c57b017a530a0fac11b1dde02ac77d83011dee07d414882951de63bc47828087041a1744a2741f583ea0b8418086531ded07d625781f4860305e477384af02363bbc17181f59e0a07d408d8eef01563bec0bc8ee700c243b42e8830301563bec08d8eef0ba2029478081b51dd200b40108025002a021c04488e71de23bf42258511080a034c8a786252a2107d608d8eef014a3c040da8ee901563bec016801501a207d404380891de23bf428884051e0a15ac31285d12a22239a0fac11b1dde05e4773806121da) (ReplayFast.packedGroup 6 0x3540c28e8d098e130c77d8f01086206f403c80e102b60a1c77a84d51ded001e019824d1de604d4777827b006612bc003872d0f8e460c03a81430466004c1d54075806612bc003872d0f8e3bcc09a8eef04f606140019183001e3bfc07f8431074e004c11882e124923bd2003c1851d1a000c06a800f002a001c9f28150800f06147468ef3026a3bbc01984af0006035405c80b7001e0b8436f80071e02132c0da807500f23bb401d81e704263f7c77c400784f606147468003087a03840de8eeb05da3cfc28e8007254e1dea070c00301aa0614746805f0472050c0708efe826b003c00a90651e760542070d27500023cfa019c00f002a04d2001c00301c204fc77d82190066113409c8f008067086400a813d1dce071c0dc8f011dd600cc0ad923e806704fc77d81851d1a000c0198eef043204f477381c51dee05e400a806d1e0a274c0f78eff26ea3bc40dc824f04a21cb439a91830f2a488475e936102763bd42e3972124d64c0c4f98efd084a4e1c18b8d5c827b093c0f78eff02f204fc77d800300663bbc13d81851d1a003c00a815902a60b840ad82510e5a460c1188237000a171cb90926b1dfa3be409e8f0484a30614746834f0005093e10c813f1df6093c77381c70bb1093e09f824d898e3bea10cc1ef1dfe05e409f8efb00da000c0198eef04f6061474680e1001e00541268ef104323be401d820b2406275c39680890016171c8c18efd2e4208c422482e126ea3bdc1718ee709d2054210cc179000600cc777827b030a3a34070805f04324694782824f0b8e275a127c13f1df600cc77783bf11ce1734781424d82f2000c0198eef04f6061474680e100be021c8d28219830a3a340f78eff0e62082c77c813f041b0ef477d420b80763cfa0f7c13f1d21079e007801502b605441788ef482f304fc77d81791e0210cc8a54179827e3bec1de84c11df2452c0c28e8d007602cc09f8efb000600cc777842f1e7e3bf439681792e4104d6832815282670b84007801502b604cc8ec40ab82b6003c00a84af026a02aa0a1c5cf028504fe78281851d1a000c0198eef04f60384a59411b998a3c1205ac05f103e469490192750e5a46d40028079026e08c2055c1531dcd00ce05a8f05000602ac77f866d086a0a4c7788087052e3bdc13b80c300d603840c28e8d001e005408d8eed041e04fc77d80331e020cf42e383b5047a056477381c5262d00ce0c28e8d00be003c0e48267103e00cc3f18284827f10d407081851d1a04fc2e394a903de083c03581851d1a003c019803b00623be41c38744827f079c09f8f02815702d400182931de2021c14b8ef71e0a09dc07081851d1a082c3358f03078a0f4477d8ef9087e0d7c01d807524061cb40e481c103761f1c0558f011dd23bac1d38efd0afa12bc1e3420b84ee3c141498ef1052e3bdc10580d101c206147468015041a0864396878f00f2467c0ad82588433021c07081851d1a017c00a877d0f7e1f4c40f906f0cb607240e08eeb0e060ce47808ee90afa159c12894830a06004c8ce8efc841b3c1414b8ef7030a3a3421f84411df63c041dd8ef925a61cd43ca919f2549082e0c28e8d01c2021c02f800f0c26186477e841b1df200ec03a872d0e6a1f1c3ca820b233e3bd477588411dce071440f844109a5082e33586470c863c0c1e2925d1df5046e043805f0072097c10580750e5a1cd43be8795049e093408d82a70656191c40f41ef9f9e480a05ac06b002a02d477f91991dfa08340f78efa841b02d477f806b002a11140698095078a3c0a0f7c0b51dfe01ac00a81ef1e02111c0698095028507be05a8eff0286000c07081851d1a3c142e5827f237604e618d8ef4816b01ac0018299002a02d4781809501a607bc1e681391df507be78181ef07663bea0f7c0030273079c78240b5800602d477d81390b8e3c1409fc13f030a143c746413f830a3a3439687c70f2d04e60018299030a3a349d48eed00723cfc39a879505523c1208dc2791e7902d62ed8218800706147468ef300063c0c09f81ef1dfe02d4777828f0bb60d4205ac1ef1dfe278c7828ef3016a046c778828103de3bfc09c81851d1a017c1518087234a46d4a1882e106763bd409f806d001e00541068efd0122034c1488ef705c63b9c0be8150841b3bcc05a811b1de20a040f78eff02720614746805f0546021c8d291b528621d1c3c287490f62083418286190522197c12883371ded0a8e77a82a31de50cee08d8ef1050206147468ef503de3bfc09c8ef3027e02d402f80d1085a11342248f011dfa3c14182831b897a071c77343058c32021c3a487b10fb1046e08d8ef285fb00ec4a441ef9de6000c0f7413f800604fc0f7d3971e0504feb438efb002a3bfc0f78ef1011e485c777813f1e0907be0f78efd1df63bfcb4380031e06005417e8eef051e4ee4a0e42fd816a061474682810e423bd4151d285138507beb4380150122485c7778efb1e0a3bfc09fc289030a3a3409c94b2827b113c4a8894906c23cfc321872d0f7e0fb208dc28d055902d678280b51dde174477d8003054502d62e38015051e5a1ca0e4003830a3a3404a80030b8e046c777831b016a3bec2e58f04816b0a3c0c28e8d06a202d208dd3af0007000c472800300da01ac2f685e480073c1404a85ed030a3a3400a81ef00063bbc2f28289060a48740698ef1027a)))) (q (q (ReplayFast.packedGroup 6 0x4d4354971482d3018402f81688a93558433f4545865a1c2a28ec4c32d19143e23d86bd2db51356218886c89a7130c75644d18b0a1b1c35044cf890a0fdca4484ac8237163409a8175281e0844028811a899b1b5449644cb832e06740eb8514897b3b8c2058ee0888b3c447e6442d8126259c7d682691f6d106600e802b02590fbe05e92ac87d303b405043cd8dee20ea1e3c60b25e90efe36a8712875f07649bc43838b5201dc8bf83828757110c1fe439d9e7e10c488e436d839e4dac1004365816e03041004151849605421abc8530d2e16b21a8c2c12172589a1a7d31f2299027e027809e859b0b34377433d89261244871433b8dae1c4219ccc13184d0cd6320863d17b90cae19390c50e560d5a18dd5af1c550c161fb862a8607166c09a43018056006c11542f98dee5752178c32703d24c0a177c37b28e10bb61ce84ac85571a5c86e42a985820c4c09382de85470b041899326852707a4934428783d250a2142c6930d1e14bc98a42818dd605943ac886284f314c431c885284cf0ed440a42598856109c1b38404849f14bc127425785420d4a128cb2b0d7a138458e424f82424c52126c09108964e4a004c0091e8a3cd412f8f40847f119c21542399f863e1c0af8ed8846f14d46f542319bea5854708421983965c8a106c1d72c1507d687f856883df1a94356830a83cf033412041bb9ca63954a8141b58982113409c419f85020cd20c2c641083105e632080970a621f820a8c62f2bad050e97a9718827f092c7ec413d88f60dec296849a827307742b4413587ee18b2099c1e90542402480886192005046e04e80bd01e2443c12b41198a5e14ac6d340e1abc2576c6d340ad884647d421440ab8d561a8c18440718c76190c2c4861c809b10cc0e4881e80670434869401581ca1592007c8ed12e20cc419b8a22801300248348265206d002613482612065001e073929a800b107c96d4003800600148ff8ef0800b001c77b80051dde085c88b4007a892000a002c9c10007000c002800713c60bb2003c005030a003c00180ff07de3bf4775874f1df602f474680071dde013478240078012000c05e8f27000e3b9c0c28e8d02c2003c77980090006035405e801500e21cd43ca80331de2490c3b640338e6a1e5439687d3001e3bcc00480050e9e3bec00190c30b8e176c7828f030cd6467c77b9163222a1c0c3098656801f00148f480028013001417080091dde278c0038ee7000606147468eff05da03f477588691de5002600181851d1a278c77f82ed01fa3bac86f8302800b00147778009000602f400a81f51de9001600a80051dda082400180bd0012003c917872c801f001477681851d1a00e409a4005800e3b9c00180b9030a3a34007803302c23bac17680ad0e5a082c77c80050ef646d43e880ab010e022477891271df902ae0c28e8d0006001c77381611dd60bb41058ef901aa017c8d280ab077a3bec9398f3e800b000c0038ee7030a3a3401981611dd60bb4056872d04163be40028231026604dc070820c800b061474680051e7d02b600481851d1a001c773800301aa017c00791830232021c042800b1de23ba4a2c8230806704e47798009000e3b9c00181851d1a02b401981b91dd60bb409e872d0e6e460c3f5813f02363bea09fc003000e3b9c0dc8eeb05da071c78081bf1dd202fc05c80b7030a3a3400790fd027e3be42eb85d2827f01641b28031040e084c11984cf0b8e49aa09ec00301aa06144e840338066000a056c0071dce000c06a81851d1a021c04280ad1de23ba4a2c8778827300240038ee7000603540c28e8d01f23bac0dc877905c204e40438085055504e60038ee7000603e477581b9006703540c28e8d00be207c39f4009800e3b9c00180d5030a3a3477b81c500663bcc07c8eeb02c200242f48eee8067000c06a81851d1a017c0038ee71dee071401991a5236a207c39680091dde0b8c28e400980120614746813900723bb41078003017a08fa09cc0071dce3bdc0e281851d1a017c00180d50066207c3968138806700240038ee71dee00cc77782e3116900ce8b580099dee00240198eee827715ec1e34139830a3a3409ac19f000500ce01980851dd2003c00a819680670b840038ee7038a000c06a81851d1a017c40f91a50e5a465409a803304163be209ac0071dce000c0c28e8d001e00541768eeb23f6419a019c0071dce07140c28e8d0006035405c80b7001e3bd417782f900663bb401c92028067083c7ef4009800e3b9c77b81c5000603540c28e8d001217a2009c73323d5002617080071dce3bdc0e2800301aa061474681611dd60bb407c8ef300123be41de8efb016a000400592a125a1002601d820b24061cb400591830461001e00180d5030a3a3402f800f002a00cc257800701f23bac00987c7026a00248ee83011dea3bbc17a84c71dee3bec0dd8287294d04d6001800701fa3bfc0198431086645dc77d4009826a3bbc009918300120b849108ef10006001c06a81851d1a4e4477689c1254501d62b785488013001c0198003030a3a3409c8eef00121b6c03a41398066093400987c7006612bc9d08f0480eb004c3e38003000e00cc25780bd030a3a3400485c7287e133477d91e90759004e00180070066061474680131dde002436d84bf22aa472c7f880138e5a000c00380f91dd603f477f8033095e) (q (ReplayFast.packedGroup 6 0x7cc7d0822f134e04dc259893f1db60c1ca29870d0ad108be03488d903e63e84033945700d61864117829d060e514c19286b726090a76804912d10c6207449884b322a508be17194da8193519406486cd206e14cc38740c991fe22cc45f822f0c1e0324063834d11e202e415a833100da01ac03390772132424476a9047053a0a94a59422f917e032406380b900d601a40339469069a13e427388d905ca08bc27f88af040607cc30c873305c63e82831c46f0d09417e31786430ced40de27c82e4a06714941e6502d80da01ac2c99510a04b4ce43549320a02f0c94808c06b00d20c641609770a01712141c784aca0131af435f8930a007134cb8794c69fe30e6c89a4fef872216f27f5c591041e16fa7ebc3432eb13f4e04694d69f9f16f411547c1881e00fc1af83dd0f820e024b4c10d12d13f36286844b2c5902962b780a49e9340647a481a31fdd3d168078f4503463faa7e4c43f0759197621a827f0cda19727e1c6b30d6a36b2510c6bd14413ede2fa8af09f2743242564f8787ae012c7c983df1f6e3e1c107804b00ce52a412081470456030c98685bc9f6f0f7c7c98fb72952083cb3c83d7009608ac18996b10b793ede1eb804b1f0d3ebe36e8fa29f5b59e4a214fa3858247b27cdc6af1f2f124c24880309e2331fc6a1832719d50dce1b990b8888b3c442228f13081e3f4a7c9c04b230202f49d483d71f0f4fc43a24f6785ae0c2a7aac7110ad53d065ae8aab05422bca79fc4350cda116a79ec60d1da13cee25490f49e73148c2c48643226d252629689489e6b033c1fe447588ea1a12795c6f10dee33ba793cf27037e06e40e28fda9e4f3c9c0db81c11f453c9e7cd8f96916f22dc76a4f1b810a4892052c42f01ce02949264f17ab523872787c60f07c93c3635d938a9e17432c86894b09e0b14bcaa84f03812e3c5a780c43524f51cfe83a8f5504c2422a39cc73f0e713bfe2368687084e03bc77b4efda99614ac98f4efb8a5a0decaa382ee9df31a9c35585e29def109ca3a84229deb3bd46bf864117ed3bd631f863d17713bceb108bf70c6a38ca778c63f0c7a2a622ecc48103221762777c6d90a9e1c4a776c6c10a6e44c2775c1eb2d893ba60c88de09dcf1acc31b83cc90571acc41544718f42200c18f869f08e13b8e0eb819a9dc311f437b93149db318dc429479f864e1e7c6f04ed187224a3a75ec5332d813a468a1914c9d1b18044d24df5865a394243cc53710f1202e40588090f4e22046fa4e55864e1422729c327260539461aa91cd2389393e35586a9029e0472715c52519151426297819108fa1424b95429783de0a5c4334e138a56553a708c327245537d6b52969c9bd714ac1e64de1864e5caa6a6c1f12ce5346e7bd96e11f513436686900b0cd64092686c6750cd24042682c52f1a09339657f8637160933161ed842a99231b04327963098ab170c0ba96fa989711b43434c2b95aa18c456c4c27a9e634a260bcd330c6234fa2efc5df061929de53b8a810c622a2a5ddcf85202605747de4a778c6e18bc53f4a4f949218dc527483d907a34a40f48a76947f53147134a35acc2080243cc32d10f1260e0ea92c2898b13144c14a218d7e1ae462a49e3ab5e384a4ebc63b2be91e0631e8780933314844cc49d383e61f624e8c6c32af927262fe955e93870fccbc948a391464fb24e0c52b25d915d621b8574937f10c494343af85fe0eba485c603121505160e68144937b164cbaa49ab81ae4a524bbc0352e9123b637188ec92e31b5cbba496780524e3a4b2c6f12a95252635d963c926b1ad4a8a484f8d6a213a345c6f50d1524a61649664923b18f49c449178d624bda20bc52b082d244e31893e68cf31bcc33c48a3914654d2476c6b91bc1234629093c48137026ca6e487781da4b6a106c511041921d602a914090df06fcb9c486d887210242b783eb2c5e46da433c6a5293d215e0e4870527b1214623388418722108a41fc29704891dde2c285f10eed20f60f581f1147d20c635989dc90231bdca7747e18a520dec9a247dba212454a3ecd673239a4c4a3e7c1f11225187e294861e8d1b161409e85ef0d1a0bba3e5c3270f211ebe29d95bb26aa5b02140c13705011eb630596128f57471c86647a98ab21c3a3bbc77728cd07d60e881f48f2f07c43af479383e625923c8c2bb1e351e1e35a93148f0b1924422478383d259ca3c0c52d2b05093e35a824e8eff0484b6d477d8d62534a3bdc7bd2c6d1de631d88528eef1a342d647758a8251b23b9c52f02421ca49ab476d8c161a1a3b5c1e9219a4734b39475fa8b652f23a9c52d2da91d461bd847b0242501a3a7c097035d1d36242959524f11d1e31795f88e870644708473f8e7e38fc3278e448e7f19143248e3c8e73390c72586431c911cce4688ed48e574074390cfc902c23b7a112c20904d200f4112471f8c6218fc5d046a1a576146213ac0970a62435c13a465f8db20c24baf830c8cb711bc28046578c825e1a329c3912679191e1fb9489092604b402b804f281d1876043877e885b10b44b38f0c87a70c2c186829707a518667fd8fb302c23b3a123c297048d17a60c881e9064e453497c972a8bbb4b1c18545db826e396a2ecc3e7100e186a2ebc1912e55174e29b9152891b0b0424645bb9cca49522d8c3250545165637b82bb10a115962ab848b2641152e2188458826b) (ReplayFast.packedGroup 6 0xa847a24f93817a43ba7bdc715039e4aaa74ec1cd02ad3a6e05f80cf03f515762ae80d28193032474e8409081e3a6a2aac5550e253de61a093ec9eef0c9c0f9913b0f213dd628f910c9ee303bc0504017802e3e4a7b5c0171fa53d6600b8f9a9e5b005c7cb4875802e21d219ec0170679093600b824c9e47005ca434ec1802e59a21a8c01706a13ae600b8fde9373005c4dc4ea1802e595274cc017261939ae00b974a9cc3005cbb64e4d802e5a02246c0170919275600b965c8843005c21049cb802e544a4d3c0172635267e00b94089337005c90e4967802e259a4ccc0172729265600b9398931f005c96e4979802e438a069c01701a5118600b84608063005c018495d802e43224a9c1f10ffd24fe2cc95fe927314d43d549318a9e4c82182c54f2e2658ec28c421f87ee0c1499c821f0d46244e14a871091ff1fb415d871c91ef1c5438786a50d461b6428b935f0c5123c61bd877691d7153ca11884d0e2a1a9436c862926be5c4a472c2a113b9168617a970e840b08142d085a7109d237e219845691b34efc34995d4905314b41bd822f0d221a4c41494708f031e04a6748d38446233608f932c918f149c37348bfad2a1a02459c2110c5122be35386ab05861c4488b86289157007c87b48a58b265aea3d1c19113321e8cb95489f864e384a2d2c5950b4a51ba44ec6bf0dcd221615d937c8ce719cc14a821f110a5cc2339c62b0ce618a2449c681112619fa44ac0170cfe1a049e190e70c4e4a2c35187109127005c36c944325161c3a444c47b1225221e0159556910b1a947e6870e90f7013c25648698146500c0288174873b07c41ce486787ee4bf428c484d8d46508a3f0c6af0e37005c923470d8ffe580c4eb46738b325bda25ec2492dd10e7637d8577109a19ea1bfd1450aed0de611d9638856b042c0a94235a41a054a064c4bd1d31031e1af837e81731a3c34c96da816b1a64a4d406d88f61e1a035c6f50dcd01a6307946880cf190c4eb405da3061cb4968402188620e9a00bc70d056a22fc06380b900da01ac0338021002e07ec06484af09ce136c270812d11b207c402e89d51156267c0908ea11ed63ddc2e78f7b0fc20f641ea89cb1ef23dd41bc837d0739017606484e111b214ac45f81f109b6031c05c82b503f61c3402e86b100d208d435d91db225a216c43188650ec620743de92ef2d8215dc1aa843301d209f40e480b52baa19cc8b48657240908d64528121133501a606484e111b214ac45f81f1056a008400b84db025a12bc06380b903f601b4035806900ce3d647508f6b1eee219c98896c10aee10f4071886929421c6c49c91db0d7e08d2434c1f10d76173c896942910b621ec3b194ca90cf032426d88c681930ad4010801710ce04b406380b903f6032446c84f9056a222446688f70ee6231a064c2b5019222fc034856d03e2140418a94551112231c0908f5890cf22fc27688d9056a13cc064806b00d2222446690a511ee0c64866852b058221943d587bd0a760d5447f83250db20c4205ac06d00d601a40338e611cd6397405a8e4c8f271ab4256470d80d601b438688690bc91c364338885119a01b4035952b1e5a14cc386921311b222fc2f686eb10c6207415a84db11121e4c463470d90ce2214466860511e201b403588ff110e1914386952a910f032447f86e3056a405cb02488580da01ac2f2486780d601b42f286e3056a0324036806b0bda1814478831920221b74192886711fe2114322870d0bd5219e06486e3056a404419285c70c0a23c443388df0c6e22241ec85ed117e433443287bd0d7a40b44a986e728560d5446c81e109da5b0c463852111a521a630388f690cf180447247e18c1a23da394c3272d5a4312386c59311d50ad606483130569176637a96ce8b7716142ec45a387b21a121accfed2e7d029e0538072869b16ec1ad42e5a216536a15ac8b3019222fc18b84fb11b223dc865886310ca20743de81f12d825014a6d853311fe0a961928714845f18f43f042158e5214bca3342058b464efa065c63d0b0a0852064c0cb040a08bc44e84ed01960814117889d09b60324065822f1156236444f90cd10c6207435e82a5117d08be10288bf045e13ec46c84f509d2263c35e90cd10c62074152c1f1056a5b02117c205019213d44cf42058196032411788ab09f6081214ec5852799081606488d9117e08bc06588ab053a01a4033820512f213a40c68355134e047ca13429d80d601a41928307127e0c9c4ae422f819622fc0358069045e0a741528325060e265444942a591b2031c035806900ce0084270889f219a4c1c42d88650f421fbc3de852f112a065c1a9935703423ae46f08fe510d23e6214ec22f09f62362117c8bf03e208bcb6f806900d6219c2b6849701920a74b388500853b08bc2b684e928a61adc15a822c845f15b4152829d09d2402415a822e85c70c9c1aa42b5819622fc036806b00d2019c1028fa1202a3fec760888723b50a76152829d0ada22fc06580c7017201b4035806900ce221410188931f4240547fd8ec10d7e432c171822d10ca10f40e387bd1e460d62152c1f1117d0a7623d8527219a216c3f7849d023e12bc2b684970192031c05c806900ce1404100818c845f402411640cb82b6032c8c68f7120c1032e0ad80c7017207ec06488bf0196031c035806900ce515c26d84ed11b2))) (q (ReplayFast.packedGroup 6 0x4edc3145075825e274c8ad913b2aa633a44659145089e41d28a6c0950bda45328adc0950bda0c4c8a78229044e45042de9151933e449e0a38123224d453e18985ed0b7e0aa48a0514d933e452e74c85bca28b1ac48a58d8f26ee45128a5d3132dfa218ca8595e4a28b567caea51438b2209040555127a64a449c7c993252c820c1a8a0c0950bda442c0a38e9893a71b8c0979545228256444e98500a28317b4097858b227e4fc41c395450dba025418989790246051c99296411f4544fe36e823d0bc50f061e08f87102944ee2f69137872211a4bcc5135a3521a0a898d7210849449e1208f871f260632885c6ab0d463d22869c9790b1e12324d3c5c50716269a7f5c5911bad3d261868f4906153e9eaef85689e933facb3c4201817e033c10049d38b160254246489382a60c2a2aac6d9068615523aec47b2b111d069df8d92836702542f68892832b028c07f4105a25a21943de8863103a216c3b1885d03e61ac429591530aee476c1aa843301d2072413e9169240a1d0432080972b4a1d7417c85d9036604140ca41ef8c7a3e9a0a4c6b113b904be09785ed2abe04bc2f6867f21a604bc04a844f08d20524877911d03de0254097814921de052419290d3025e11a488e86f113a62ce443f84e91641274e35885f12c3e442c7098aec88c71ac42f8961f221653545764149a1a604bc234844f288644740a481ef83de27e459c8aff262614a4431881d0aee07cc57541ef8be2587c56b89fb13a62bb20a4c149025e510c8698463054615a488e831308e608040f78469293a449c7788b39164214ec7a45127a1a604bc2349127223944ae017801f0455052618981489f3717c40f88aec829305240978f9b060d449e378910c83df04bc23994c3258e07bc994831307b60632885c5f10c7a2c020f7d0d3025e03342348463062607ba265c53b1b3107be963830703de0904885802b005e0ffc26551238a62352a88ed11d169944368868b212b2e58a2886c5f12c3e4434b298b009e2f3c5c6f7511fa916112c884511d8be22d52886c5f11645442e12093b70b3618a2884c485291144164ae86aea1fb18c4553414d8dba0c24185823d029a507a877c34306824342876c3cf0959438e16c830c895312a435750dd894e1aba86cc4850d5d435e6eb84ac84d71ac4384887d110620ec3de835315ca09ac6134dcf9b9e488a864c313219220e2869c12f20ea04bc7cd94c8a1a3118c23980d2a1933e1c0c650c3831205dc18650a58682034a83ac5ed0cfd1466248849307fe4afc28c4967803e259a7dbd313219a2ca26ebc12b1bad3e6e2f695629e5b15a4716c1d70a3530aebca874f98565bf229ccc4b255e55da26bc875095904be371812f2e8108b60908284825f14e427085390dbe08b42fa85ed167e2bc41da874f13fe04bc26d8b16825f07c429586b102424c44b608533025e1ae41428b5f0c625e7c5ab412f824253c48968b3310c6122c3ac812f09ad1d3e27485388a7b1bccaea4539845a17d429c853d09da2c5a29ec22d0bea14f4592877313fd14f627d8538821b04340ce42058a5e081229cc6e32e8208b42fa8e2d167e2c944ff8fb703d61af429588f311de1dcc8668b1710b6218c43287ab1272476c3b1881d0f7a14cc29e8539166615dc1aa948b01d209f40c791690e9e4812716c22d0bea2cfc5928e2d09ea2c5a716c22d1f6e08b42fa81f11c5a2d7ca72832d15b538b635e822d0bea17b456d86f70a561ac485c8e3125fd35e637b958c840b11ec1024bf183d214bc6bc422d845a13845f842758c8209d26ebc1250061093e23d824e97e32fc45904d79a3b619c4aea4bf1845a2fc44fc877309da2c425f8c4fb0459271e35485e2825f04bc0b249c585925ae22f3c23b0bcd1c1e293853b26ae1fbc383429b8a761ac414d4963865a5812494cf2d06a10a6e383829b1075239637886f31c6908b659c822d1692429456a86f720e91f663798e128cdf042c186429f925253da14dc66f0cc65492135c53b28d908b61168b39169a2bac56a81f10fb108b659c822d0a561b8c35885ed2172375c6bc826b0be6335c31c8d2f11ca2fc2135ccdb17ea0a6c716422d967217b485c852b04d6336c7168bf5045a0a6e37b86bb27a509ae2f98cd71a5e2fc437b863b1f3508b629589c719b627146998dab1c5a2fd437b81f10d7608b48ed95d5225a0a6c14f826b10b6218c4328763103a1ef44e0857706aa07044b150b9937a37ee86f8f1e9baf136c1c784cf1bae17cc6978dfb1baa07c449c4dd799b6375c8048dfca14b18bc5a3508b8de62d1a83acf9b15d541a6ac79636a0cf04340964471866e5af429b819108e221f22d2c47d0b4941861fd862690870cdc86791b120c2210a832c137223d41862998f0b2e551d7e3af879f0a663c2e0c7948a85d306442929060833f0cdc15d86b91e16432ca8e885b10b221949ad81bd0f421e643de84411fb20ba48e980e5033d06c615081b0a0c321ac8d8884aa06f511c22492ce8a17092c285421d843a096a816c1f1202f025c0dd480783221204403450b87ce12040c895170a15404629586e6a01306449754f0787ce4eb2400c8010a15201e4038f069fbf07cca8e46738e2219cc38747fd83221ff27e9c1e90ffd3f3636a8f230d5d3e6e29581f10d62245ca6a87bd0cea0d6a7cbc12910710cae150832a9e8b) (q (ReplayFast.packedGroup 6 0x5c4cb4690c886d7089c16086d9012a17b4189836b0b723ae4b318f4886d708a479d41f980fa454409785ed112e12dc0a58815070e1ac47f68377032a25846db885310ba45cc8668b0a832b1b64a11407d870e052c36c812f0bda133403e92cf251e508c1c8944480fb17b4097814b0db220548b1916f07820e1c2aa80951ef211848a882af099a034ca868229014603fc0f082c126ca0cf46db858b00fa08d40fc8325180206520fcc2c10db23d9a0cac36b12c21ac4429885d0d2901f603e81f9032940de2c692f5251e1abc1138eb92276045c1888d15a22e5ba21c3c12f02961b6416086e3102a0e1c68a90370d5e08a411385ed229a045c864c2d71e9140de11485b90a023cee18991409a2b2054371812f070e453c28043878582052c36c812f012a17b49b28387259e4bd4947903706e60cf41c883fc870f04bc1609365012a45fc1c38d49067a458a5cbd64502590e1e09782c102964d9404a86e3102a458c19e918f064a08a4113915122fe300436c93f1229a0e1c79d8117172e0dac0f08501012a43248bd4b97a2a2025440a812f05824d948bf8c01231e458c19e8961172e216c1928694972f1ac441d46958d6244b486686951a2a322489e8b96a31f04bc160814b26ca458c11482270db2453408b8f66a2ff54340974db78a5e36da8b9c52f11b145460d9814aa2170b0416b83089f6f2b240c88ae6902b136c40a4e3b8bda38861ca85c497e31dd42f990c6902b02540978bf1102a434c0a785ed091a0b5c8854bfd8d761dd63ba8bfc97e320545f885ed025e4bd4270914f231a225c25b91771c420c94465836b86d6245a710d44302952fc65f8814a9b0b33f454c86331741324e37b86f319252fc62f6809513a63f5c868867e902b052c36c812f012a17b42c583b52c9e205411d899f091a57a225bc4b70be657345ab4a35872210aa25bc4b71c7618cc6c249d38682510a14dc52b053526961bb96d491db0f84b908371084a02fc04e47758c5e18ec5fd4753951618d450844b78c5e18e46c1414b829613b425b89a511da45fc4e9812f0bda45448938fb70eea4a3c1bb8391146a17cc5aa8b230ea62c0251acb5f164a1d4c582477591da28d45f88e210be62d545978775164538865af8b250eea2cca5f8ce210de628d404a833d22ee44b442d883517e22d7c5a890c728da5594299972c9f6f04bc2f692f5112e3884ae686f32e192696270814a896f04bc2c586dd058202542f689a5044e08a47ac91731f6e2c6c5858b0d0a82120425b83a529293ede09785ed134a08a411391732a1a1b7416080950b163d642de837723061fd44318fb6a30751bc58e96d715f545fe27d814a946b388490c86451469449e58985f3162d36de2988af6829704bc6db83951c8208a404a822702963ebe16d80168297274c7d7812f1b6e0e54720822909ea45440a5918101ee498c88185ed251e235480e8d0d243136de6db82d71b6e04bc0a58f872306449c3718500a24f04bc6db82270296012c7d79141224e45320a5c12f02960e547208229044e025400b812f02960e5416e8e40a2ef45dc5784feb8b1e3faa7f8c5bd22863fc2158c0cd01760ac28a1c6a30d561aa41e9810b02a603340ec9142829736dc16b814aa2a327ec2f989fe829704bc6db82291f5e089c0a5914d012a163424685ed251e1b8c2809127844e449a0a5c9d31f5e36dc0a5918d13a63ebc71086f3025e454419292290c6a45fc47695d4a2ff0b0404a86df22fe0c428c1c2c1012a1b7c186917f829e434a8a0c5ed228145de2f98aec9c4338845ab5141a28216f2898c9cb22620f828a8d1832c0a48643228e218be62d3a51ac5f316a90d661f080bf0771052e09786e3012a36dc107814b06b216e44cf964f062614021acc14b1f5e04bc9db8db7041e5ba412080bd06b2274c8c68313045226cc6008ce9119638848a2414b9f5e36dc1079679025e1b8c04a814b22a228d20a5cfaf1b6e083c12080d12cf20d6437185ed07c20b040a58501098e4cc20a5c12f04520b047d7814b077200b48a64db79f5e274c8c6812f1fda0ddc2f692f519d2225c60096fd1b6d3fb60978e418bda1712710d6fd2baa1aecace8e4108a6388251ac09507320e1c210899f0a02053c998435986b20b5c7d789d3025e17b444b9177048216447f6812e86b3274c7d7812f146a0e448bb82410b22083c4e98faf06b128d67d789d3025e1b8c2f6917f041e090406685bd221628d48c7814f0a01463e097858f012a25e28c6d1850be6462659d85271625461659f8527162d28d62f6812f0b7a163c35180951469460e5aa85f316bd2ff671d863517f945fe44b85c10b2209048bbc0bd01a211da7d7c12f2b221b8c09791730a0204bc8b7858b0dba17b47d783c10b7d3ebe0978faf22ed45ee18989c512f145e6b358aaca2ef17b436e916b8b16178a7d7c6dd025e162c8b78399070e025411d8031028e59148b58a351f5e073c86451738dba17b41da9492a2df04bc2c585ed0b7945ae09791638b163fb251ac979028e0c4c0918fa3146a06328adce9b0b01274e2f6955f13a5135e2f696b5012a16f435486a309ad41d6379883b2f2e18d454c4db7abaa1a4c35d93bf1b6d274e09780950bda274c1ca89432d6a1aa42c890d693a71b8c09789d322b617b483a92f5012a16342468500a2c3232c2bb89f6a277) (ReplayFast.packedGroup 6 0x351a899c1492aa646348c2950d0bea368a891c5310a4a2bea6a8c52f1aa1443635f978aa19314ac62f50758a622bfa402c62f10093c5e03e8ac29cd30dec10a461f83e2187a6ccc6bd0d7e31426c2c52f224617d46a8c5311aa12ece03e8c470bea310a51ac38f0855261e2f88462902b548478b47ad8abe4962241c6bb18d10cce19991f088c7120c4c3426b8be229720a4c14909da17b451a826b0bda05246808d7b00fa1b8c231831903fe232c73484db2219118e27a8149ad8e20542f68463029244dc13586e30a02366423987ad01ea0a6437185010dae554c03e85ed0e1e155c260896107c20ddc5d986bb119657548ed8d849b3317b419d92850d01205613585ed029244dcaa9807d09d22fec89688650f7a20541928f9b2baa361489995e4902b01f4274826b17f644b442d87ef0bda118c0a491372aa619fc3888715089e1a8c299933d1b320ddc58795e510293e6e37b86f315b13cee656852d193938d642b95d499e314bc8914c3997f6575242bc6930d7e1aecaf18e3518710526135814919e235ec6db885699e317b4ab9414984d633c429581491af6215e42b86f700fa575434986bf0d76578c8a88e35ab1231a20a4c5ed24a20a641358cf100fa215c5ba81492a3e09ba0a4cb7510ae05246784bfb8d762fea698c6ab05860b1467dc99f2679215e56a85f115ad118e2f6955f0bda118c42b826b1a0235dc67d4d0188d2136c1c7923518d710acb9095be96eb2bac2f88aec90af118c2f68857146b250c1ca86a90b8a135e26b84ac90af01f413595d919e22dd4575885708d22abc51a485780fa17b43a7914110ad2dd603e85f11f362afca8c8aec946b5bf481b8b030c822a9a231c26b0bda118c6358a352aa633ec135807d0bda5bf46c2874f16e928d651a9135112d31ae135844f08d2554c67d955319d25bf48a28d8503e257925bac6b120ea47cc56093b11525118e674807d04d657642f6911d08c62dd4635446399d209ac03e844f08d2118caa98d7b18f933ee03e95d9225a216c67486b11b1e20ea678d61f16710e161cb838513a9327e61e8d01064e329a63ed6fd2baa1afc6384c6babaa215c1744c4f8a5e14c46aa4c418a5e33c2615c52f0a563102135c26b1856313c2768aae989f17b4234838f246a10ac39183e122024d0c0959579013930ae1358db704d602542f68469114630acab98b758bda34143a78b74985714bc58d4b758a5e327a557c5310a562bf243fc33110fd1a5651095d484d709ac03e95a12a8a17b434a48578e9e09bcb7e474fa19621943de95692c6d14e6220885684df09bc5b8863116e909be31a863f18d509ae04a85ed114617b4135925304d609ba174c71f2b0234c2135c07d0dc609ac18c84fb00fa1b8c135831905321d3c35c917322c613a4b7e931310ca1ef41a9871f1e7509ae04a85ed114609ac13785ed24a509be674807d0d6209bc57a8b43155a2b7c17481f124560c9c563426f8bda5bf49288d7a84d709ac27682990d6209bc57a8b43155a2b7c4ee82e98c7e18d471a426f80fa0d1c67491732d2641ac29c829904d617b484c8aaf04de45746bd426f8d6221ac13782e910862b9a557c6b1152a2b24872863f0c2a336229ccc4f155d09ae13585ed0d0109ae03e917d185601f413582990d6214e457a8aad163613ec501812103d2476c63e8635050914e614c917d00fa09ac8b7834719d25a4c35885ed22e641ac27d8c4f19f63b94a2f90e50a6614e46bd4cfb8d72575431f90c8989f313c1258cfaa2e701f48f9516f99d21ac42f68aaf15be2b24198945f21ca14cc6bd84fb0a7109ae8be807d04d630ae9b793ec84d701f41a3874f0d7209ac0ff8c2b22c60cdc46590128e9f01f457a8b4303e22b7ca8e8ac684d701f41a38ce92d260a6435c874f22c60cdc274906b04d65bf4896861510ca1ef41a9871f1a61458e6748c4f19f618d4aea515f83e22042557c07d155d454603e8ab2986b0ecc2b146db8a5e14c461a42678db6099a8a7c53119f1368e295852f1b45450603e852f0a56327c2768c5ea1fb14bc2958b0ea19343f45514cfb80fa2a4a64fc07d1569313e03e8ac097f71af435f8c4e89af049426b4bb397662fec64f48ed812e23b25fdc6410c662fea5d9cd83176630e264fcc9f10b644b434788d92bc5327e3f786b1107620543798db08a47148c2948df097672ecc67d814b193d41d65a78abf154a2b5c0a58aeca06f1ac4896907510b53fb61988e969ecf12244bc4f498a6214946b349838a9e260a640c7a519011d0e3a18cec9307260c3894c378a62149461b4f3b973a34c46938d11191e1c2c8e8813e9dcb2e74698824b191d38ee5ce8d31027e323a5e9c5251ac51c2635c870891db0484001481591b21a6424d46958d02457c34a450b8576142a34ac67f0776179225bc1f32d2d052e125891e825f042c7ca407d825e052c03e8e3b072a1b6404a82c1044e08a44ae86af0b1e435a1e0c6f70de62e2a1c3d29d0e1d0dae1c585bc83f30d0c772407d82961b6409780950bda0b0403e9037070e01f40a585550582205436c812f0bda07e41b583c10b7208d486443c180fa052c097838703f20dac40a822905821b642f685bd096e1aa41e0814b102a01f41c3915112c245dc5f886b11b6e510caea83250f4a1af435d8e9717a512de233823f249623b21e0c2c10db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0455e81e92f2e161c7d2941106b62acc1bb825f08da587421148ab801e2ac23a3c6eb10ca1ef4430872715862a4c15080670e8e0d4c55f8c27158d0a068b78aba801f0a040078ee5016a1afc37288650f7a07a417888aa9dcb003c31780b50d7e1b9442d86f3136613b435f83238dca0c8c42d4e3b83d62e6a139c58b04e537ae09b8a9c85030a044f649b3ae8a2b8a455c7ff1529003e05a800f15e20bc456d43238de61ac45749145152d003e00780b50c16557c37183190c1607fc465901a863b0e344ea428193d6052c4f3400f8d7e02d400786e510b61e84140831d22820bc456a431d991e3b9471d82bb063a0c8c69b8325031e064468f97130a9e157e35287128503003c05a86bf0dca216c3588f3f0502547456a428185d2349c6f58c8e801f1afc37980b50c620a04865938b10ca0ddc3de889d0abe26cc6db912708da5d34342829922fa03bc942800f255e027445587149367458cbca455f89da1bcc3188281016a1afc44e938b06ee458cbc7855f268604ac234842b136645ce0778684a2c7232ca8e455f8a622b2a140c6310d7e1bcc05a86e510b6208c41a941106ee45bc574828122c65d341f192e72e8a157a455d6c311550a0635f86e510b6208ca0883770de618c48b78ae909b21e8435896752f2e14945739343023e04ac140912708da56c43424281946e0a046425137a26e37828b7c52b2ce9458e571878115c1454e88d9530972b324c373455f990e092c5ca455d8abe15728a2c6352f0d33ce99596b319e53faeb538b8a9bf34eec600932b19e73fac85e428185762e4c679824b1bf20a028a0ca0d1eae28b289bc1a12a393cfea9694cd1a4d0bb635682ec927b03a479f42ab8d1e0aaa03ac43300e9083e107893c8047112c01144d581be13524c1c6a7130544ce30095ec9c43182c71042678c02099a1bcc59706f1449e236842a86d7163c1b54fc38d623f0a88fc48725d1443637992fa86af1acc1ab434f8dee0d3a882c6f1245541be02f91868d13017c9b6438380720e0a0c2c53103090a1634482849e0309fc780503781ba4f42268c6b309a10aae37c82aaa02b03948374007837a001a03ac1bd00e924f600e893c923b14b448e44178c82105a613c32527d920f641e86312a5a53346134fd5a2120ffc0679329223d352605a89611a9259d250eca1d2ce9260e35689832e2539661b480570745378e36a8de29c83131431f89809c2f0cc484b400f86b60d4c0f4800e9bf306941914de39e4644126d2c52b1b49332e2928cca9b7314946fc4d718a4a1b9a61fc52f0a4a30fa670c6ad25d20bb265cc52b1c2d32862928c589903149468f4c798a4a2e12631c8650f7a0a849f54c5b8a4a3302176c2c31bae0bb44ea4c518542474a5a7c3370f21287605a86f70d1e1a643798caf0efe28ba402c52b0a6235c2197c6f70de60f0472c8097194105a655485f31549052667085f119b502d61978169016a17cc0a4807d19722afa0b4c07d0292201405a85f302d22afa402c6f3158105a603e80b5029220142f98169143a13b4a868ab5156614b427090cc943b01f40a480b50be62afc7cd807d02922014a8680b50be605a43588abb13d22acc0f589b0865f0cbc402c149016a17d403e8abc845b1ac4116970c8293287440280b502922d3a623c64513a12fc62958dcc94eb14ac53a4b578a5633325a7c5f50a562ce250ec4ed029202d440285f50a5e2c42402c1490d7e02d42fa978b168d05260a495911009253e36a8f58829320140a48b56900b02d42f98b4f0de605a40a48b3b0d7e14acaea41698c5e2d3ca8688048293253c27680b50be605240b48cb9169e449c37984d7ae8a135a0b4c14902d21afc50e86990de627f458a8121263128760a4938502d336dca86852f224d02d60a48f1702d202d450e84f522892876358894f22821bcc0a48169167e14ac8e444d790b6432a0b4c4fb016b05a405a832f872a39041138229012a257426b40b580fa05241978c8102d2253c50e8bf1224e14bc090970d016a44b25f8ca1d065e05a44a7950d0292354403e8c81225a245c81b885b0f4e36e427087ef27e6314250ec14913fd0cbe0b4894f029201f41978c63188e31e450e86f302423f524a7c14917e25434600432f8d7e0524899832f224e27fc86581212baa02d605a885a865f1afc0a4913302d2543419790cb206e575442d8db90d321fbc4a7432f8d7e052481b8a8a82d3052478b89ff0d7e0cbc2768169167d305e2928c5a8a7b34cc2f88d3882d344b4431875910b61d8c0a4852b03d605a46f18c170a7a34fa6f1d2ef020915de01683fe865f01f40a4832f19022c5c2979136865f052403e86e30d6244cc0ff83192e822cfc5788f17228207c486586bf0de6536c8ed885b10c6575413e832f0a021d8cbcb8759103a29dc1da92ef02d2454c2bb9015087a53d265cc4fb16ad31466288de31a2e2f547ab8cb896af17b488695ed16ad4546b008a9aa19b1ac4429885d219a575435f8ab696af05248868b572a1a300489986b122a21edc42986f3167a2bbc4a98aa6a2a301f442e90cd21962ada5abd10d0bda57b403e81491b324434a869133029240dc5ab510da26601f48a285f5168e443455e5145a266052478b86bf226f450437991372ba945060a48b56a26f05247184bd38a622f4a89ac3770429351e29785310a4a) (ReplayFast.packedGroup 6 0x34b41938c668673224419c8337182632226decdc129d236f26d9c6f12be1355e7559357066a355a6a5cd4b0c7a18fc5d44bb3976631226a5cbc10c82352a638c52f0eb9309629785251b3d2f3e2978bce9823337471b8d351c7258fc7174bb1913a31c244dcdb31b7d1d7644d8c25065a0cc460845ab9b7636343ae8de488e31bc437b8e57194e025c5c844138c7e263431e8b7f16ce2ebc2388bac84db09b420985ab17613e360ba8e4d0c4d3d3e18d85611fe63e340d38f4ea39737f4a788daaa3933a14aea49938c7e264a8e3c1eb03d234aa4c3c4c5130e25b28ddca7903e2290a8dacc7f026e37a2527ca4f0c7218f454051b386621b6a8d7cca5187635a42f48cfea34f1acca9951a19d1e4e3471e519d951a29945388a33150629444038a12a337562c3c3519987f64422664c6f50dee33228cac63b0c6e28345c48bc117ba3bac5f34f5f9ebe3e42508ca11171a2f1c5f58eeb17c1464e37a86f71981464637a86f7198d463e711853b1bc9463672296071c6d35f66be86e6980747547004751980638cc6f28dbb0ea236328c3cdbf151e383cb628cea8a1336fc63f8e0f0a1233aa52ac52f14a94616718917f9c4a1c6a8bdd5dd0a2d33666c88e371c7e33646df51639b22458c71b837b1b7d35f66d192370c29337e76e901b02c23f1a5fac6f719bd2ede5db863b0c7218dc5d84bb7976e2fd43208d7c976f18f431f8bb6a2ef3e4450851639b7e561470749e38c7618fc71b431bab5e0c6c4f185351bd93e4631d863f15013d7e31d863f1c32336c6d58eeb1bf922de45b8fbc869f1acc1a74d1b9a522d624adcd1b02c605847af495192a2256c7c85145954245bc55551438b16450a75ad6e11d6935be5008d6f15894506a468f1ea14356b45098be316f22e3c5f687fd17ad3fae7f585cd0b9e42827f5d04b0b9641527d7d0a7213a103c7a54fa5a91a394a77dc6b504e9394e314862b01221c6a714c63b05f1374602b8b969b5340ac79b8265208136965fd86e695172a2c31d8a0e9b4300b400f812c93631ad44d84d9b806e00d40014237844e08a47d74231846e08c26b7c137164d35966cb8137189134feb878ead0e2534a658383e71669344e55a8137161534263f793f29a07092c5e442319ba238a42a08230846f585411b823099fb17bc66cc5851df5333eba6840521ee3a6cabb4523999e42f228fc5231aca147c6b74ccf87365aa4a918051013a02fc07884052225324e2928da0984f14c45d44bf38a6214945d64be98a62149464d4bdf8a62149467a4bcf8a4a340a5dfc52f0a4a366a4d7c9e50a4a26ba5d0c1911bf92e562928b2a970f4d9c7918ea0934f1aec35e8d1292e71b643894793850a1b9a0a5c6bd0dcd003e0a58ac1001e13ec3c948c7ae42108a42bc52518ad1e4e3c9814b001e13d46154793829602d437996750c6a2a4a171c8570dcd09be3c982de8297003c27d826f0296003c17188050b4a18562978da485c7052c35f80b505c61b9442d88650f421ef430a889d118e333c5f48327179e4312463c1f12a3a2b622d2d6b30b490b8e171814b001e25cc1378ba1016a1afc6948c930b4a3424463863b2f3634fa2d2c129134d0b8e0a586bf016a169437288650f7a185444e8feb05c657922d2c14b0d7e02d45d08cfd172909be0a586bf001e02d435885a50dca216c43287a10f7a09bc5c38bf3177e336419390c5079a2f3e1318352977f14bc2788da8970f052c13785a5001e2efc5c384f10a5e2c525dfc6bf016a1b9443287bd10b61e8431f8d7b1c622e2c23683271bc241a41aa8191180a0784b618bde970f052c05a8615113909be2d2814b168e1afc05a86e510ca1ef442d87a1170e09bc5df83271bc206941aa4bbf8a56333a5c3c0b50c7e2fa45c5897d83e2394a137c6bf016a1b9443287bd10b61e841378f688c2b1bdc56c45a582960ba435f800f016a13d4684852f1729165637284df90b621744118356864706946f042e58fde16920a5c6bf064602d437288650f7a2164867885b0f42052c379800f09be13942ca8bbf05ca25f498181f117de2e1c30a974485cb1b5c55086bf0dca218c40e82e4977f2efc5c082e383e20b8a2cac6bf0dca216c3d086f30b29185630a90c485cb07c417296c08c2b1854a5846178c6a59d22cac6351eae5e5444e414b829613ec007414b984e1afc19180b50dca216c3d0861702963e9435f86e510b61bcc373978b0c6a45042ca81f12a3a5e6c5c645958c6a2f3c5c3847b0b2945065c0951f177d052e35f80b50dca216c3d086f3029618c444e8fa5af2a353e6f081a52a39165635f86b10b29253e2c5894e8c2f309c19186f30d7e02d4aa986e70d7e02d4372885b0d6218d43198d4f17562dfc23d8595923e185c2ca4f67a6be1c52772c39b1b87089c1148016984f13d40074b5793ca4f7a0a5c14b0c6a2f9ca8f8b8882971bcc44e8b570de61ac40a583271c262f9a503c5251bdd0c8e00784fb0645269e1cd8cf3223e3d9c25643238d7e02d419148ab8de645121b5c36b12f2269a3a3c6350c66281a178c5251b850a063058896801f003c560800f13fa003c140800f15dd0a0605a82f115b109be553872915b1097e1c5966e801f003c4f4800f016a22ac3a388ab001e097c05a86eb10b61ac4bcb979b1565097e05a826f0dd621943de885b106a208c37986b11526)) (q (ReplayFast.packedGroup 6 0x31ec17c951f177d05260a486eb2cea216c3ef8c7b144528b637a86f7232614f4a9f8cc29263003c5fd8931142f1ac4896885b1006285ca39883b0fbe31ec17c8a232a3e31648eb8c4c942f1e8400786b1142e20ec3ef8c7b14462efc513cde1224a4312511cb890c76336a50bd7951a0a353c61549318dee05243728e8710ca1ef429e83d907aa443a29ec6f70dea46445c28c8b12a632fa17cce190c762f9a178cbfb05e2334463982f919010e86acb83a119ed0e7637a86f723222e1464d8c8b197e0524229839c8293335c0a44483999a5b04647406b976e01ac79f95971766245c3de8ca30dee547424195d480d707fc5db86b1126244b429e885b2f1a01ac520883a92631aec28f8a168a7b44b443287bd14460e865f98f4917d224c461b42f197f644b443287bd10b21e6442d8c2305e25e3429e95d50dea322a178cbfb05e2575437a86f7232228ac5c28d61197d0bc6358978f0a5640cc1788a690f96315a17cd12d10ca1ef442d87a1144e0be45168cdb1fa62e2217cc2f9074207a4a8e8bbf96e218ec6364a2798b6353c650453d97f61ac437b95071862348469c853d1a2e0aec24085851d3d288eaea86f50dee46445158fd317091e9636b97890ce517665fd86e510ba1e943588a231932352c2ec8ca894471e0464d94f114491e966a38bfb0dee3ada349c7a5176e1a4c6478c1919b62e2479d82a1270a245c37a87bd19820d4c2a782a48d271bdc67886928f4b003c2af87a5145a30646568cc10d7e53c23d2cc1f177e1bdc34983a114461e948e54a23874218ec8ca8b710bd22f72349d5d50d7e1a4c50c8121188524c6193961090cf2edc36d88670dee1a3c34c8917225a1ef442d87ef144e17d44988a22944f32c471e849c9263289c2fa87810efe2892433d50719e91b6e6208d850db61bac42d87a11a9e5a6a2afc54f1262219c2af4cef99de1e9467c86f70d3244b46588e3d278133e66778cf58f4a5752677c00f0bea541c48b86eb0dea1bdc34786990f7a137c1bb8a2319de289e5138fd3170133be2fa8467221e1dfc5154a2394461dfc6434cd187421f7c668863b19b638647ef8c6c99a32e245f38fdf16e131ce00789170f7a328c37b96752baa17b435b86bb0d7e3e446344c2387421f7c31b8c230c7e07cc6394ca3991e3cfc66d87ff171132466518cd1196205241174c7b8c6e56346078c73971a54745bb4c718d761afc6348a178d1e1aec35f950718e51a4e371868f0d26285a60fcc1f1a0e048451e4c1f8fbe341c68f8a3d050a53c2607c1f118450e861d09176976733dc6998f3f1a4e30b467c90cb08a653aa520c6f519ea348468e8d1f08a617d40f58e7107b239b250bd6752baa1e1c35f8bb28fbf1f7c31d863f1a651f7e5d18637173901ae5208a3d142e28ec1d085f50d7e01aa3c8d5c92bde25ac3ef879118f631d40f48c908fbf307c67787de92d728cc5098a1f151a294415d824b0a6239dc89e48e9801e1df4607941b18e231741bb84ce8f2307a41aa879f0f6a1edc0c887a12e8a1e747ec8cd50f2213643af8dca91232244474896aa3b32e3c5098f7717ad47565418c6f19ba3ddc6ec51d18b26579a63eccf91a4e2e7469b86410a521bc463e51cd8c7a18fc5d751258492063c09a4eb79de25752753c641173936066c0864117f1358e19a8d629c7335fc5418e391a6a3a9c37882929c97263431e863f1c5658dc5b34e2b8c7a18fc5c94d578de2384a374d5d90dca1ba442d96fd0fde355c6a54e018e3643626a8d1c7148535162348a34827f003c6a08c33027e191436294c0982359cc3da87a11d6e5ba2441c2a113ae474cb1b864918351ca6378863b054220ec8e997908cf3350433c8ba4836306c471b8e4b0d661ca20d8c96d1e5606c471c8d45181506c639486b3182233745fb8d350362220a394c96d13c63cac7158e011076214c38086c10f361ed443e88250f4e45d49cd8c071a8631fc67596d90e5217349ac434b9d6621142999025069619246a84fed8a664092700c6f11a7638fc63a8fed17fd36be1bd912505dd1ba670086e91b5d46d68de851ea3671b9442d91b30dcd465631d9195178146ceac686371811465609083a0a163015c027823e9c573a9c7158bf6a0af399441d45ab9e0a16aa09fc00f1a8230cc5d2813f19293fce6dd8bc9196631247ab8d0a9f23164c31490df0bc53d7e39183d7047d03264a880c902be11126a2d61b1a893d163ae8339042a25b275acc4f23663102753cd3518de0cc471c4e93885a057c7494e2b9c6e3a5c69a4d25951e290c7a28a1298bb14947158d2519960c9c62e4e2b9d4e0cc419b8e2a9d4f478c6144e5799d631fc5478dbf0f46383a6d6ca831b5a37fc66e96cd1a6938f665881211461303eafb8c0e9bcb46d45474c839bda2a4409b8c8293c7278c603863717ed256e4ad8eb51d4d20ae35582de853b215414e882a9b7b3c7cb478680984718fc31b8bea89a75d3ca87948887fb5a140aa84d302ae00b408b8517019e0734a8483fc94233d7c8ca8a10941b160c8d343a19f2218dc506431d87420c72607cc0f066e0cc46424c0f981e0cb46114d2d99ba092c5fb4d03994a33fc61d8bb91eae3632677d65119dd20ae4158e3c99ab36ec6818cb2991336f4a7d94fc98cf17342e5905698273d4485b840f2161126642a934b277e209c24c489199aa) (q (ReplayFast.packedGroup 6 0xa7234bc697115916aeae48f05198621ac2d591b11a0624747f94c5598aa170c0468e98939b318c388468b99c6381c7748c7487cf35ec6bf8e3319ba37fc44d819107ce1a2a4c2cd351c663374637898517ed226e6968e32893333247e19553176e126444d8e1b1bfe14d46ec49338dea1bdc645489b9afe337471b8e1b0dee481a24ccef51f862154413889b09324e34499489b9dea458a24ccfc310aa209c2d984992ee6226a4bdcfd5286a44224afc1ff1921240e36c830b1f2a1c4a0ddd19d2b9256dc0ff89610cf207a466686b310d633e441981bb012e36446c38ca502a23632450c9d912be24944c588a1136d23b6481886a915b1bd437b86992326326c6d78ca8869f22b44af897b131627344db853103d20d3a247c48f22a5155e9158c991e2113ae4768a4283ab155c9a8932903aa4b8a175c2eb09d5250635a8e12856702dc06182b3026513ae765895f09d62502268c2bb0f4e134268ecc491b762f247ab8cb2951334649ab8d0a94e32a3c5288a8914ca29c453c8a8d090214d479c4247848e1c42400c1ff174a30cc4008cfe99f32f5c5f1952717d9324667c8a42900334646a880971e111d465bc91d917d915de47585190cb65b0a28cc54f1d36146418285150aee4afa001c8ed1e0a07a400187511b3e2f246a98cb321aa0f9c0c880971001000e09080031922025c8d74c3b9aea329461d8f771ab92f7e5d28c3319fe346464a8bdf1a46142c6a04d178af61c3a476cba519fe23b46854cf9ab32284c528902d14f132360ff9599191933d669a8c6f1bfe17a466e4a3f9c8a364463f8de9180e3d24707850b19d517be64485ef19c634ec70f8ddf18ea3ddc544467b83fe3bd4677867b1b22301c51f80971e6133be0ff86b31e7e39ba66dcba519fe348c64a8191012e3c9266bc6a52e2533466a08cff1a3235446958f071a4533366bf8dff1bb238cc7838e1a99871bdc3798ce68cf3350c69a86791a7531ee5d28c331a8233fc68c8d23012e04dc1f38f12946745b43884a1f94f231ec70949df94662a3c5098a1f14863cbc5464133915a25ec49289d90266277a660c3d5268532266448d34995b0f642c04551a52615449304c93948632546918d0b1dd634aa646cc93174931ce65687fa908f2ee45ff8bc919fa2fda3fdce9718e648aa33dc67b0dea348c6fb8be31ad20a843e7c4530f9d19eeacc883b0cf61fec5218c331a32348c88c8d2a8bb707fc3598dd91e7e2a0c2ed8c6e8cf75664380883b0f7a1fec423867b14262de45f18bd722322fb233dcc8d0cf532fe6758a8f1a8631fc6f48f771c4d32ae12a9117019a03446554cb19d2e32b66518c9899573d5438b4ca383d231ea650cf111cad3266380922b0f7a1ffc5c7832716f1324e67f8d51202d32465d28b8f14262de42f48be2991b3f4cbc24c89a3aa386a284cf110a11233600f86a3119a439c3148c810e29321e0cd81d503ae1c4a642cf670a2d320688b8295068a00bc79a4c7b94660c9c50f4c7383d2284a638c6410c7636421fcc3f90c4d318e946870e98b73a8c7b78ebf02be3e7a62bd523009e47d404e8423017e4cba621cbf32ce931066009674986f0da49fa4bd38d4e189c4c197330e1d2336b7b8626900b5ccc38a474180fa120c42d86e5282e1a3c35e87408a3f59d45e98805119a147a09ec6e510b61fbc411923726b237746c1813d1b61308e32d83e0983f35ecaa98d7d0d221af435d91a71ba930662ce94f881575e74055498d931a36025f4ce53011e1c6c830803097832f0433986850d465a3c314445f88da117c5ee86290d461c44bb3870e97bb441c88b80cd178f158c38a4bc18ce60eac7b94bbfa332375a5dec71b17661abc01790f497671c6c0188ba1a86a189a1c4c389286a02b2520d6ff23261b9c35e86bb1ba9258e4f28e009263258c42c90cf10c21c9c29789308db71b6c37548d3a0be455ca5248cd8d7648da26fcbb70fde200c46688d30c7636ac6fe8ba109bd234e5e08bdd28de06441bb92e507c602b2466c8030fde18dc31f8867178e2f8426fd2e528de0f8c1bb80ac890701f4358882310761a5c37b86f3211616bc6578223119a02e2142c07d0d62120ca0b86e50d221a3c35e88531baa364c41285af11a60a12241c07d0d62216c431883b103a1bdc347882909be3fb424148298d62216c41d86f700fa29a45208c8d190a323c4148c8694d31a3c37b8c9119b52906358885b10761bdc431881d00fa0b0452080b9023e0b7c1118f69193a187c6664a419956187c64c4729979e1de4a128729144714bc64949638a5e37046448963196124c664489d717022f0cb1f8bca90572e8431d882a90cf18dc31f819117c11b6e36d8bcf0ef2318ca1247798a5e14945de46fb8dd61ac45db8d470db7217442986f50dee46446458c6317091a4e433869285cb003c35886fb0db6157c19186ff0fbe0be4638912d10b6219442e87a10f7a0b9448f8c6d0ef22dc248fc91f064e37841a98263105706445ee42e58c6e18fc5e38be105ca2dda191c00f0db6157c4159791187e2f3c865951d10b61e84191482b98e2575236dcbb70db638d237dc6f90df613ec3498cef10cd15965db95531075137e37283f7277a137c1118377221e503c8fa804f1056189a0a4c00f12621594a398a2d02910be651186370c7e2e320a4c14918e244b4aea885b0fbe) (ReplayFast.packedGroup 6 0xc9c6f081a526050e865db83a10dcd0c8e5fd800308ca5d0430882af09ea0c8ca1291910abe1f7c61c455fa322509437286e710b6219417c87a10f7a157c31f88671bc22dda2afc91f18d90c8e35886e510b60c8c4998bcf0fbe20ea191c6e510b61e842af83230ef21b9c37a86f717090c8e1508e7f0645157e17c8637105618ec6f08b708aaf2d0458c8aab15ba3d0435a863b13b913ae007858d0c4e0f8c2878bfb0dca216c40184eb164a2ccc8608b3e8a1f17b476844eb97f651cc372885b10ca200c3de853d0dce18ec5508a9f153a475c54a407196b22d4c5558add1e8201c222fd5530dca216c43287a110061ef429e86e709d6117c32087a317d607c45d144ebaaa618ec31c8b9316ce2dfc5d58ba9226e143a232c2d7000602342328391112e170c1ec86a30b1e210487b870e88cb13ec046800f2b5a391c4b08bdf147e13d44d486b50e0221ac2ab87a710661a2c2328d29281511960f88e22811b05d41ea92f480070234001831905be088c27584650ff60c0489581550abe003c64485db0b56402c28045ab801e16ac2428cc11eb657ac1ff49df86023e923fdc2df14ae11962a7846506021c34abb9423257e335a386c4ed0aed11962a7833d0a2a5e6c47585190aee52dc23296c289d70c6416f808d0006290c308974109d633bc2af800f1c621c3465f455f86021404aca8fa489d70c040aa854f09d6157c4ef44eb86020554ab584ed1f862edcba0861105ca3f1c7438f0509d61fec6f24a4386320b7c0468a4314af22cc2804a4386320b7c0468003067a153cb8991971486277e00789df18c65b0c1ed8ea494870c6416f808d00060cf42a78c852dd10236046808b016e03040fd83190edd281e2f6928f016924e66388bb90c72301a403cbed1ba6334c6fb8e23100e35d247fc52b140d1ff659a8b27158a1ff456e47f59992374c6fb84810fe92336acc91b52b2d1fd66328e1f19a6386c36482bb1e291e8e22f864117aa2f8449c8bea88bf35cc6b390c11ab50ff631d86391531000e18c82df00060ff428043f987f20c0489587a308d21a148d493910856016472943f9844e1634b74845f07f22f721fec31907fa22cc180819d0fea07fcab5876e9167089c1148805872a005a3facd4508d246a434247a38ce62f0435188b287fb07fc18c87a307fa003c6618cd11c8e29c451f95ad03d2399c63947a384463b94ba0861119de0bc4ad689e3104d0ff618c956b07fa0c04ba08611176e05540ce87a300963e923d1c2af03fe337c4fb8c191a4a27cc349c52b02950ff6113822926465ba400b94b91009000e18c82df000600bc016912b0b1e5aa41fe8cfb0a0d0ff6001831905be00b40ce94812ad60c643b783ef0af63dea001c31905be0ff427685070a12000c34982ea8007003c8ce956b00051a4e1ea8cce8a13182caaf4507801e26a472386b50fe90ff618c82df09da0ff42c6859b045601640288507224e2f02283c8ff047e1a4a1fec4ed06320b7c45983fd04560c0402c8051092a1abc11f88cc87fb0c6416f84ed1166117c1fe897888bf2f0422f86291eba441a1fed32307c60c64544928f0bda323c1fe83df17ee11e43528d171d4a160452a8c190a66141c52b85090f46290c35a863b0ff5141e5fd86e510b6200c28389f4991f119c1d54bf787fa0f6408e819b03965b2a544c3911a2a2012506c2e511fd24766d3837b1ae90dbe16f86af04462832195ce3717ee226c70d8d3519ba31bc0f8832a85f7164c17d951106de12523facc25198621c43fa891d198630943fd8a888bd3339c5608a8d0bd2382a645d1af14a130ee67f8c3b14a11b2e365847b0b0e213a63ac48520162794ad98dd698933cfc51e8d1f191e5b146834c198dea1bdc5154bffa8a218c4a684a839b6a36ec2c48a82951f359452b4a839b6a36fc6dd862f0c864432412cef310a6463441291a119ba38bc5fb8e33054201c24d4ccb31892342c5e48dbf19aa3c62070ccc901c2466a0fcc6d903f126866d0841918310bae1758efe848f0b0c1238ce085d743dc202957701a23dea123c24705d511d6893929908ea027242accf51505175e664811910a6175c43848279992215438088270f4e2a3a4c2c9a900da26823f8cc370b8508167e189e310aa209c1028d351a764e346a142059f86278c42a882719161c043d387f1130a2ffc71f8de918fe4d6436382bb04092ffe9c68c7517fe387c19382a122bd26166378a271309322e6718cdd271a33aa3f8ccb31892289c68e45d78fe220242eb8c8b1dc2372ca5d8df69917365c6cf91d71b4d175e6598cbb2976334a268ccc91c7e37a46758dbf1c6e31fc2eb847b09a12a3e2eb8a8f2c5634d2547ca8f0d15175e6758f1118fe175c7074a8fa71a33746378ee91bfd2a266a18a8f03d2461a48ec91d151130ce20290f722b5275635589d5073e170a3a8c7511749244e48989cc91ff278c7e18cc9184a32846d687fb186634ec64a8d0b1a1e247454486c90b0a23fa3fdc55719461fea50fca1f03d2155a2f7c38f13c613b46448cbf0d6617bc64584cf0e1b277c3868679ab4619e2386ccc30ea231cc0f4870d0a56388c3218e1e99173324ad690a1107632c440b8d191aa234ac9a38d2298c70fbc7bd491d9486048468547a396f22e3c5e48ba514262f8c19387a2915b52241ff950f019e4ca428b429d8d66)))) (q (q (ReplayFast.packedGroup 6 0x4a4b8883a10bd1091e3538d17048d0b3e0a480030d4e0b441028d7b0a461ea451f800f058a1ab47ad94b7059e04a417245238f460b4600189830a16000c4c182c30d561a9c6558628840b22bc0014149800605241688204845f4cd429142058d56537a0a4c00305a205240018205045d1196007882b17bd08be1178a3e873326a418c422f801e1aac2e1831d13ca2282102c2c505861aac0ba83991f1905260a482d10005052600181491306142a0a4c6ab17a605d205cc0b512c251cc372885b0fde1b9cae58eab293101ae05a86f70de602e46574003840a01ac0a48a4302921194001811f040a01ac1178ef516822c1c56e8b4b1d9a2c62117c00f043e08ba23ac63f0c823562232c14900d60814232800308ea2774bcd800f2b92046408f82e5024e048c66189851d3255541138a5688eb047c2ab800f26762fecaa983fd08bf44b4aea885b0dee1a643f7849d15990ff61fe8aa90c822c120a4c20508ca000c094971102920bc60ff88cb1ade3e82172c75103fe5c4408f975b1876257c40081e9012e3ca20a4c00308ca0814035814905ca04a44f2812b024a003c5fd821f11ee2efc38d86290a66156c12990d10cfe1a142f6829905e2117c67b86e70dee2b2222fcbfb0dca21943de88cb06b50bc637f82f11c56349c79f87ab1a210bc637288650f7a0d6c79f81f123990b964f282818256049474c8942829305243089741142e04a40ff9109001e0fdcbad8bb71d0e59d47a581ab2035052615789e5024a04a40a4800f1986391c65f87510502270c4bc8cf28503047cbad8c8d2b32287c1508e78829327945df822701c30e540ba406b840a219c10284650006047c03580e12e823f0c140814913c6175a140cfc328e62edc34b8da50bad038603582050006047c140812305ca0bc40078e4701c10bc693f948112f21462172c06b040a000c08f82e5127203860708b1885cb081403580030502048c093800f17f6163493f8bbd05ca089c313914d07c6117a172c8ed26990a0603582050a0101ae102800302520a0403582f10bdd01aeba086112eb601ac33d428180060a0416e8cf28503000c1ca85650a1508160018475040a13b427d854f2e9e15dc858812c840b13ec27682812e82184423a80030a9e5d3cb88812d009e015c11f82e5040911d627d8281000613b450685a52162557c1ea84748b4b0a042768003083228346d08bc10a15160600488b0850313ec14044eb96322c1c7a08efb15550a0600184eb05ba33cc28c82810a9e5d3c09684670722013c21542818502141a28cc39102e913ae00184eb0a163db42a7884d0a325d3c27685811b420f641e789790b81159616e817489d7000c16e808c88cb0b640014415940256b43fe8b4087f3386c0f88d34874335bc5558add04963ee2191c5250a5e2c32102cd6f160e3c0c555415982ea4bd41c885ed06ee2fec372885b0d62554c2b2889e8007000c19182df0d16105427a8205147e0c041fc88f713be156c0258159031a3e4c92d91210d0908167e182230c225d041d0814913c604644138e8704090e86ba086110742105e58c8b5d160e2d4c5a5868d164d0e86aa98bb717f63a1c373439d97f60e741d04415882a5e6c3458415082e277400795c9001e1194555441789ea000a20ac68b06460b7c00184150b4a105c111807115e64cec3bc4417801e4cec27544158d16000c27a841512722d745a08b0715ba2c6457981f10dee26c220ad5530d62003c5fd932307c610541bb928f0bda1b9442d88630fba207420b8565079a2b4c565861f15b510565fd95530df20ff444f85f316022c4c59d84151645227e37286e710b61bdc34c87ef09362b3237ccb17042a2c922b2c6f907fa2cfc5548657160901c60388b5c8647000c19184fb0aca29a410f800f1de6330c27a8fc3113e11960078119198611945794a698aca000c27d84f5045d227e5bc8b8f174a227c5f64a2d9ee25274342422faaa608bc3c0cb4b164e2b745838b1908f61bdcac4422f97f61e04896886310ca20743de82a516ea2b84575822f15c50a96b6081f10a660a941aa478196722bf4587961f0f0115960018323145a159252bce9919f528b627d8a2d0b4a290e10f8a3f801e3e6c5ac8af31556046431a8464945b13ec5168b4115e62b145558add160e07c437b83270c821e7c7098355031e1ad43dd8b19103a3af4a454a2d801e27762c696e913ba182c36849dda20e525c12a4565800613ec4ee8565142f278c41845658aca5d045fd8611055e13d450b86f71cfe2b6c56482a1152915965db856510632d045a58af315ba3d044184565ae822fec372885b0d622edc27a95530aca0f345348acb15aa2b3456b868d159d277600184fb123e26a600784f50aaf2bcc2ab8b5c882f2b845788ae9082e2a5a48fc2d7011923b61ea817486470c8c34588678e2a1e8a415c00f0ef11c5623486852d0e45f42b1871505224aaa3fdc6810cfe5a1c8be80fd250a2f1a3d1c50b0ce61a8c314862719021c5422596f70ac600bc06682548a17003c5558b350a4a142a3bccb3516822c9c29a84d08a172cd45ac8b27158a2b742858b0689a32cd458c8ac51caa2b72232cb5916322b1456e824b0d6a23b2191c00308ca0c8c3458af309ea155c268468b89f6000a191c4652e82000c5fd8323145a0e8427a8a168bb71f7cbc686e68b57) (q (ReplayFast.packedGroup 6 0x2aaa176c397088a0e4c28083cf07aa0ddc001822f05821b64357867f0b065d040ca8fc306460bb46d689e319924f3a176c3230dd60bb442d84df10461fbc2d6850e888b0e5c1ea80030db20b041b48501045e1abc4269753246600743a8859d064a351c5e097410df611121cbc4ad00061b6434b9155045e0e5c11587788eff02ecae9477980064cb417994428ea31b6418886cba3be1c4a34bc4ed095a43b41ea838f077a179411786970cfe0aba34bc1ff0d025d045db88cb155e161c73896748b6b59e4388422f80060b0436c86af0b224d947d6822f266e1402230c8a11ec659d2117c003032a16d4aaf8003058208bc36c86af0d2e0d042dc84ad044615542c689610b1e4d9416b865f00e2009423086cb1866108a365c323016a310234bc6d9221508be2da80030aaa066c16086d90d5e1634aaf85c506ee258404782af049602d4375885b0fde08bc44b94032306002454d422f816a0abc2e2822f1bf2500c0049505153116d6001855503360b0436c86af0b1e163404785ed0b6a16dcb69860b07b230cc42882d19a8e30044b082cfacea092a102cbb7040a0b4437b9507059d168e2d18610811f023c1acc0030db228ca129d4190a1a4b3a047c0030d16023c24281950a01023e001868b0d2e437c36c8cab003a00ac0178253092a129436589bd09da1fec36b808f0e4602748fa8358811f023c21589cb0df30d0ca2146d7ae822edc4188bb70dab2abc29e46cb80061b6436583c911491b2e00186d90c2213b438a86728d2f023c00186d90d26084419e8caa8d271aa4346c5c307aa16fa345c6d92e62510a222c2af1e8239fc19d42f185e2111233dc9ff08a627ba30fcb590de60e822bbcb590de615da2f7cef30b4917ae70d8ef31a6a1f6471945e9a1a21a122d2cb5916322bcc5a086f3128113ae5ac86f309d5161e5838b5d15e62d047a087ce86772aac58c8b5d06762bca29ac939160e2c645ae8b35168214d435a86f5240d15de5ac8b4b16322c9c318806c8063048c093803087432d641d08b4b0c62469a29acb35164e14d45a04551ae4218aa287cb1128de2cb2264cb1915562c1c68d8b4b012e0dec7a94201840243c223ec8712a022a0a109c21325650aee007902f19862b745628b0716962c9c58c8b5905760dec36543bfa05e369c70d8e231ba6247444442479f8633245628add160e2c6459a8b4b048e2d4a1a2ce31068a2d12168cb4905a22c12102d69b0409077636a94192bce1c442f081dd18690d1635d80b50dcd091e2c2847d0d920aec12340cb9f86032c5a5433b8d6a3a5a0b4d5492de1032e5a98b0701962c62001c0032f1216940018169242628fa0b4c16900061b5c4e6833b068a0a441dbc4690d090db664a8e1319a50d1636b8672852b17b4bcf80b515ba2c645a08a011dd62cd2123c37b104105a60018169077e091c1a2800f19862ffc7888d431c6e1acc70985511c4d091e1df8003052a31fc6758d430aa2091a14ac00302d20db42c586d7001e37ecb7482950bd50db61df816900060db41db8d4286db0efc0b4800306da0d140078cc317fe3c4471b86b31c26484c71342479c4e091c0c7819126a2383a1b6c3bf000605a41b6800f16b90db62c586d71bf64c8c1b685ea877f143c0b48003076f003c1a2c5931bf65dba14ac3b7052a1eb41a243b7876e50042c986d7077e1324a988ec1045227521b6c3b72df105a60b4800f16ba000c0b49213001e0db20b4c16916ba05a4287c58706db0abc5558b41158a2b747a08af30c760c9c29581f11022398c1b68e7c82d3161c0b486b115e22b6c59f8ac30dee07c41938e132606143c1fe41698b0e000c0b4863b09b615dc2f984e915ae2c4c4fd85c18dee08b22bbd0fd0c7615da287c50f2e81169626d800282d305a454b8a93152a25f4550458789c2000a2afc4e513fd134670d8c6f1bfe06441238d3485e3057c4a842ed85da1af4567400385e2000c36a84d112263c7c51f93ed283207741a282910c0a494a268c2f109a228fc26882f10006157c08c86d50b2637ec85c85eb0c020ec42c393390f01161e2c986d50c5232ac1299737005612522afc00f217217b400785930abe4ce4aa983fd2cea15dc37b8ada8aef59d448b86f70f7a2a54564895315a5157ea39853d07fa54342b287df1b32157a2b2c63b0c6e2a8a29ed675122e1ef429e45238d520cf42e142f18a46000ca0c84ed09ea0c6475682f08ab72b7459a8d6f03223e622abc9e50b160c7486c44d180061b542688a330a46508c643824b855e2aac5ac8add1e822cd412581911fcd148e268800e8a0f2ce43498b2089a3000c36a85931bf617ac1e490b88743161c2c48b44840b081456a42ed959a27ac176877e8657003cb5f8f051632550c35a800f16b22d4c562888515b90bb623e8cb681970dec06542d1962e2c944788b50859f1bdc5888b451692252457f4205959a2b5c567820511e22b2a123c1f10f3d081631e8ce482932cb456a8b2120122ce2001c0030d5a0b3c102824705da000c0a482cf040a091c38a86ad05a20bb64e18e0d05da28fa168c00f06561acc6618ef32b5a2cd43fa887110122b748eb8b26848f081400782cf00061a9c4c18247261e0b4c68b8ce12aee2bcc29984d0848f000c4c18205048e13ec28342478006260c0a48205001e2bccba086110586096c1678247023e) (ReplayFast.packedGroup 6 0x65404780030aaa4ca407f82c10db204cc11a8297047e38c4117911503750a5e6d085930c8e53e210ec5010006087404741bb9f86092c05a86da81ff04cc2808003058208d40dd90df1e3e023c09980fe847f162c6e885c28377000c11a808f0266106436c82c103763c7c28086d9083206ec07fcda1032a43d49b280fe8377095488b81ba846b000c047813308323eb4117c003011e04cc280821d8db20b042aa82b521c506ee0dd831083bb16346e881748377033415a4199a4fe25e40ba413380060abc047812b024a1b6416084ab094e1abc27681330b2656cc9b28de3043a08ac0458091012a066421283d90b0106664f282ce826713b400182c10db2023c25386af09560abc095812502661844ba09279033246148bf81dd0376009c014859c83bb000c36c821d055e492c00483c1228906ee001808f094e04cc160812502560abc27686112e821b6493c819909561b6437c94430682272c89883e1013a02fc1b84199976e5d6c08f86d903320874197897b0012310c0dd4199976e1b64357871b12c62d5cb4f9675069d04ce00184ed03fe0b0436c808f094e1abc09581250b1a3a6410e8091012a2794b598f6316ae14f415940cb804a00a424a40c9816a2872047c22f0d5203240998501090a0774244819d0006023c314849f011e08bc35480c90266140424281dd046a18a4a868489033a032c11181990495077630281dc846b08bc0998501090a023c0648f1f046a0b3c0014235845e04cc280848501961aa404788b312865ba404a8f6316ae14f44504133819604cc180912b045e000c2768195092904ce064950d0192272404796e90006065427686d9190e127c16840c9845e08d42808489094a121424380cb04461aa40478003058204cc11f896101920da4680974119de066433c95ad10490666718853d11fe436c6f940c992c206740ff82230db255ac2018d7b05e20a5c4e993a929ee1d4419283430b4223340cc809500fa43448ce83e70d66201c5838e1305d603244a88d3b0b960f2c49741999af6258467781990bd6336c7098806852f35ec4b097410a3e33bc33c9599104908fe047822f0d5218a2099c1ff1166250c04880952d3e5a54b598f6324fe2d5cb3a8132846b08d406580030db20b04180823f1dde2124176423f819608d41178301225613b424a4235845e032c00186d90d52155411a822705ae1aa4160829f052e0902065c22f0d52032c11f8501090a0bcc0ee42cf859e01f42c342f3845e1aa406583c90ef25442167c5871c621b5211fc08f045e1aa400180cb0c521a4c99686d9058215547bc84cd046a0dcc276955f01fe0b3c7778f6d0a9e270c24982f301a61a8411f822101363932167c6a90c52557c07f8f5f08ce13347bc85550db2321c12c898f093e2584718895b14aa0b3a1b9c0cb099a000c7bc8555011e08bc35486290d2613b430283d507b203fc11f8373084503fe0ca8444819708bc00186a9011e032c2808485094a03fc7128369072e100422e846b28860d0c852440188464dcc1f04397a49633121b4c4a50d52000c36c83d90846008c38740ff845e032c2808489094a121424380030d261aa404786d9058218a46bd840312c21b5c4e982f12bd60dc41cb83e1089e03fc04a807d21de56641f387130d664c7440340ff800608bc34980cb0a02121404786a90912121c31486d713a6129420182f1072e1b6416095eb06e235ec0ff80ff03320da48ce439787b64a7c34343698db20f844ad90ef0d950bc636c85ed07b20f7c0cc919d160e1c3c8ef877f01420322175c6b312c20db47098d191a7633fc6a085bb1a4506664b08d7b155e59d207fc961135a59d445040cb845e000c34986a9011e1b641608555019613b423384df06d20f5407f862918960bac95796c281ff000c11786a90aaa023cba080ff032a25847188199035b0c8c16740ff811e18a2065c0030db208bc35486930582032c4e9892d0e1a0dc4276865b01fe494c15680f507c248cc61b40ff8196000c047822f0db21aa42aa823513a60b0449686930e1a0664276865b2c5a18a42f683d507be06b424a802f0052007c07f41ad80061554117870d03321b64496962d0d52023c31489d3046a0b040158025003603fe12080d301460c4419280ff05324ad417840ff81fe07840d684c88197000c11786930db213b40ca80ca843f087c38a42ff8efe158c15680c513710bb616b94f6845f000c16086d90d5e0e5c280855505da08bc426840122aa1de438787111f0e154c3b482ff05e659e42ef85d507c108be1768003072e14042aa822f05821b6435784df0b263de49b384cd047f119c211823f1866263cb6144df88ce000c2aa86d908463d7c712823f2e420f8430889d3125a45cc0694401872e140400182c10db21abc426822f011e10042c984450c0a196c33f44458db2321c222849f80fa092a222cc870df6092a200c003072e140416086d90d5e2134176822f019624b432d8371145a11141f085ed080111161ef867e8803000c16083970a021b64357822f109a032c339911b0ea20c942aa81530802196c64382ed0e1e1a142bd829905e31324a31849f13da0bc457041ad9a8e50a44d386e510b61d8c1c98fb713da3a4c0d640cb9a8e5d0437d8cc901950bb611782ed0ef201643a242ed877a0f542f282ec87272a6c54e89e70ee6))) (q (ReplayFast.packedGroup 6 0x13ac05a814706de141a062c58b01fe16f2013c0230012000c16080b9018a009c00c80cb26ca08aa062c00900060b0404783132af61b6418489c501720bec4b085ed0046030c8958e31092a13ecad98fcd28e63ae4028836f2a46141c1f340c38c020022011c0090006023c41c82a902460abc06280c30476437c01181ad1251008e001808f0582002415488390252048c74680c5018608ec5f48e3121be065408f86d90bda17547ac86af0e1e008c045895708f206ccaa9842907a2109a0d9c9850f0e1b9c35e89908187000c047831310720b0406140d1a2da094c34540c58006023c18986d9028e0b040fc80091072034409480c502460aa45de8e8d1c62437c99481ba818b03142b1870e828f13ec04740d180060b040478313001220e4061c1712af501c64e5842a80130024274808e8013000c03881b30006023c03880d106260b040fc8839265204a408f80c32e8218449db86d9030605c47d183d3068259e423c802709f60024b06830313960dc41f08377028e04648c486151e1a368a0a3ce311f865d043a08cc3053a226c23e4009855e047cba08611176e5d6caa98009028e0a14414832f282e1e1c5e14147908e3362068c83902521b6406883af0e21034618982c11f460f4c4439678818701c400182c1011e0c4c0fc86d9043621249d482291f46030c06881470e2e25e474c8f5509221aba10dc003011e01c441c82a902461a3409ac21b1d32030c12040c98db20b041898171061901c600186d90582023c189830d02e2000c0478839044602e406484fb026a38c4ba0807121fa3e6cb7f8344826b000c04783130db20b0418481f9138a065c41c80b9019208fc27d8341220e04d45db9553050a105a11fc08f000620e4064912b2e82184405c831305821b641848341044607e44e2849524f20064025805100b20c8c27d9131176e290424c40c9811e0324086414f9d323d62086c0031072089c2cf86d905820c4c4e290c3029e04344cf40c98006032416086d9011e0c4c4e28839044e08a40ca81f9032e16dc7ac836501161dba064c00305821b640478313138a20e405c80ff044e08a406490c3029e16dc1ec86af09f61254a1a88411802352429a414f907208a4113859f1f9e3a64086c8e3117503fe2dc8c36819349fc5d940b989ea023e05c8235011e5e24001808f0172053c11f824b21be3c7c07f829f021a0322125c6d90582162c1398b971ba208a42e1423f811e5e2407f824b053e023c05c814f21be3c7c12c8301033a08fa12cc779029d092e05c9133011d0326a398e310192092a11fc3b5052a51cc718853d0495053e05c8235011e02e40a7823f06b203fc00197892426284436c8c87037508fe2c9976e835b02540d6414f8172099c04740b9800602e40a781b393a64ea20cdd4970481053e001814f01721b643bc84190b69053e05c808f00061b641609415043616d205cc19b05ba066c07f84191b4206cc001808f01721674b3886d909761c3a05cc0ff033602e4001808f0db20b0416c830d029e04b402b82138c1617120eac74713f906ce001808f0172274c7eb819b0db20b0449f93c30e2206ccbc4832524261c3c29981d503ba17a414c8fc305a251cca31893318920bb431f967483ab0b04a0a859b1bad06b604585808173066c16e80030336023c16081d501725d0471880ff1b42106412d859d282604344b081ac8173023cbc4819b03aa03fc04784e10832096c08f810d0426225c2f6824b28e614f45fe80b88427043420c825b180208fa0eac19b011e084c26d84e103aa5d041594213811e000c36c84db03b9066e001829713a6066c8838223011e3f5c07f86d905820bac180912b032e1d44192921305e2084c245825900fa17ba12cc96128e60e844b0947304b20ba4b3a425984b250a2178cfc3011e000c4e98fd70db21e949e181b3026a18a42f4870f0b060a6429982f105a336b46498cc928e6229c1688be285e3518c62496e305db28143ed8b9a85d7066c047829701fe0a7cbc48003011e0baca39809527f649fc84a846084b320f4b3a419b811e000cbc4829712e2274c7eb86d90582066c23482ed286e096421191cf07aa1a1a176c469278617a4069867f01de0f54215419b81fe066c04780032f120b043d2848f0ea20c942708d7b0b4a35ec6a4419b811e000cbc482970582525caaa860b033617141e7899f2d2a1db2168cb8f17925b345094297852e000c168808e85d70b04869819b09190b4636c82c105ae0c34261870e852f0a5cba0808f2f1203fc14f82b3a8e6284415942cf87ae0e5a159c53d10610a7e270808e852f023c0019789265a0b0414b94df0d52066c74a836b1d32026ca2183c906820bd42ae9332852f03fc346858d0006023c270978918020d6436c8c87047f3524125419b8db2393c0a7819b06860c4210ec5490d0104ce2dc84ac81ff136c047c00301fe274c04781330832087412082358c0a08be45f88a2843b0874099c00301fe274c04786d905820494095813305b20e2432f890306860ebc276822f283231d417f422f80060b0436c82d9094e0f4a099c08f0256049400186d9058204cc4bd823528324fb44b38343045e08ec87c84ed0ac508d604780030db2274c1178241094e4552117c00305821b64047812505b253da099c12b024a258c33940ff811e0b7409985010006) (q (ReplayFast.packedGroup 6 0x210c4354189868e0c64157818880b3016401180b9001d0166011811900f60164094975b0b8e00241a38319055e003c5df82071bf647cc84c904720723d1c83b8289044a08ca02cc023023201ec0958f230012003c5df8dfb0442092402c414f8c02053a0c4cf4112da41da0a7d2f52bd20e347ea407b804604640948155033a01ec0a741598a4a2cda0a7c12900120c642ad800f2eb602e45108319068e4fbc5db82af029e5a2c5f995d4829f28849f78c5d2ba901ee011811900f618049a64119804600240618e8d01a204640a4cdb7028f2884aea813d8de2032a093c4c506721d747a2893506f61bc437b8ca68233003c5db80b98c0a164c34086d10a91022e2fa8b5e80b32d7c57a8ac715be3c64556402380b2002437080230172022c068800914420d1c3708e592eb6047c04d82d9211e40e47a38db704da117a086c3472eb6055420c8319018a25b407fcd6f1f79031618c8347013640e47a383932d160994b47906a81170024370802300b20d1c046800f12da022ca4b814f003e015c29188ac817304ac86c871b12f5016616f83190172016406284fb0575031616f80b900b20314068cf050f010316004802305be02e402c808f145a0312065c6f715bd032643291490d01031600482df004602e402c8319068e026c06286e105be06240c5805b0e361f8431385131e41026e2628e411302118c3ae8987013623a41bd8c9e818b0d1c1bb9403013611c427d95531c6a26346a596d508ea3bc45e8409b898a390423183390eba3ad43bb408f811e3c140d8408f976e5d043088fc3068e2884372885b011e3a2c41d834b189d023e75a820480b30b7c05c8059147e00241a3886902ea0ddc7a28471078e554c0ac833a81170abc7a08739211101ae48f82de8047023c011806b023e0024370809b0116049c280409b8ac20d1c00795c912da0c6c74485d680e35a3c3424023804601ac00486e1011e026c03881270a16022e38d808a80e3047c00486e1025a3684024805721ea2684357858300e2154461185ed018a21546129543163236bc64540c59a8e1764374409b80124fbcba08bb706460b8c123408f80d604ac00486e10a161c6c86e402380d60024370807b00461424195407b82563a6425485c280d7067400486e105be0c6402c806b0192026c06280b9057601ec04740c980b2002437080c300461192035c05905be0c640ce80090dc201ac04d80c501720aec045807b8e3601ec38d8a2d00b503161a39403018a25b47a740c5a7de05242098aaf2cb1026eba0839d155e06c2035c05900121b8404d806b01870b7c05cc4f50631026e16f831900121b841cc84f50045023e35796830c59022e3578ba1092901c6038859b2d1e418a038d69320c501ae011949704b5016616f805189f60c62013c7530c5e2a2a011c58d0fe1002604784e90011006654b863515dd002600482350006023c00480230032009c18086d905820c4c4e993a9061a065418481f9032e1d343d4837102e205ec0a2805100b201ac2f6809521de0f82035c22300d6046430f406b844601ac234842b07c246a42d1406b9af6307c347813d21150166895805907aa0e8c92891a90edd0146001808f06260b0436c800913a6009c9d4830d02e200640118301032a05140fc8197043e55ac001808f06261dba013c0030db2023c004802310720b0418981f92652009c094811f0f520dc400c89d302e2060c18683d3276e0904a0e86a908e618a4028806b08560f8494c85a280d7000c04780090db20b0401187a910720c4c0fc8171061a274ca0e847307aa19fa028c20f1af6554c1f085ed0aee01acb3a40278f52153c475830502fe55da011c08f001213ec00186d905820c4c4e981f905fe1c3a00cc003011e00244e980192752000c36c82c106260c340b8860b021900660048003011e274c0cd8003019220e2004c08f09d2022c00182c10db200240618023011e1d1400c805900a20c4c0fc8027018a08f40ca80712aa6026c03e87808137000c16086d9011e0c4c0fc8023004e022c00480c30e8a0c040cb90df1e3e08f4062819501361aa4718805900a2049c7e18f870172088c2f0870f28860f0c299850d075e10940c6832f03c203449f483be8117008c06190df0006002411d80b90db2023c01380c5055e065416093650b1608a44a796e908f202549dd895706ca022c08f81b31d2a554a045c9572776025404582291f9e25141bb8391079e554c9df897f121e265c229873e8187002405c89bd0186000c36c808f0046009c160831303f227140cb83090682271c04d40c380061b64004916b017302e4001808f06260f5406186d90012008c01380c50bda065411183df07b2032c86f87450baa0144314870f288610ac7188533075e554c0c681e10f020346241881710b615cc37286910d1e1af48d38dcc8197030c1e480030582023c18981f900460c040cb86d90012009c184834101a23c7c04d86a92a21026e35792790a2e3834b7d85590136034a062c1290e9a155c9a1402780460b7401180271f0e000c04783130db2510c38783af031a15ec1004027804e02e616e8022804f000c04783130db2271401180090582009c05c80c522561254065801924f1032e00182c10012023c18986d9138a02e40118027018a44ac24a95b3137a38c44b082231f9a3ae402895230646) (ReplayFast.packedGroup 6 0x139452941d58362032c37180090056263431f8e2b00fa471443287bd00562dfc5db81b3a3a60a6483141b183622abc31e80cb00fa02363718009011906c627681b0835b18f40d641b181961b8c0048db70c7a01f40d6c77d032a0dec65a86f72a0906962c98ea0831314c4b7f41058dee2e42065c00f01962b8455988c5020a17b42fa85f1160a2c040c488a301362be4584887f15f90416065810515661afc57086e510ca1ef442d87a10dc6000c584877d280a06944258aca820b00ac03540cb8c7a032c2fa85f10209067604a85ed16ea2bc40c4809b15ca228c57496530de22bd2082c00f0a6200ac0ce80b98c261b8c00181ad0d7e06cc0d881bb11fa240488e8b430312041405c81cb89ea280a0ddc6b112ca07c446b88db033506ce5af88f311de066a0d8c1b10de24e120d8c09b223906b678b8ac7157e026c37881891576594c55b419d801e1b8c5ba8af10006062404d8af515ca2ba43789652819714c431e86e30efa000c56380cb1139066e35886f112ca0cc487281e303da030c439827f08824f5a0cac6b10b2a1a4434793ce831b35b43208be6831714bc61341898c0a47420bac4fd001105461cd8ff0829f1b0c14d414d859205320a4c28b0a71051e0738f64827f072ca4541358dc60022045c08b1699049e55185f5155103fe358877d01fe20ea091c99d1326262208cc9e5090a3a8207fc6f517c903462429343258245ea061c6b10d7245d2055c1db2915023e1ca89a2811b1df4065967480573a340154031ad0e1a12015c6e3001200ac04680310d19023604680c3011e034410980ff015504364fe89e713f627fc0a889ea81571b8c0048d8b0155034604680c3011e0e4406886e3001245e4055c6e300122c6c56f85c1140500c62c8858f062620e41548123006204d405540d18d721b8c0048ce91b6e034437340ff8dc6002467486b1238a216c42c90cf01fe20ec49889b281ff431c00c87752c7e18bc56c40c3872a05d4371802b0186388400482af05825b4c095812519e6170c351858f0b223a64276897b21f20304bce8329116222ec47a856720e1034637180090032034414381d481a348a43208acb065a2b82061c395134633cc371800901c2363c674808f018613646bb86e70d762d52061c02b1f2e0e54b69812b024a1b8c00485c305821a8c74c813501825e74a10402b8dc600ac0118519001d00ae93f800e8047008c01580c2818b32743208b888187002406180c51b6e136455740c580d65bf2061c98d001e2c245638adf0a621afc37b86e70bda474488e408f8bda4bd405a402b811e00ac0078db725ea17b43be83c707f9023e004802b189e003c97a85ed15be1bdc5639179113900ae070800e804700ac04780d1011e030c0158023058a0ae400480ff2b3213c406240ff801225b477a8c531e56031427880ff0d6631bc66e8d3509a20fe43af40ff8e0246b41b687a70a6656bc785831e818b25b41a38155063203fa047c0090056031478280c300461aac0868d3112da0d1c79582af1e82023c73e90e510d204fc6a1410d80123cac37e95c90b86189c1bb83e3160e061455540c580461aac18e85c2818700ac038c00916c101068e2885b0fde1bfc6a5818b29c21a6c23a8bab09420dec5e8402b80460104015805900e2030c2f6800f0d563be4b92862881870024015805900d601ec05ccb1b169a2c247348b2881371814aaf407180d601c400481470de2596203dcdb70ef901c6004809b223a313c1a38a210dce0b2c742406b9de22a8c3208afe80b313d4020c02b00460b143538009001e016403d8041021a3c7cb9286052de9010601182c3001e0024015805900f61a9c02088a51e3e36f41e280708083008c16186ab001e002401580590c4e0c641a382c502aa090c04d9721212201ac847835f018a40e482382091f0a01047de810307d21c8c0508ea51daa0354445868880d7500c062405980460b4c18c838504dd00ae01182c50586003c4cf81748047016403580d10012008c00d80a300d601647828f2b00560d1c4b6808f2aaa163427d8a3e811f0abc7a089391cfa43947a18ba5012e33fa015c0b9021600240158ef524660462015c00906320d1c085896d1f7a320c00d80a303120444016802b01865514ae4825b2ada134c4b582e50f2231ea035c059004600ac004800f00d6023c0938bb70291023e02c814f011e051e27d9552811f002402c814f004601ac047801b01460d1c04d8471031a13ecb2c898d262621943de81470d010636004808f0036028c1a3809b08e228842f686e70bda288437288650f7a13ec1ec8685028f0a64725835318f9023e0078bb7028e023c6a3406b8046053c091806b001d053e02c814f0045062e37294e110b611d44118bd105de2eaa0a7c0b9003600ac004800f018648cc0a780a30189030e0ee92f50c021b8205cc31905bd016601181250185008e011805901723a3406841199f860d1c18c896d1c72423c7de972906f62a3a05cc0590232008c6db800f0012047c746818b0de202e45db86948317313c4c68a210d6244b442d87ef10761bdc34c849d1969053e004800f02ea01ec093c6051b7901ee18c8bb700f636dcb7e407b868e288462781272391016608c975b00460024094815500f6053c02c8b6115ba3bd47958347063225b47a38fbd1d065ca404b853116f2))))) (q (q (q (ReplayFast.packedGroup 6 0x119c428839118d508865ae863b1555087e37288610e4e234a10dce492cbe390c2c4910c841f431c31d862f154d08261c5839f08410816ba086111e820abc102409b8dba026a102c739211907be35981ee83f30cb429b807b0322202a082c6f1020907d6b668ada83cf0b040c681b185be0c04a7b884927520c2c0cdc0cd02a505660ac8125094e4554a7b418d883205660ac96790cde53da0acc30b0612079c15a413f8de254ea093c1f5027d048e37b86f3145d03fe3278db281575a3405580c881971b1c324853b1b650326242917a818b463c72440c1825a4cb204dd57b021653da045c2c1004a0304bce889280f7064446840519fda3aca001c07b0dc6167c00786130006031402885f50be2022c78b8af111de23cc04d8b330a4a066c31f812681371b8c2cf809b2e8101460d886e30006014406286b327de032406586bf0dca216c3d080ff0c6e056441d40ff99da1d0c6f040cb80a21b8c0018ac681931b8c0018af48137164c99c4051819206c48e2885b0de2003c02885930dc6000c062859f0196026cbc782f9043603fa064c1b1238a21943de885b0d72003c02885930dc6000c06286b30b3e032404d82f90efa1ca462e8c791d661364b2385252c22331a064c1b1238a216c35c80c50192048c0c68c172c222a4a0d8c00f00a2164c99c807a80a31b8c0018051018a5764372885b0f42003c03d8af5158e06c49f791b30b56332a0d8c6e510b61e845138ade831b1b8c00180c5065a0822091c6b3185230c4606863720650326062812280a3014437886e300060314aec86e510b601ec2cf80c90bb6032c19893030436303c0c680fe819703140d8812281931bc4aec800f07ee4ce435493212e2a14cc0eb8eb303f24044448405181961b8c00180c50b3e18441a380c900a2385a064c0cb01921b8c00180c52bb21b9443287bd10b2433c43087270246305c62e888327362dca065c0c90de21b8c00180c52bb2167c30887df15620abc3728859219e003c1a386e718ba081484385252bf63482064c07b0dc6000c007854d26721aa499085331d66119c0d6910f06ee3d12062c0c500f655c42f885ed0dc6000c03d859f16ea447455f84690e9d031603d957101921b8c00195d90dca216c06280cb1b72087c55640cb81921b8c00195d90dca21943de807b08d203141109069018a032411086e3000657643728863103a216c40187ef00f6083c0658b6f16da48d426d81f107c64eb45b542218de21b8c00195d90dca2164867885b2f1a56345cd8b9f1732260477640c98dc6000caec86e510b6031427693ef0192288cac68aac819301ec371800309da576437288650f7a11a4062859f044241a461f877d1c823acc1aa80c90a66078465642218dc6000c9f795d90dca216c5e7958d152d087e9f7958c84370674ac64195a16a174482d40c5801e01ec1fb92cf08d2031403d800f221e0fdc1bb86e3000606b4aec86e510b2433c42d87a11dee02ec10d821f144e080458d852f032a18fc5c8421f80f6003c3718003035a34140ca807b001e1b8c00183f70b3e18fc0fc8ba684371b8c001800f00f60fdc2cf8c2b041e06540fc8b7a841f1b8c001863f158e077455d41ad89da06b2104d3ef183a308460a86370d7235c2102cba716fa5d442c9809a84033fb4a5e41f99c8259fc350418f831e5c520eec52b0ef9075607490e88377569ca0641b18a56215a0d6c3f7090a136c1c7930b2e2a075c7d3419d8a562e520c6c5250a562f6a091d1c510b61bc4ac6877d0c6e2dda065cb6f16d22db475588d103424d22062c46d07ee443c05cc3d51dfd026e8e2885b0f425a847ec407b8dc6167c001809b00f602e42fa85f11de202d45848ab3155e184c0dd8ae081731b8c2cf8003013601ec5848aaf1de21df204dc63d017201ec02082230c7a2abcb7f4095977e4d0a03dc09500f617d42f88b0501362c0203dc0950082088c155800f0dc60024035807b187a22746278525237a35ac6c49595228101ee0208223238a1df442d88230b660b741bb807b0a4a4d0c57d40958c7a025405cc5f50be2003c0ce85310171025627686e3001236dc0d64059864a25ca020c02b01962bfc011c02b019641d4020807d0056032c3718009004606343be8ddb0d7a075437340418dc60634065802b008233c44d78058808300ac37180cb0012075401580cb031a008c3718009008224d4062809500b22c42062c6e3001207540d840419bb61bc49c28c4c8047008c37180090c820634065802b173a263435c80cb00fa00ac5e880c50ed6048c7cb8839023e01020edc3e3049218b20c6c0cb0056063401181dd03b61364acb41dd819600ac678802303b701f4371800903b5008e3718009068e00ac06584c50046246cb4a908483b71df45a641b18efa2ec20c6c4e103b601f432086e3001206c4065802b031a2fe40f88df50189076e27086410dc600240d880cb005606345b8951b17f107563788bf4836300ac06586e3001234dc35c86f1229e06c403e8ea70dcd06c601580cb0dc625bc01140cb8dc600240d88b0903aa032c7cb81b100fa2b845658df503d227ba0eac1d52aa61b8c00481b1019601f40ed877d1611076e371800900562634065807d238a21943de81d5036238ac31f8b7f1a9a47320eac1b101960754371800900fa01ec6aa8c4f194e1bdc49a822d1abe) (ReplayFast.packedGroup 6 0x2ec05e80bf01e2413c2b78ffb131e3cdc04180f31d9e017c07c90430866001c13482612056410412e90550c2609fc3368f01297e14fc93787e8800f02ec05e80bf01e2413c2b78ffb131e3cdc0798ecf10be0c2439e4001a0a20bec8258001000e3cda026c06f03c203c482780bb016e468c39889ab02b618640b182ed1efe042c15a84af0dbe12fc4df802120920d7402b84ab10ea0302003c06501e2413c21980d520aa013482180f901ea3fec7678007209a0d8c2058457014a1f9c3f281470faa0b2a003d055009a410c07a8ecf01f23fec03280f1209e02ec00381f723561f9c3f18731028e20344d5865500ea056c30c8163095e0bca0fbc04d208603e47fd81bd01ea3b3c078904f0866035405f864b0c9a09cc82481470fce203c22b8547080e140ca2241478176468c3988fc903ee26ac2578fb302b6058c17940079ff606f482a808301e2413c21980d50176051c00391a50cd21cb48d1905307aa0b0a026c08300ca03c4827843301aa09fc49e87e3103e013478d81c7208e0bdc7f2400185f6412c82880ef208603c48278001060100361ea9048800303b47fd80eb1d9e0194078904f086603543f387e323460c2c00380011e3600340ad86191fca0e9c257968c85f70bec17f8f37061703bc185430593560c140b18f7e85ff414417d82ff1d9e03d4185d04304fe415217fc30b208603e47fd82ff05dd0c2e18187e706131cc44bb42ff81e2413c21980d5060a1cdc3f582fe860b01bc05d89ab02b6186426382b485f7414417d8f3701d603bc076904306063b3c02f8ffb01e2413c21980d50fc6000478d815b0c323f94263968c8003017c3f387e30e62001c0008072860703c48278301927a415217dc0f1209e414421980d501060bec7d98061038e207c18042fb810603c482790510866035417d8ffb01e63b3c02f83031e3601347f28a15208d0c0e01a80d524f90bee04180f1209e4144219830305f6001a181c0f1209e0354180c7e305ff115c20783bd20910bee02f82f987963b3a17acf7f05ea41320bdc17b1f650bd60d189691fc903c6078905481f7068c7f240f780ae3aa2078c0f71d9e03c479b803501f63fec06a82f920a20bd4039812f82b618640b184c3025e3dfa17ac3c3209610fc17c905101fa410c13f80f71d9e017c0788f37010603ec7fd80d50e5a0bd440f81b71fc90be61e7904901fa410c07b8ecf00be03c479b80fb1ff611040de94410e624b4a161cecf1ff626ac0ad861902c63dfc15a84af098e0b0c82542f58e5a03f4821827f01ee3b3c02f80f11e6e020c07d8ffb01aa0bd480a881f208e06e417bca151f650bd621f843b20964134235943285e70ad47bf404981063b3c02f881f0f1e00d4821902b009241ba178c4c31f650bbe0d48f7e85db3fec767861902c6495c7bf42658d920cc4324945c8407099410141e78da60c5427384ff03cd0bae18a82e58c0e1bba08ece9b07de3dac916811c85c7013492642d38de2564a168c5112ded0b3e72d87f2859719441f642c98cd21162161d287075a427c2e8904885775c94b7442b99f8a1512159c62f016a57e2119c23315d50aa66cd8072854f19fc1539541083656f203cc0df00f10a9e1e7928e853f2bcc56e832d16c109ee13d933d0c16163c2c6954107c109ee99f953883d7019404484372349060613d8f9c807b0f7c01e404981ca09a40f482a6807b00f415983db216e01f415481e915e500f6154803d07ae113c159804902b6492c609818105321bac42c90cf0d060aa4004803d03d6056c925844f07ae10aa0f5cb05161219b4384418182b60b3c5834049889e0a6433a807d0d0e2d7201ec15b24960f6c1eb83df079600f48818f8721063d0c83f90872102411407384310b9e07ac139403d82b60124925803d1e6640d40c081a91ef900f61eb804907b60acc15483df079600f485b90af2166420c03e85a903023e2c0ae8fcb05ee41642e78b4b2bd22d4a01ec3cb07be056c1eb804907b60acc92582c3057206047a1907f210200f42d4840f06be1f041c085c70b9e1f14822873d05ee4edc14f92bc8573056c159807d07be0f5c2e282cf05760ae2161d0871ea206040d48f8e85770aa415d840f160d0aee0d48f8885730aa40ad924b1e9a16a45a542b380920aa4b11429fa7924f6c14f404982b6492c7a380d9009206a47c2404987b6424c9258f4707ae423c207804907be0f2c8c09097212202f407a843106be41dc33a854b0fce468c3e283a9290a171c8f793a920710aa627c88d4853f40fc818903d1e663ec481d894b279240da14ec15702aa02ec948429b898e055214bc315265909b613688151bb5030e37880c2852b02d435c86e6850b14ec293847b13a258d443e88810fde2074afe935684e7103c87583dc8377216c40181ba84df10bc20491b680231d2c3e384b3087a004496a426d902a300a132c1cf03a2531a12dd1f32ccd096629589ba83eb2ccc57881f5162d094e54e8ae505422c92125caa1153a2a4c54b8f771529092629789f0848f1acc35a8b1084872aec09b8b1e848320fc894423f956204dc572423da09610f4828423b80fa211211ad38313b108ce55182a1169108b66869023205219b4807422b841e214a10dc9ff13ce0a844f641b19b66086a0acc2c10da6079c0ac82c10361052e378814b2b8a1994ac34225aa1a)) (q (ReplayFast.packedGroup 6 0x40ac01c80ed209a107c1b397330a1a050ca1740eda1fa0d8cb9786890b920af4427871d2e162c62075cecf001a49da060d0531d9e0034106904d24ee1f9c0f59055018209fc203840b20860adc79b40a580ca05fc7fd904f03063b3c073800d000239d482497790e5e1cdc39d87eb01da0152032d04f000207fc07580a520923fec073800d2ef21cdc3f5804b00ca41442b788de80970004203804a80cb012403285012092000402a8065001a5de439b87eb0e5e1cec0738e7501da068c8258fe5079211340eb94690ad102961de904b07ae3b3c1ea80571ff60124000812d20ce04440858fe51f66135425784b30a024144a34856103463cdc96d841f0a3501568c58f36809301248278497000212ac82484f500aa101c05280eba4163b3a052c00d01c600ecbbc872f0e6e1f0c3f580c720960f24079905280ab12ac8248049209e125c00680a520960d7c07580ef1d9e00ec02a977881df13d4000920a81d712ac8248001009502962559049001a00041e583c91d9e414c07197790e6e1fac02580f280ab4ffc397404b881e027c79b404989564124025904d06c2012424b800d07b6129c27a84db07b213cc7679053070640ac02a80eb251e0292075d04d001a02d4528840d269e3cda052d053112a26f4ba0405581d60294985404b895641240248497001a0004221847707b613d426d83d9078613cc767827b20a6412c1af8383205603bc1d585e5009601547f5813516a5015602a84a701563ecc259905102720c1c370927881df0f6c00684ab0092000422183d920a611dc13d84f309b613d41f180ef016a05a453c8a8d00122a4453284f30a7645c4a648b5281df0fec00480eb801a15845399050814b38b4b4c4049880e125c255812903fe41241ed8ecf00923fea025ca5f04d62992024c0df007600341e1807320961cbc3e180c6801b00347fd815b009248f48274049801a3fec0ad800103f601240ad924b001a3fec0e68fb300923b3c0af91b91efd01260249049077a012482483d51e6e00347fd80a503a241440258fb3039e411c03080dd0106414c82a8feb0cd20522052c00d1ff6056c00081fa809700347fd815b00024912024c04902b600349548ffa8093012476790431e6e0c2420787e7297e4152024cf370092012c81583df20a616a405283cb209502961d28feb0f8101be0a28fb28093056c037400d82b600040248ecf001a3ecc0ae920b1efd01be0009180801b0124767800d02b601bc0248ecf014a0f6c82740a5ad1a12bca2583d70a3a412c8249051137e468c3f391ab013719a482a406f80de025e7f281a11efd01fe9258f3680df0124767800100fd01260f0815b00de058c30c8f7f0216029482880970092131c14d81532d1a026c0678fe524d65c84824904d07861414436904e809301bc0f080a520a2058c7bf8619047a03ac0ec9047019a06f406f806f00020b748c582ad1e6e410c13e804881d7058c7bf815b03c201bc30c80eb01f63cdc027810b02a6136c09640eb80de07840b18f7f0c32074c0858196812f0b040758f3700de078405281631efe1864085815b2e220a6c257823d2096025c824835f074e1f4439b897681d71aac353806f03c2058c7bf861902b6013c160971109b62e5a05ec50307d502de0d08fe4812f043c07b40658982051c8254007885e4132000c0f1209e035404b904b01d63cdc00080f52086001c824840f07be414c33a804d8a961f9c8d18feb07b900361ef9052800f0f5c000c0eb1e6e03c48278097209610c400080bf017a02dc767804d1ff626648218065000e00347fd80f1209e10c429980d51cea0d7c077923b135503be01a872f0e6e1f0c3f5838108b2096422b406581d63b3c79b8309080e00040758f3701e2413c205904d081e41241b382d11fca104405b80bf017a025c825804d1ff62664821843100ca14cc3f3830308a603bc9d2868507aa51a459287ab16b903be2618fb3037e510482a404d9e6e3b3c078904f0862035473a81e1009a051c052873d0fae1f9c076904901de115c0d1840708163f94b9a904c81df03c4827856d0efe140c077840b209a144407d40ef817606a42ba82f481db26ac39787c30e5a1f1c01a8431081e4af44df81a908b2031c0d5863b00d903ae00080eb01de03b47679043014a4994078904f0002025c82580eb1d9e03b47fd8147014a03e482480ef208610c406a80bf0e5a1cd439b87d30f2a1fac097845b0ada0f54829919f208e04e438190551fd619720a3c4af098613547d9412f8002025c07580ed014a03e482480ef208603c4827867507aa414a07cc0ef208603ac76780f1209e412c06a803b00e61cb439b87310fd603e4336905481f303c482787c7137e12bc0768ffb01de410c218806501aa248c22d904d0ada08347f28085036e005600a9054814b3fec0978ece812f0004078904f077a130482483c920a6025c79b80eb01de3b3c82192d30cea1cd417e882f209a5c842e385f70bf201f400140978792414c1de904901e2413c06a840f012e410c07c80f51d9e0294079d055018310d416440a59ff61f9c3988304812f0ef482480f1209e103c1e483cb1d9e001c03ac43520a9001e078904f01aa414c4bb867526f5000600080bb017a02fc078904f20a215bc7fd898f1e6e03cc767803501f2410c003845320aa09fc04b91f0800f) (q (ReplayFast.packedGroup 6 0xd63e687d121f61cdc053967c8043006c1e7904e8037101c002904d000e3fec20584091e6e21dc8244007806a0134827856f000a4134006801b2096001c824804b05f1006e00d80072091006e002904d06c600d4026904f0ade039c21c800d0812012c22b8ecf0fce006c8d18020800f013405e8f37006a413c2b780e700020f5c07587e7000d013601a81bd000a413400a8f7f001a0134824804300a60f6c1e18ecf2096037c039873103d5014e0298098803700d400a801a80a702a40269049000a413401a8439001a0f0c82592cb07b23fac829404d802a3dfc0d48052800f001c96d4035a0a20134002904d006a412c1b18437002a3dfc00683cf07ae0f548278ecf20a6039c01b80730e5a1f1c7f583a8809b00148268035209610dc0069049009a0f6c1ec809f1d9d01368248005209a00d48258363086e003482780e7081201341ef8ecf2ef24b2c39687370f7e1fac1f6854b00ab190c82a404da0920014826904f0812039c82590530136013201ac005209a00547bf800d077a130482483c3209e0f2c767804b2ef215b439687bf00aa02da009cf2d0ac1001600a8f7f00263fec00281a91e6d0016050841d209e004c7fd803520a215bc21980052096039c20384570796015c7674035800a412c0098ffb002a3dfc05b84c103ae00d2002c0131ff600547bf80b701e2028420e904f000a412421880131ff6039c20380151efe41442b7845703421f9c02b8fe523463b3c03c89be803701e404b4013802a3dfc00290490086004c1e1904b07b60f648299055126e3b3c006977e802700148248091001a000482780771d9e017c07197790e5a004c82584490036034c1268f6b039e41447f2904708663c6c1459054803700040068091209e01fc03b801320961124b9083c920a6006c7d985c7000a412476797790e6a20bc39880e300be39d403284f509f643f403790430cea17e42fb807d0b4e4332037c0cd000201d4148899b208e230c8204065819a413c76780e300be00040379047038a019403a899b05064102032d053209e0034032406fa0a6413c006899500cb4154341866913fd006e0a28177039a055c032814d09f2080cb514013801a001482480771d9e5de439b87eb0e5a1f1c39880e300be01fc0098f3700020f740378fb3028a05dc07981cd02ae006c7f280850166070c0e09051208e112c1268341274902ce21891a520aa192c13f854b2086101c15b406f886201fc037800d000a412403b8ecf2ef21cb43a5873101c6017c00092d520a215ec106824d1fca09dc04281bf234901be00a8f7f0202040c037407f800a4124006807f0e5a5de47678077830e01da03fc4af000a41243e3874b137e412c26080ed20a101de03f8013800a412400a8f7f00ee12bc00981870166412c1ed904f01ba103c4df8431034e468c7f287e7067e0862059c3cb002701dc04980052092003476780d70166130482880ed21f6004a059cecf095e001482480151efe003482582a90e5a1f1c3a59287016608f4b3e82f080ef00547bf8077034e3f9203bc005209200547bf800d01e63ecc081813b20a201dc1e1904b047a004203bc0f31f6604ec82881c7002a3dfc0818061010600148248043001a000482780dd018210cc82584491ed60f2c13b916700ed03062188011a5aa12cc3aa87d1250d001600a8f7f001a001479b80c1077a412c1e7904f01ba06a40d38ffb1fca0f5c76782a90e5a03cc7d9801102764142079c1130289028600080a081e3144477140efa44e01ca076c0151efe003425784c72f063eca002c00100090306257800d077a0f5c1e783d520963b3c8279053135610c439687c71fd60eb205ec01505dd01e625784b300f25a347d94079896605ea032c07d1401012ebbc91f904dd00d6226972118ee14441e489bd0ad5005600080791d9e019479b803501ae005400683c307920ef4039904f20a6412439b804b00931fac0794015a096000400a80791d9e0034024904f0afe0f3c2bc83d91ff6412411e809fa0a6037c7f592ca8093005400080791d9e15b421880e3009241241ea905301d61f9c04d845a809300542b6800d009101e60c1920a800f101c20f800708ad005605e8015000201e420e809e80f3005403c809987b63b3a03cc01500f23cdc00689ab0e6a1e54397873b017a110c00082dd2056030423b840701310306330867d2086415413f877080f3005405e844300f2412416e90531e6e00344d5872f0e76000481585a90182101c2348099925602646d490430562266a060c477008219842fd40bd802a0f6482680150786412c03c904907b63b3c01d905300ee1cb43e380a59fd65cba03bcecf001a01da03cc3cf0029014e0298f3680cb00048c5405781ce003493b87e680935de439b87eb00ad0056827800d00ca13a40bf81831ff63b3c00a904b077a4124bbc872d0f7e01e4828805500923f9203cc00d2ef21cdc3f5856f0866015e02591b680ab113410681d7209a02f42b140498002068c02a401580ca05fc7fd81711f6606e40c18ecf00be413c07384e9086213542599051014a015c1ea80c11fca02140758015208601240d18f36809301940c18ecf02fe3fec0b88fb30372413c07384e909aa12cc82880a500ae0f540608fe5010a041c8298377096212d427f8049001a39cc73a80790e5a1f1c3a591fb2352) (ReplayFast.packedGroup 6 0x35e30982b281a7165c2f340578d76015a060cfab02a102f63618706816f18ec138402589e22c5c01284fd16b9009635a8af1004a2d7c37880370dc6000c0078b490b1a4ce40158b0504462aa40458274806f02dc0128b5f017a27fc27e8b5d014221943de8859219e217403e86b109ca2c9457886f111e623bc56d9673002222648e981e303da150c13f916909e2014c58b8b050a5e00dc11540bd95e200945af80b303d2138c56d8b252ce613bc3da8d09162d02de05b8b5f001205d44ff84ef03e902de599852515e22b6c0c8832d23862c940608e91017a02da060caf103d2157a05ec1210abd02de26c8b1681672d740048b5f016e02cc58b40b780122d7c5ae80b716ba00245af80bd00e6471205ecaa90056089c1148b5f0de21ac447a885d00a62c141cd82dd002d02de5a4800300fa2bc40f48df515b502ce35c86f1024214bca7893131666216c43188650fde1d643de970506ee02cc5a480032b1a0df403e8af103d20a1c1ad833302d502ce2978a070f26083c08d83fc8153139c5ae40a7a0ca1a7c8e0405d8fee1ef4a024039807201740c0409fa38a21843938649108a536401395c72022027a052c0e908660b8a050c07d2389027e0e4843304fa075204dd0fd161e1ad4b0797648133011c04a40978dca216c3c484bd217d02560bc81db0309024e1cd895d21ad022e7a0800f011618fc1fe82330b1a024c2f68fee81273d04045826305422b0c35f86e510b61e848628ada81170a845618f41001e02540458f410a5a1df4049409585423d0404a8b05012614b4b7e40958bda003c0018ed10465022e582808b012700245af408b8d7e1b9442c90cf0efa08042908b3280ff0a8457a40798c06242c484868080eb1dec43240598c124572013c6490be64e02012c4f90011008e1c784ce803713d4279801b140100862038022803713d400d802514621bdc26d8a6300ea0084540800300fa1bac8b7885b14ee293c401838f099e475c537402189ea006c0128a3100ea14ac37b84db14c61af4454839500e61b94373885b1006475c537802b044e0254013401b89ea006c03e8073000627e200dc05909ea38844a1807f09b613cc004801b05b6008202cc4f500f2136c52e807500fe13b451e86eb10c6207453a8f3f2d82539ca14853300b22a1203fc07900ea136c27a800f0dd601dc42c886310ca297450c8a3d219e20743de95bb054a2a1203cc07900ea13d409186eb10b601fc318916e80ff283c295958c80f301d43758863103a13cc27a807900fe010411182ab0012294c31e916e80ff13b426d84f309ea48d41fb8009148a29ccb60407980ea1bac26d84f50e0601e491a81ad07c601fc5148a3910f2296203fc859219e216c40190c11456151451d407980ea1bac26d84f50de22164867885b03de291c51b8545144901de2c68942804b13d427689f709e600240124035af1e59d2012c1cb09ea1ae401280770dca21648678079006a01fc62394ff149a5434543407f872a136c27a8a4714c2543410f8a5e806b01e41ca86b900ee1b9442c90cf004a13d4947860100fe1634a7f8a4b267200d4536407f8e0613b426d84f5148e297c0d68a7329b101e603b80790c6e077203cc6b900ee1b9442c90cf10b6200c381802509b613d45248a5d188e53fc53f8a7d259e06b41f1952880ef1c0c01286b909b613d405a85f30bea01cc5248a7d035a164c535912d0376120452e4073872a281a012c6b909b613d42948453004a01cc2fa84cb14b901ce29486390ef9009631c845326fe14a426d84f5072a281cac380250a7629840398a5e80eb13b427a89f680e71804947406fad1216fa032c6350ef9015e36086c71bd901562c785c280a714c43208852809b0a9c991404b81b2036c80740498a4e443c1fb8377084e126c0498479031e2702023c377140d00de1968050806b1af41cd8a071eea54bc22783e32225009631786452175008635481328037089c114839512861a8c8a1808b002d0056b6e8ede80230cb411d400d839e5c8a003d661062100164b690128003001c7678001000a413400683c307920ef482790532092038cbbc840900921cda003c3cb0003006c008904b000e3fec002904d002a3dfc0068001209e00840b98ecf006e038c07740218002413c00d904b000a41342b680210e463cdc06e840b2ef90086000904f000a4134825843700423b3a000c0071ff615fc0038ffb00220734000817703f900860038ffb000a413400a8f7f001a00dc071804b00e6412439b87eb08ae101c20588771e6d006e25780071ff6004400a8001028a05dc0128117022a0472008d04b000e3fec0008fb3003600442598f6120a10046002904d20963ecc00896eb002a3dfc002904d06c610dc00687c90f9a1f5487d83ed028221bcbbd82e11fca411c9af93fc80373ecc8258005209a00547bf800d1d9e00dc00d80352dd5006e76780111f66412c25784b320a200547bf8037000a41348258363086e003400d904f01c601cc39687370f8e1efc3f5972f07da015422c401b800e3fec8258005209a43cc1ec850320a615d43eb91a30149004600a8f7f1f66040c002904d209610dc0038ffb001a0004203801b209e0084824840d1e6e011c767801120a20744223857d08ee0134257969900d24d3c1ec902b0426414c44a85a9016a2d2a026c043250e)))) (q (q (ReplayFast.packedGroup 6 0x429c03081b904fe05b206fc31903fe406c02180031e7d02ce0f88b38800b0d1c002409b81be0394769406995e62d846ab8b408087471c8dd4015833a02d43588043238a216c00a80690efa18d46e74069ac4a2f6a021d5c3016a596c30b8de6802b14ec29b8bcd1156371a004c00909f2002427f8069004a012400480150136010c376806901c600242738ae501e213cc571823f0d9a34fc0ff88cb1cba093a04dc043001203c436680150dda139c69f84f321fa026c03481f3055e038c0ff80b30fe6397473282a11bd62a4a071c56525ea083a059c6b522a2398a021c2d7002b0024a348607013603c4075800909e643f407980090d9a139c69f804900d200942288455001251a41ef84f30792139c12080010166205c40c87570086079439082890029010e3f7845108aa114c1ea80f90086426c7e0803b1a26057c9ab849d08fe03d2021c7ef104603dc7df81651cbe010c105835f0e5e1f0c071838081ef344c0af810926ae128c07b88cf06be1c6207cc3df1d5e05ac0908d1281eb2c8c55b88cf026102ce004824100d20094228845528d20f241ef80f50e4202cc2b940f580020a24ab785330ae6079400ac01502c232f47e0401580023b5c00a971e81e70024059800900d251a407584f321fa0f7c1ec83d501e21b342738d3f079209042f6809b004a012411c8571023e205c40d87ef0e4e03cc07c94bb1d5603d45918b21163a417c6bc910f154d03e655a8b1316222c2c09b863701f219da07bc0f726ae2c4c9c68b1081f33ed42e88fd081ef2c8c9c68b2081eb52ec5918af919fa2c82079cacd29762b3a075c0eb001103c6004831528d21834004831528d2181c077c4e700b1026e04d8ae881d71834a34409b8012026c59d85ff01e22c3c87e80ef157601a4012804900122ce456986370d6a1bdc075885281e303bc55d800909ba2c7c5698049064e1f2c3ce87b711960d52077c09b1676002418a9762813701a401280090b8e03bc55d831515a651a407884dd154257cc31d809a81e3183402c40ef95a60124004832711960d543db80eb8f3a1f2c2738b1e81d31bdc70840a395320a8457040698012183c117800907ca03ac27380690146538c6bd80e881470024b4a8e6b0cfd01a60048069062e492c273915d0d9a500ca4e80a307c2007c1c340ed81da03ba074c0090d9a0f945198069062e0c5469f84f909e643f407580e900923e6c12588cb048e10b412187f3047d03ae00480eb2d2a3982077ca0503e2282a076c1e91c7503ae00480e90c1217141e7868681d30b5c034c0690011039e295853b0de2053c0a540e38d66493a06ec3772dad036631e88230a5a0dec1ab40a580fa1b92045c62f0c2602d48e286b90c8a035c14a8861202221148ac827d0a621c9c0528676809300dc4fc86b30036092402480d9011655d44f4807913da13e44fe89f711961bcc31889650fe6280a045c01b049200dc4fc8a010012000c501807d0115036600d8249006e27e44fd80d9140200242f88a030117022c3be40d98092006c12489f1006e27e435984e713e601644f489ed01b2280c78784f913fa27dc46586f30c621fca06cc9ed09f20cc44fb88cb29c9012601b89f9004a012446581ff13da18dc00d82490d66086c157834c8093009400d8249009213e45004049806e27e431b86e30bea00243be8a02806f00dc06e804913e6036450086bd006e1424012912d10b620d44f586f70012279c501863b2dfa26d429089ef13ea543499d810c81bb13b44f840d989f200da024c4e1006f012430680e301ba27c435a90fd009227dc0738a03006e3cf44fe86f313da232c3f9403781b200da073c03701b203744f886b521fa01244fb88cb027e039a071c9f7006e198406e89f10d6a27bc33d863901d227f437980e281d30124446858d25ea03a437886f5140627d4366833d059903a6947837725ea088c2c689ef01ba27c435a809513cd00de02489f7006e039e27389f281c753544f640dd89e6012206cc63b13cd012606c8a012626216c378804913ee2804358802b044e08a44f3888d0cae22ac4f789fd2902024a024c04921fa03644f789e71402036e32096fc809328040048a032626218c40e885b0fde1d8c87e89f113ee1ac44f389ed119645844559349089e27f402489f481b30024501408b8c7e279a02cc31502b100de01286092e06009427990fd0116182427f805903fe232c27f84af01b23c3c801803715c62ad458a8af713e204dc3798633059d00de25780db13da08fc01b40db8d6a556c9f989ef13fa1bcc31987f281b32c6c5018af52ab64fca045c6092e0613cc29d860921fa43843f7808b28ce0ddc054c5c50b7a1a8c16b86ee81172ad43cb8ae2804b02a40124037a7e604843ad402595e2022c561803713fe009459f8b251eee2b6a01bc03709fe2d72045caf101162c94054c0370151022e0128b3f03e200dc5ae808b06aa1ecc3dd90cf103a1c2cb608b5f016714ccab7408b864a2b6c196944316bd00de0128b3f0dc600245af8037164a14ec04580a110b2433c578889915b5022e371800916be00dc5928ac3004a2cfc43f8af0806f2bc401b8ac300fa1b8c0048b5f004a2cfc05981f113fe16c472840378dc600245af80252a362cfa012c03715e22b0c27c80b313fe0094599800916be2aa42788b170116517c2a084e51649) (q (ReplayFast.packedGroup 6 0x37c46238e028133002459b80cb1655021e87e8009166e36746e48e091c0a08c435a86c301fd00de020802515f618e40048b3709ce13cc3788b0d163a093c27f80368083009c0548b34804f0104013979b010e03c443287bd10b6002459b86f1165a02cc04680992b1902ce5c28b990f06353450484fb17b5021e001808700ea3162043c0b7004f02cc0048b37004a2a7c31d80f30efa000c04380c3004e2cb2059c19d013313b41914041a24602cc020822300122cdc35886f101e60a543be8003165a2a7c57d858d013103161bb809481670ff405980c5016f02dc00740c581e2216c05986610d6202dc0128a9f166214244558b2a804f2a7c31d802b0446002459b86b10de209d40138afb2a1a2cba05bc02b044616340048b370d621bc499e865306ee2a7c04a8afa80cb184c05a80648167358c19a863f175901d6170800315d60b84001806300122d32031c06300ea0a642f6868105c2000c1198075ac6e1edc42e90ca80c701d419882e10006003c35f86b10dca2114759885b10b2219442e87990f7a0d4c13f853308820cc43788613280a06f407280630cb2199c13c80fb15fe409459640638f62204c05b80c500c60b9a03ac2e1016601d414c906300ea0b84001823280eb171c35f86e302125d0403a86e482130b8405983310d7e5b1c39240b3800602cca8c41078be61e12061c66b0ce2030a081c32d245501760f4805d27e5040688b90df260103ee37a96f2806b01f401a40438632010a07cc00904b502a630480a9079e559a021c043000903de633819481eb162c15d85e280ab0e3402a40f381e2216c03e86b110761df4b5540f180fa1baa076ce1d011a2fba04fcadd15aa023454a400b8016027a045c00b011503ae005911081c3002c69e40c5801650e205bc00b0e9102c62c586010b7a18041de9494815f162c01586012a1a167c36e90ad0bc652547c383b307620f0c76e90a7086a0ef4947909d222a0ffc01d906d128e428a03fcb5f00fe2ab2052c6dd0bc10286021809b81da023479f408f80120d1a044c4f91bdd021e0048ab915a20cdc59b408582fa05bc273831881072afc5aa8b23167604dc832853b0d3e12e2037c06f20fa19d4854406f8cd219ac83c402f805e2794b59892524fe26dc4c582351e3900be1ca806f025604940178e99090e0212037c3951b865b4a02bc04303fe3d04157900c805f13b40048057005e136c18d402f85ba13b400484db00ae14cc28a808307f60314af7828107e624e403783e3024a13d40478b530e72162430d8833001200bc4354083872a0494095897919e6315202bc00905020b740708cf3011e572403787390012136c5a98057010606c2042c9790b85020e00d815b072a23ec017812501031224256402f810200bc00f84ed14ae010c0ff8f41055e398a040c39512f20664710808f1e820abc39c8e8080df3c1427695988097026c0258f30801703d4040885b0016028407b400b81ee020442d80f5117247142f6800b010a021c46080f50d720c8404087b523a60a6433586811275002e0428087118203d435c83210102216c3cd806f0c26002c05880af2db246fc07591c48103002445c87a1118202140439341120101be03780f5016a020c04092f281070214043800913b6230407a8083001d01be07a88c1001e01bc04280870012276c041c0a110b61e84078406f81ea02d40378081906e2174375406f801203d4460800f0112020c043806f01f218bc3108691014a216c3c480b7124d01be07a88c1001e002408088e7010a021c037808101e6273c050885b0f424d044a640f381ea003c2c595450bfa44fc07a80b50112021c12e82a720e5020607a800f00120202037c0f5001e0024037808193c2028442d87a101e501be07a800f0012040447380810d221a74052885b0f4201bc4608087139e59344a64081801204044738089010e188431a891900df03d400786dd0102162caa285fd2b4244fc03785e306f2525410483bb1eb203ecae886828203022404385890c46188431a892681f703d405a8089010e44040ef907281f303d4044808725e2028207ac8c111f2021404380f50012249c07d84fd01f2245207dc0f5111e07a447c8085010603ec48a84ef09c62434488852f024211ec24e8765035d03ee07a8009124e021404380f9a5de1d848d89341120d03d607a81f103d2236c44584fd11f103d647c8085010603d497781af11b614bc27788c881eb1d9c3dd80f5116a501407bc009120103d647c80850106021c36980f50cc20a8405b82af0f161ee41a98325062a0b042ee8fe881eb03d411188f90da60214004831505820a5c08f802526a655d4470813d0d6618fc77e88db09de13f4271818c81eb009447c8083010e4d4caba970311ce17b4470863f0b0a1e342d740f3810a021c4ac934112e903c69a0895481d74a042e6882c81c717d4012408d800618fc071807d0446023403e90fd0a5600247cb8b4311962ba46fa8ad281c7167c071800300fa18fcb7f852b008203ac42d88231d1e16bc2c1819d26722cf2075c009238a2d0a071c63f000601f4b7f852b0a4a43f48de912b01c61b9435b874d04a1038e295863f10b6208c2d7858321fa067459d959502310086010822301c6000c31e807d0311038e5518641080e565c00496fd169901868568fc71e9641ec80d909d1f5e) (ReplayFast.packedGroup 6 0x2b8c03d802700a2443c19283772e0e085450282a315c9005e6a68aac802b000c0468b9b01e204145c981ef10b5004600b800d89da0044004800301e2216c00f800d002a04f4ac64015801214bc6db8acd08ce2c6c03e8014801b000c008801f001201f4006818b0a5e119c5e58b81002b0cb400a400d8012041400f80f110ba216c2cf86b1001a20ec31e863100462f2c4c68c050a9a119c5ec9135221d008e07888650f7a008c71881b31715008e0148b81171a2dfc270846f00462e0a014c0f110ca1ef442c90cf1132474c2998299204a418c5db401f801203c442e885b00fa1ac4571852f003e2df45d38ee701b20f345d18b930e3e13842378ae500472694887401f801203c442d807d0c7e1df46bc8c9680230024001807d0b3e009c9f78525003e0044174877d15e90046292800901e2217442d86b12b1a003407d863117160044602401f80124fbc013800301e2216c292801f15c6008c35c958d29e213ec502402380122bd200fc0270a4a00249f7800301e2216c401885d0b3e563400680f3003e2e444c68c091796064497283e301725d3200fc0270c261ae40088b8129e2007627d8048802303c443287bd10b2433c42d87a100fa06440088df51132474cb4e9341088209fc0f181ed05320afc83189210c39005e00180f110ca1ef442d885d00fa167c0468ad31736007400490fd01da005c77391d317d60a641db401d8b3e000c03e808d09ea2e6c569809b1bea00245f7401b8012140c29080f2802f2c3c06c8bae802b39447ee8eb280271ac437883311d2e2a9413380132daa2a6a009c6b10de20cc474b8a9c801b1acc76c4007a1fa0016279800709da004c001800509b60024006800909b6001c1c796b32a1a33cc37082270452024c4ae8017015a0dd416a401389ea13b4002800709b61052006c07511fe09b462f8c4d185a07c43d54005801213b41c7934309b6001400a8d44800b0034a868023071e4d0c08f84ed0036001c26d84f50026007418c80a10009007600180b50dd6218c3ac88e5144238c43738bf1219232e409b816700be45bc076808b1c31004e09380d0801b008c00683d900260fc4276838f268613d400384db003e522c00496430039007e9608009003b003c0214013908248d4308400d89da0e3c27a84db003a492c00983e100120032009c4ed090a136c22e841d26160024009401d9a8a13b41c7934309ea2794003812b024a452cba080de800f0e3c26d840709ea001c235846708d20abc00f801d13ca4d0c24284f307b6006c1e183d900120b040958125035a02ac5c381ff231602847589741040a4084798804b201e407c7d49029007e08cc129827f087e0234763401d803e13d426d801d010e016200ec00708ce11a400484db0ac213d40ff8027003e028400e86b101e200a442d901904da08c431b80fa80530b64014401d8ac20072014c2d7003e13d40038467014211a400484db0ac207fc157838f095a0f6c1e183d90d5200a420e8627014a5d0404c82048053389425686a9223e0b8402d9523002e034cba0913b1ff23b2480780392001007e003838f2d66007c11b838f07b2171200fc00709ea136c1ec80c0801b1214b90930b089a004a003c00d003e0e3c00384ed09e612149a189e509ea0b04679812b024a0abc0ff80a1170e18441168024801b007c003801b071e13b427984852686279427a84db2b2a002416082db024a02ac5c3802922561d14a4686112e820c1c016800d2496440c9fc8060805b0f8466f90ff077100a612f8978803f001c6a2838f09da4d0c26d8009002b459499480c8800f001c00f9235002a00c4202401f802a001c00f96af1082101405f830f071e537c62b90bc803f005401984f3000e13b401386f509ea0e3c26d8e31003e0244880840507c2033c90885ed0c22006c040800921fe02841638dd718b63d0403f80351bea030a00fc38f0845005600a911f146a4a643424015a23e28d48dc801b006613cc00384ed09ea0e3c26d801f00aa0b6c004802f0ac2459400a80811db5007e243801f005a00a401984f3000e0e3c211910107c20d44308403389ea492c51a4007800e0e3c51a8033095a013c0928e5280671aa40038628803b0c6c02b400780660e3c25684890846389451a83f5016e13d426d800704aa066c08040078d4a007410b809d0176001a019c38f084618947128a3507ea02dc27a924b004e0b8426d8497080e013c8dc80cb09e613b40d286af01664edc36c809d22ca4a6406a808100663ac46eb8125040e08440cc966101423c9c04f804500763b147ff900700723fda022cff51d86401401c8ffc80770d7c01d80eb018e064c3e28fe31fc203847ed403b8076011475d40cb946a013c1c784231c4a0fd405b84f509b61a944ae8217009e02748b280078102002400340c3804e1bd4bc687df2ce902de356887b084102ce1c784db0786231a040c2b50102054a04cc015204d02265588097152501060128097155900f601e9012806f1acc31f9104804f00dc013808900821acc00484f9166e1bc455c8ae7153e2cac198863f1c2501060208c588113009c01b808709e6079a043c6d305d501060048b370112347c3d784e71b89009e0138b34806f009c59a80410c1a13cc27380371e7a543411295cb21fa021c04c86b51619026658e8009166e1bc441d887d0132))) (q (ReplayFast.packedGroup 6 0x642e38245001a023c000801521325b942e6801f000d0036001801509fe5c3c00697110022012200fc015001e00240da83c9212d001e00185c72e42000400a84ff077a0f241e183cb000e007c84c85cd212d007e00080210b9a406c85392b50d06007c83d4021a15a407495a868300de0092003c1e1000e17343958048800f07840078009215642748518edd19be429c003886c803f19b40124019811e006200ec6cf05c90066007801b019a53b400c8048803713fc0014007800e299c53d40078a82001a00cc015007a013a00ac00301f200543039700802b000c07c8015002f005c27b81e6802f000c07780158006004e30697008023004414e8e9d2c95004645b92631775003e27c8002801b0554b8882c505bd001e29b8a5a8007000c0178006800701040068003001200ea006c005000d000e00686f1005a011400186b3000e136c43590cf001e2b9438584ed0051003e022802d000600dc0f4804900061acc004800709e200fa006c6f1005a000c3598007003200847098293003613c4024400b819a451a003c0070016002435a800f001a00ec0228009006600c2007c00f0a123f0c005800d001200cc01d8045245607a400e400f800e002400686b5009500360068009006a00b401585090022190400b80150072003c00a801b0b1a0064021801f1822009cb3880128073142401c801a8023003400840398032010c15c400d8072000c31f800c80735e6c01c401f803e00540fc801a809f404c76a873302c6495c7c2404d83e6040a018c03121c9012e01d803e808f14ec19880a6804f122c013402f89e600ba022c531002200142978006808707c400c400380062d2a020c00300e100be001802e807f000c034403b80060a7a01cc003044100d600189388067000c795403180063d02016c0031de900ae00195c88053000c695402180062ee200fc0031791006e0018bec8033000c5d240178006302a00ac003171d004e0018b788023000c583400f80062f5a006c0031555002e0018af2800f2c64001c0030016001c2b68009027a00140398aaf001a2ab458486412ce9003600280070ada2abc03983950efa47147b183fd10c60a0427a881d268601242e980268007002c003856d000600140108afe8017001c2b690fd0012000c0058ad515be5bf454a863b0c820094bcd8aca80170024003800300162d3498988650f7a3534575400b800e002409e800b004a003c2b690fd001a0044bcd91788023001c004813d00160094007931310ca1ef46a680070ada43f4004813d001a182cbcd804d0031003e003856d21fa002400186b116222c6c015860b04462a6cbcd806515ee2c542c680c5251d002e00480070006002c0078b111636039c8998b0a801f001c2b690fd0012000c0078b4d0aca5bf2007c007001619842b690fd001a54341fe400dacea011c46c400b800e15b487e800900162d5455286b91c51002e33080070d7617cc808863b07fa2a6c35d85f30dca216c40185650c76198400480070722083c556811b00f6009a003c0030012001c0058aeb169a018c55e400b800e003c004802b0446002c2768509004a003457a8ac716361afc02085f3140e2d541bb9133042a2ca2006c509004a13b4007800d152e2a4c1988107154a543448293f103160ddc009400d8d721bc4284802509da00ac111800f0c76003450391c5012e26cc42d400d8c761bc40158223001e16343588377072236dc04a86b115662b8405182d2801700ac1118007001e163400480110d622ba45a18aa1001a2aec37883311d2e009430586530b7a031457e400781e22174008831300fa002400186b1000e2bac45e8af515d202bc37886b90a122a5c576802500a618ec00540078012000c00a8b4d1672005c012846f000e2b5200bc00300122d3437880f110ba216c358827915fe001458885652e89005600a802b04460024078885d00fa1ac45a18aa10de2007c02980252f362bf2008c0090006004459c8b4311ba00ac114822704462a8400d807d003e009400b8b3d0c6a5bf487e82811009007e55086b900062ce457495f3012e035c59e401b80222ba4550800916862aec0078331002e0094083801e802f000c59c858d00ee194c87e80db15f9004600486e3002200ac2848223004a005c18c800f09da006c01486bb0be602240208331020d00a601282af0012007c556807f158e2c6c31d8e7b09ad007e004931310ca1ef400f8a9304b6095a00fd31310ca1ef4198819f04ae2a5200dc011002e13b4284802500122ac457a8ae32626216c3f7801b15da543489993f115c20374572401b86922b2200bc0110a12009400486b101e2216c41a813d002a2a5c276863b15c620ec00d852d004e2b8499d88512a1a2bbc1f1940b15d9005607888650f7a1424012802b0446002400a80b100122a945aa8c5115ad00560788859219e2184393807d002a58fc32489d71529005635d80f110c21c9c03e8aad0082019c5ad40118012000c5a68aeb009207a403a8abd00fa37d456a400d89ea43f2003c0f110ca1ef4ac791d28007000c006808c8007002454a8011000603c443287bd002e00442b6801f01c600242cf87df174e0054003877c804757cc5f5401f802215b40468a95002215b4004800301e221943de885b10061fbc046807d0d6214ac1e680170e3e2e9c00a800508d2) (q (ReplayFast.packedGroup 5 0x18dc35a90fd0056008c0f980348057004c31b86b521fa005401582d316dd00ae00986370d6a1bc487e81f32b8100a635a82331546004c37890fd0c760b4c01695c0800f004c00490fd002a006458781f3000d006600480050026004400c8ae515c600540158b6500524d5c3f68799169e2df2015c0250032004c31d801115ca1bc4571802900d900660098011002a009401080190c760a8401780312c6609940078b2321fa00ac07a82d30d6a3652018c011156d00be0098025003218ec01086f1005201b400640298026003c87e4019802600840088015004a00648a8825300ba2a4a00cc02100220abc00a8025001200a45b586c5003100a60048025002a0abc01086c30033004c378834713020d4c8438f811cfa51743da80190c8a198c41d92f5112e2f142968bb480430024002400b8052002c0138021005e006c018801321f900c600586b30de2012456b8aed154a2cec31f804c805f006c53e8d2f005238540238011164500a6014955e8043008433f821d078600ba013c00b0e06009c0188c69185a00840078c5f0036004c50c84c521fa07cc897837e80631acc013800b0e061bc400d8037001e00c400990fd1562012412d8ac1157607cc318922a806f306c0148c2f0036286c340867f0532113c8e987bb103a004c0078c45096e3182013c02500161914013402d83e6317a013cac1157e00ac0138f908017192401b801500720044327802d007619fc340955f01fa002a01dc5c715820044b9095eb0c4e16641dc400b8d021c0c10e9285051e002c07b870520b900b63248025005a193c57782e10022595c014803a805b0cc4170864f0de2006c01c800300920044014802d00d600ec5a38b030d660a4a01dc5c72ed20874340828d052218acb9080f680731924012403780520092000c0850001007600e8000800f001455a8007048e259201ac6f116c648aa019c2530a7657ca001c0a9000500c603c8002805f56e4001402da272000a015c6cf000500a63078002804f181c00140218c06000a00fc60d00050076376800280330b6c000401780360122002c00315ea003c5a1801b009207cc0028b4d0152009455687ff0f6a18ec157807f03fe14ac7319056800b003c00c8b09000a43f43598af51686006c02481f3002a2b1c556863f002d00663598af5001e2d0c00d804903e6005456385290c7a005e0748ade802713cc001400d95c6004c00a800f161e00343d78ab4802b000c18a800080272c2c008c4e7000500360048b1a800f2a6c31f8b108003000c00080130006001c00b80018006139c001800f000e000400a8009010613fc0244007803a000a000c00309ce) (ReplayFast.packedGroup 3 0x1a004400d800f003a00040018009002a012400280070016004c55d805d163d004e0f982852a6e2ada006c003003a0004004800f003600440068ae5002a01240028ae900160a12006c01315c5000e001801f0003005c000812100260032003c01315c62c3c55a804716150006012800f00260abc00a801921fa001c5718021000257cc0088ae5006611ec14280270cda1fe2000c01315c600545748001017a004457240019f060044000823f1f75001e0048005002643f400a80190de2001c35a80290c6e008c15095c105a607cc55d40238026006400a80070052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37974 : (runProg 6 (evenMask 217) (s37974,get4 s37974 0) p37974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h64 h84 h90 h94 h100 h108 h119
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s37974 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7421,(R u1 Z4 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z4766 u20 20) u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1921,(R Z5307 u86 86),Z1921,Z1921⟩,⟨(R u100 Z2695 100),Z5827,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z194,Z3885,Z7698,Z194⟩,⟨(R u7 Z1141 7),Z4891,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5507,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z2926 u118 118) u119 119) u128 128),(R Z6529 u119 119),(R (R (R Z2926 u118 118) u119 119) u128 128),(R (R (R Z2926 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4187 u20 20) u84 84),Z387,Z387⟩,⟨Z1385,(R (R Z5143 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u108 Z2291 108),(R Z5607 u96 96),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6898,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z586,Z4524,Z586,Z586⟩,⟨(R Z1735 u36 36),(R (R Z5225 u86 86) u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5742,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3521,Z7119,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3775,Z7472,(R u65 Z25 65)⟩,⟨Z859,Z4812,Z859,Z859⟩,⟨Z1963,(R Z5430 u93 93),Z1963,Z1963⟩,⟨Z2744,Z5846,Z2744,Z2744⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4020,(R (R Z7753 u28 28) u119 119),(R (R Z297 u78 78) u86 86)⟩,⟨Z1197,(R (R (R Z5066 u20 20) u84 84) u86 86),Z1197,Z1197⟩,⟨Z2161,(R Z5538 u93 93),Z2161,Z2161⟩,⟨(R u57 Z2948 57),Z6733,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4241 u86 86),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1471 u30 30),(R (R Z5159 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),(R Z5629 u96 96),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z653 14),Z4584,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1758,(R (R Z5243 u86 86) u96 96),Z1758,Z1758⟩,⟨Z2561,Z5767,Z2561,Z2561⟩,⟨Z3591,(R Z7192 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7568 u28 28),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R Z4835 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5466,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2792 62),Z5867,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5098 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2220 108),(R Z5560 u93 93),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u57 Z3029 57),(R Z6783 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z517,Z4364,Z517,Z517⟩,⟨Z1597,(R (R Z5176 u20 20) u84 84),Z1597,Z1597⟩,⟨Z2413,(R Z5648 u96 96),Z2413,Z2413⟩,⟨Z3384,Z6980,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z719 7),Z4664,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1848 100),(R Z5271 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2610 u122 122),Z5787,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3632,(R Z7250 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R Z7631 u119 119),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z4872,Z1079,Z1079⟩,⟨(R u100 Z2061 100),Z5489,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2878,Z6299,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4167 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1341,Z1341⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5578 u93 93),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3069,Z6857,Z3069,Z3069⟩⟩,⟨⟨Z551,(R Z4420 u93 93),Z551,Z551⟩,⟨(R u1 Z1666 1),(R (R Z5192 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2448,Z5725,Z2448,Z2448⟩,⟨Z3451,Z7053,Z3451,Z3451⟩⟩,⟨⟨Z758,Z4727,Z758,Z758⟩,⟨(R u100 Z1867 100),(R Z5289 u86 86),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2660 u119 119),Z5810,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3677,Z7302,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7438,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4776 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,(R Z5311 u86 86),Z1925,Z1925⟩,⟨Z2703,Z5832,Z2703,Z2703⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3978 u20 20) u84 84),(R Z7704 u119 119),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z4896,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z5512 u93 93) u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2933 57),Z6589,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4200 u86 86) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1389,(R (R Z5147 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2318,(R Z5613 u96 96),Z2318,Z2318⟩,⟨(R Z3233 u64 64),Z6902,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z591 108),Z4544,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1743,(R (R Z5229 u86 86) u93 93),Z1743,Z1743⟩,⟨(R u57 Z2518 57),Z5746,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,Z7137,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R Z7488 u119 119),(R u65 Z30 65)⟩,⟨(R u90 Z910 90),(R Z4817 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5435 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z5851,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4040,(R (R Z7762 u28 28) u119 119),(R u7 Z305 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5070 u20 20) u84 84) u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2171,(R Z5543 u93 93),Z2171,Z2171⟩,⟨(R u121 Z2961 121),Z6749,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4252 u86 86),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1555,(R (R Z5164 u20 20) u84 84),Z1555,Z1555⟩,⟨(R u62 Z2362 62),(R Z5634 u96 96),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3337,(R Z6936 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z663 14),Z4616,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1788 u36 36),(R Z5258 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2576,Z5775,Z2576,Z2576⟩,⟨Z3606,Z7200,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7589 u28 28),(R u65 Z63 65)⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z5471,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2830,Z5871,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4151 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2226,(R Z5564 u93 93),Z2226,Z2226⟩,⟨(R u57 Z3033 57),Z6791,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z525,(R Z4392 u93 93),Z525,Z525⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5180 u20 20) u84 84),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2426,Z5710,Z2426,Z2426⟩,⟨Z3390,(R Z6998 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z725 7),Z4684,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5275 u86 86),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2616,Z5793,Z2616,Z2616⟩,⟨Z3644,(R (R Z7256 u28 28) u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,Z7641,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4876,Z1088,Z1088⟩,⟨(R u100 Z2068 100),Z5494,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2884,(R Z6311 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4172 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5583 u93 93),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6885,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4434 u96 96),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1694 65),(R Z5212 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2452,Z5730,Z2452,Z2452⟩,⟨Z3458,Z7059,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4753 u20 20) u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1885,(R Z5294 u86 86),Z1885,Z1885⟩,⟨(R Z2664 u119 119),Z5814,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨Z3694,(R Z7343 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R Z7443 u119 119),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z4781 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1939,(R Z5421 u93 93),Z1939,Z1939⟩,⟨(R Z2714 u84 84),Z5836,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3984 u86 86),(R Z7734 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z4903,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),(R (R Z5516 u93 93) u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2939 57),Z6716,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4219 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,(R (R Z5151 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2336,(R Z5619 u96 96),Z2336,Z2336⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z6909,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4556,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u100 Z1750 100),(R (R Z5234 u86 86) u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2542 121),Z5750,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,Z7146,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,Z7503,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R Z4823 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1984 7),(R Z5440 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2777 62),Z5857,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4124 u20 20) u84 84) u86 86),Z7774,(R u7 Z310 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R (R Z5089 u20 20) u84 84) u96 96),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2204,(R Z5548 u93 93),Z2204,Z2204⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6757,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z496,Z4334,Z496,Z496⟩,⟨Z1560,(R (R Z5168 u20 20) u84 84),Z1560,Z1560⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z5639 u96 96),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3353,Z6944,Z3353,Z3353⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4632,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u100 Z1794 100),(R Z5262 u86 86),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2585,Z5779,Z2585,Z2585⟩,⟨Z3613,Z7206,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R Z7594 u28 28),(R u65 Z67 65)⟩,⟨Z1049,Z4857,Z1049,Z1049⟩,⟨Z2038,Z5478,Z2038,Z2038⟩,⟨Z2838,Z6031,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4156 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2233,(R Z5569 u93 93),Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z6818,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z540,(R Z4404 u93 93),Z540,Z540⟩,⟨Z1614,(R (R Z5184 u20 20) u84 84),Z1614,Z1614⟩,⟨Z2433,Z5714,Z2433,Z2433⟩,⟨Z3427,Z7007,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),Z4692,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1856 100),(R Z5279 u86 86),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2632,Z5799,Z2632,Z2632⟩,⟨Z3651,Z7273,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3876,(R Z7659 u119 119),(R Z162 u20 20)⟩,⟨(R Z1100 u30 30),Z4881,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u100 Z2074 100),Z5498,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2891,Z6343,Z2891,Z2891⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4178 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1370,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1370,Z1370⟩,⟨(R u108 Z2281 108),(R Z5598 u96 96),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6889,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4452 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1701 65),(R Z5216 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5734,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3498,(R Z7072 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4758 u20 20) u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1899,(R Z5298 u86 86),Z1899,Z1899⟩,⟨Z2668,Z5818,Z2668,Z2668⟩,⟨Z3710,Z7364,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7450 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4807,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1949,(R Z5425 u93 93),Z1949,Z1949⟩,⟨Z2735,Z5840,Z2735,Z2735⟩⟩,⟨⟨Z270,(R Z3998 u96 96),(R (R Z7740 u28 28) u119 119),Z270⟩,⟨Z1182,(R (R (R Z5062 u20 20) u84 84) u86 86),Z1182,Z1182⟩,⟨Z2145,(R Z5532 u93 93),Z2145,Z2145⟩,⟨(R u57 Z2943 57),Z6723,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4231 u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5155 u20 20) u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5623 u96 96),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3317,Z6917,Z3317,Z3317⟩⟩,⟨⟨(R Z647 u78 78),Z4568,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u100 Z1754 100),(R (R Z5239 u86 86) u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2550 121),Z5761,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,(R Z7178 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R Z7522 u28 28),(R u1 Z38 1)⟩,⟨Z943,(R Z4829 u96 96),Z943,Z943⟩,⟨(R u7 Z1992 7),Z5459,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2786 62),Z5862,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7830,(R u71 Z319 71)⟩,⟨Z1235,(R (R Z5094 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5556 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z3019 57),(R Z6769 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z506,Z4350,Z506,Z506⟩,⟨Z1569,(R (R Z5172 u20 20) u84 84),Z1569,Z1569⟩,⟨Z2406,(R Z5644 u96 96),Z2406,Z2406⟩,⟨Z3372,Z6971,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z710 7),Z4652,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1817,(R Z5266 u86 86),Z1817,Z1817⟩,⟨Z2596,Z5783,Z2596,Z2596⟩,⟨Z3617,Z7236,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,Z7600,(R u65 Z71 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4868,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2053 u36 36),Z5482,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2848,Z6095,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4162 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2269 108),(R Z5573 u93 93),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3057 121),(R Z6843 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z545,(R Z4411 u93 93),Z545,Z545⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5188 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2441,Z5719,Z2441,Z2441⟩,⟨Z3437,Z7038,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z748 71),Z4716,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5284 u86 86),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2648,Z5805,Z2648,Z2648⟩,⟨Z3666,(R Z7297 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3880,(R Z7692 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),Z4887,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5503,Z2083,Z2083⟩,⟨(R Z2900 u64 64),(R Z6493 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4183 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R (R Z5139 u20 20) u84 84),Z1376,Z1376⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5602 u96 96),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u62 Z3181 62),Z6893,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z580,(R Z4462 u96 96),Z580,Z580⟩,⟨Z1720,(R Z5220 u86 86),Z1720,Z1720⟩,⟨(R u108 Z2485 108),Z5738,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3505,Z7077,Z3505,Z3505⟩⟩,⟨⟨Z802,(R (R Z4762 u20 20) u84 84),Z802,Z802⟩,⟨Z1909,(R Z5302 u86 86),Z1909,Z1909⟩,⟨(R (R Z2691 u20 20) u36 36),Z5822,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3716,Z7409,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7423,(R u1 Z5 1)⟩,⟨(R Z809 u96 96),(R (R Z4767 u20 20) u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1922,(R Z5308 u86 86),Z1922,Z1922⟩,⟨Z2697,Z5828,Z2697,Z2697⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,Z7700,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z4892,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),Z5508,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2927 u118 118) u119 119),(R Z6533 u28 28),(R (R Z2927 u118 118) u119 119),(R (R Z2927 u118 118) u119 119)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4188 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R (R Z5144 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2295,(R Z5609 u96 96),Z2295,Z2295⟩,⟨Z3211,Z6899,Z3211,Z3211⟩⟩,⟨⟨(R u108 Z587 108),Z4528,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1736 u36 36),(R (R Z5226 u86 86) u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2507,Z5743,Z2507,Z2507⟩,⟨Z3522,Z7126,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3776,Z7481,(R u65 Z26 65)⟩,⟨Z864,(R (R Z4813 u93 93) u96 96),Z864,Z864⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5432 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2745,Z5848,Z2745,Z2745⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4022,(R Z7757 u28 28),(R (R Z298 u78 78) u86 86)⟩,⟨Z1198,(R (R (R Z5067 u20 20) u84 84) u86 86),Z1198,Z1198⟩,⟨(R Z2162 u44 44),(R Z5539 u93 93),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2955 121),Z6737,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4244 u86 86),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1472 u30 30),(R (R Z5160 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),(R Z5630 u96 96),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,Z6925,Z3328,Z3328⟩⟩,⟨⟨(R u14 Z654 14),Z4594,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1763,(R (R Z5244 u86 86) u96 96),Z1763,Z1763⟩,⟨Z2563,Z5768,Z2563,Z2563⟩,⟨Z3593,Z7193,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z7578 u28 28),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R Z4836 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),Z5467,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,Z5868,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5099 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2222 108),(R Z5561 u93 93),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3030 57),Z6785,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z518,Z4366,Z518,Z518⟩,⟨Z1598,(R (R Z5177 u20 20) u84 84),Z1598,Z1598⟩,⟨Z2418,(R Z5650 u96 96),Z2418,Z2418⟩,⟨Z3385,Z6983,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z720 7),Z4680,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5272 u86 86),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5789,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3633,(R Z7252 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R Z7633 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1080,Z4873,Z1080,Z1080⟩,⟨(R u100 Z2062 100),Z5491,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2879,Z6305,Z2879,Z2879⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4168 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1358,Z1358⟩,⟨(R u108 Z2274 108),(R Z5579 u93 93),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,Z6858,Z3071,Z3071⟩⟩,⟨⟨Z557,(R Z4428 u96 96),Z557,Z557⟩,⟨(R u1 Z1672 1),(R (R Z5208 u86 86) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,Z5726,Z2449,Z2449⟩,⟨Z3452,Z7055,Z3452,Z3452⟩⟩,⟨⟨(R u14 Z761 14),Z4728,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1871,(R Z5290 u86 86),Z1871,Z1871⟩,⟨(R Z2661 u119 119),Z5811,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3689,(R Z7306 u119 119),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,Z7439,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R Z4777 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R Z5312 u86 86),Z1928,Z1928⟩,⟨(R u100 Z2704 100),Z5833,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3979 u20 20) u84 84),Z7725,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z4898,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),(R (R Z5513 u93 93) u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2935 57),Z6595,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4204 u86 86) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5148 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2320,(R Z5615 u96 96),Z2320,Z2320⟩,⟨(R Z3234 u64 64),Z6903,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u108 Z592 108),Z4548,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1744,(R (R Z5231 u86 86) u93 93),Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z5747,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z7140,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z7491 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4818 u93 93),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5436 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z5852,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4042,(R Z7766 u28 28),(R u7 Z306 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5071 u20 20) u84 84) u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2177 108),(R Z5544 u93 93),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z2962 121),Z6751,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4318 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1556,(R (R Z5165 u20 20) u84 84),Z1556,Z1556⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z5636 u96 96),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3341,Z6937,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z667 14),Z4619,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1789 u36 36),(R Z5259 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2579,Z5776,Z2579,Z2579⟩,⟨Z3609,(R Z7201 u119 119),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R Z7590 u28 28),(R u65 Z64 65)⟩,⟨Z1032,Z4854,Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5472,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2832,Z5872,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4152 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2228,(R Z5565 u93 93),Z2228,Z2228⟩,⟨(R u57 Z3034 57),Z6794,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z529,(R Z4396 u93 93),Z529,Z529⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5181 u20 20) u84 84),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2427,Z5711,Z2427,Z2427⟩,⟨Z3422,(R Z6999 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),Z4686,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5276 u86 86),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2619,Z5794,Z2619,Z2619⟩,⟨Z3645,Z7260,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R Z7643 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,Z4877,Z1092,Z1092⟩,⟨(R u100 Z2069 100),Z5495,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2885,Z6323,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4174 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2278 108),(R Z5584 u93 93),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6886,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4440 u96 96),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1695 65),(R Z5213 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2453,Z5731,Z2453,Z2453⟩,⟨Z3469,Z7069,Z3469,Z3469⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1893,(R Z5295 u86 86),Z1893,Z1893⟩,⟨(R Z2665 u119 119),Z5815,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3696,Z7351,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7444 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4782 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1943,(R Z5422 u93 93),Z1943,Z1943⟩,⟨Z2719,Z5837,Z2719,Z2719⟩⟩,⟨⟨Z247,Z3990,(R Z7736 u28 28),Z247⟩,⟨(R u71 Z1167 71),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R (R Z5517 u93 93) u96 96),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2940 57),Z6717,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4224 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1423 90),(R (R Z5152 u20 20) u84 84),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2339,(R Z5620 u96 96),Z2339,Z2339⟩,⟨(R (R Z3260 u125 125) u128 128),Z6911,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z618,Z4560,Z618,Z618⟩,⟨(R u100 Z1751 100),(R (R Z5236 u86 86) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2544 121),Z5756,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,Z7147,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z7510,Z35⟩,⟨(R Z940 u20 20),(R Z4824 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5441 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2780 62),Z5858,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4130 u20 20) u84 84),Z7777,(R u7 Z315 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5091 u20 20) u84 84),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2207,(R Z5549 u93 93),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6761,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z499,Z4340,Z499,Z499⟩,⟨Z1562,(R (R Z5169 u20 20) u84 84),Z1562,Z1562⟩,⟨Z2401,(R Z5640 u96 96),Z2401,Z2401⟩,⟨Z3355,Z6950,Z3355,Z3355⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4636,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R u100 Z1797 100),(R Z5263 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2586,Z5780,Z2586,Z2586⟩,⟨Z3614,(R Z7217 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R Z7595 u28 28),(R u65 Z68 65)⟩,⟨Z1062,Z4858,Z1062,Z1062⟩,⟨Z2044,Z5479,Z2044,Z2044⟩,⟨Z2839,Z6041,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4158 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2234,(R Z5570 u93 93),Z2234,Z2234⟩,⟨(R u121 Z3048 121),Z6837,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z541,(R Z4406 u93 93),Z541,Z541⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5185 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z5715,Z2435,Z2435⟩,⟨Z3428,Z7010,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),Z4696,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1857 100),(R Z5280 u86 86),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2642,Z5800,Z2642,Z2642⟩,⟨Z3661,Z7278,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3877,Z7676,(R Z163 u36 36)⟩,⟨(R Z1101 u30 30),Z4882,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u100 Z2075 100),Z5500,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2894,(R Z6409 u28 28),Z2894,Z2894⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4179 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1372,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1372,Z1372⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5599 u96 96),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6890,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z577,(R Z4456 u96 96),Z577,Z577⟩,⟨(R u65 Z1703 65),(R Z5217 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5735,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3500,Z7073,Z3500,Z3500⟩⟩,⟨⟨Z777,(R (R Z4759 u20 20) u84 84),Z777,Z777⟩,⟨Z1902,(R Z5299 u86 86),Z1902,Z1902⟩,⟨Z2671,Z5819,Z2671,Z2671⟩,⟨Z3712,Z7367,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z7451 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4808,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R Z5426 u93 93),Z1951,Z1951⟩,⟨Z2740,Z5841,Z2740,Z2740⟩⟩,⟨⟨Z286,Z4008,(R Z7741 u28 28),Z286⟩,⟨Z1184,(R (R (R Z5063 u20 20) u84 84) u86 86),Z1184,Z1184⟩,⟨(R Z2157 u44 44),(R Z5534 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2945 57),Z6725,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4232 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5156 u20 20) u84 84),Z1461,Z1461⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5624 u96 96),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3318,Z6919,Z3318,Z3318⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4570,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1755,(R (R Z5240 u86 86) u96 96),Z1755,Z1755⟩,⟨(R u121 Z2551 121),Z5762,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,Z7179,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,Z7531,(R u1 Z39 1)⟩,⟨Z958,(R Z4830 u96 96),Z958,Z958⟩,⟨(R u7 Z1993 7),Z5462,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2787 62),Z5863,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7831 u119 119),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z5095 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2216 108),(R Z5557 u93 93),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u57 Z3020 57),Z6779,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z512,Z4359,Z512,Z512⟩,⟨Z1574,(R (R Z5173 u20 20) u84 84),Z1574,Z1574⟩,⟨Z2407,(R Z5645 u96 96),Z2407,Z2407⟩,⟨Z3373,(R Z6972 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z713 7),Z4654,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1845 100),(R Z5267 u86 86),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2602,Z5784,Z2602,Z2602⟩,⟨Z3618,Z7246,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3859,Z7603,Z87⟩,⟨(R (R Z1074 u86 86) u93 93),Z4869,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2055 u36 36),Z5485,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2849,Z6173,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4163 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5574 u93 93),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u121 Z3058 121),(R Z6845 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,(R Z4412 u93 93),Z546,Z546⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5189 u20 20) u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z5722,Z2443,Z2443⟩,⟨Z3439,Z7042,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z749 71),Z4719,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5285 u86 86),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2649,Z5806,Z2649,Z2649⟩,⟨Z3670,Z7298,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3881,(R Z7695 u28 28),(R u100 Z182 100)⟩,⟨(R u7 Z1135 7),Z4888,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5504,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2904 u64 64),(R Z6495 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4184 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1379,(R (R Z5140 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z5603 u96 96),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u62 Z3182 62),Z6894,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4464 u96 96),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1729,(R Z5221 u86 86),Z1729,Z1729⟩,⟨(R u108 Z2487 108),Z5739,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3506,Z7080,Z3506,Z3506⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z4763 u20 20) u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1914,(R Z5303 u86 86),Z1914,Z1914⟩,⟨(R (R Z2692 u20 20) u36 36),Z5823,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3718,(R Z7413 u28 28),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3737,Z7436,(R u1 Z6 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R Z4771 u86 86) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1923,(R Z5309 u86 86),Z1923,Z1923⟩,⟨(R u100 Z2698 100),Z5829,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3895,Z7702,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z4893,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z5510 u93 93) u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z6535 u28 28),(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4196 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R (R Z5145 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2310,(R Z5610 u96 96),Z2310,Z2310⟩,⟨Z3231,(R Z6900 u119 119),Z3231,Z3231⟩⟩,⟨⟨Z589,Z4532,Z589,Z589⟩,⟨(R u100 Z1740 100),(R (R Z5227 u86 86) u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2509 57),Z5744,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z7128 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R Z7482 u119 119),(R u65 Z28 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4815 u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1973 u118 118),(R Z5433 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2764,Z5849,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z302 7),Z4030,(R Z7760 u28 28),(R u7 Z302 7)⟩,⟨Z1202,(R (R (R Z5068 u20 20) u84 84) u86 86),Z1202,Z1202⟩,⟨(R u108 Z2164 108),(R Z5540 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2956 121),(R Z6738 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4248 u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1553,(R (R Z5162 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5631 u96 96),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3333,Z6930,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z656 14),Z4602,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1765,(R (R Z5245 u86 86) u96 96),Z1765,Z1765⟩,⟨Z2566,Z5770,Z2566,Z2566⟩,⟨Z3595,Z7195,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,Z7579,(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z4837 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),Z5468,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2827,Z5869,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4148 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5100 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2223 108),(R Z5562 u93 93),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u57 Z3031 57),Z6786,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,(R (R Z4372 u93 93) u96 96),Z519,Z519⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5178 u20 20) u84 84),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2420,(R Z5652 u96 96),Z2420,Z2420⟩,⟨Z3386,Z6990,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z722 7),Z4681,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1850 100),(R Z5273 u86 86),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2612 u118 118) u122 122),Z5790,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3635,(R Z7254 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,Z7634,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,Z4874,Z1082,Z1082⟩,⟨Z2064,Z5492,Z2064,Z2064⟩,⟨Z2881,Z6307,Z2881,Z2881⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4170 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1361,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1361,Z1361⟩,⟨(R u108 Z2275 108),(R Z5580 u93 93),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6869,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4430 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1689 65),(R (R Z5209 u86 86) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2450,Z5727,Z2450,Z2450⟩,⟨Z3454,Z7056,Z3454,Z3454⟩⟩,⟨⟨Z765,Z4732,Z765,Z765⟩,⟨Z1874,(R Z5291 u86 86),Z1874,Z1874⟩,⟨(R Z2662 u119 119),Z5812,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3690,(R Z7322 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,Z7441,(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4778 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R (R Z5418 u93 93) u96 96),Z1931,Z1931⟩,⟨(R u100 Z2706 100),Z5834,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3980 u20 20) u84 84),(R Z7732 u119 119),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z4899,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R (R Z5514 u93 93) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2936 57),Z6713,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4215 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5149 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2332,(R Z5616 u96 96),Z2332,Z2332⟩,⟨Z3256,Z6905,Z3256,Z3256⟩⟩,⟨⟨Z593,Z4552,Z593,Z593⟩,⟨Z1746,(R (R Z5232 u86 86) u93 93),Z1746,Z1746⟩,⟨(R u121 Z2538 121),Z5748,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,Z7142,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,Z7501,(R u65 Z32 65)⟩,⟨Z932,(R Z4820 u93 93),Z932,Z932⟩,⟨Z1977,(R Z5437 u96 96),Z1977,Z1977⟩,⟨(R (R Z2770 u118 118) u125 125),Z5854,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4044,(R (R Z7768 u28 28) u119 119),(R u7 Z308 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z5072 u20 20) u84 84) u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5545 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z6753,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4328,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1557,(R (R Z5166 u20 20) u84 84),Z1557,Z1557⟩,⟨(R u62 Z2365 62),(R Z5637 u96 96),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3351,Z6939,Z3351,Z3351⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4624,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R Z1790 u36 36),(R Z5260 u86 86),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2581,Z5777,Z2581,Z2581⟩,⟨Z3610,Z7203,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R Z7591 u28 28),(R u65 Z65 65)⟩,⟨Z1044,Z4855,Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z5475,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2834,Z5971,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4154 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2230,(R Z5566 u93 93),Z2230,Z2230⟩,⟨(R u121 Z3045 121),Z6795,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z531,(R Z4399 u93 93),Z531,Z531⟩,⟨(R Z1604 u96 96),(R (R Z5182 u20 20) u84 84),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2428,Z5712,Z2428,Z2428⟩,⟨Z3424,Z7001,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),Z4688,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1854 100),(R Z5277 u86 86),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2620,Z5796,Z2620,Z2620⟩,⟨Z3647,Z7266,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R Z7650 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,Z4878,Z1095,Z1095⟩,⟨Z2070,Z5496,Z2070,Z2070⟩,⟨Z2888,Z6331,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4176 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5585 u93 93),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u108 Z3117 108),Z6887,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z574,(R Z4444 u96 96),Z574,Z574⟩,⟨(R u65 Z1698 65),(R Z5214 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z5732,Z2454,Z2454⟩,⟨Z3472,Z7070,Z3472,Z3472⟩⟩,⟨⟨(R u14 Z772 14),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1894,(R Z5296 u86 86),Z1894,Z1894⟩,⟨Z2666,Z5816,Z2666,Z2666⟩,⟨Z3707,(R Z7353 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7446 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4799 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1945,(R Z5423 u93 93),Z1945,Z1945⟩,⟨Z2723,Z5838,Z2723,Z2723⟩⟩,⟨⟨Z263,(R Z3994 u93 93),(R Z7738 u28 28),Z263⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,(R (R Z5519 u93 93) u96 96),Z2131,Z2131⟩,⟨(R u57 Z2941 57),Z6719,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4227 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1424 90),(R (R Z5153 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5621 u96 96),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z6912,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z625,Z4562,Z625,Z625⟩,⟨(R u100 Z1752 100),(R (R Z5237 u86 86) u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2547 121),Z5757,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7158,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3803,Z7513,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R Z4825 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1987 7),Z5454,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2781 62),Z5859,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4131 u20 20) u84 84),Z7780,(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5092 u20 20) u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2209,(R Z5550 u93 93),Z2209,Z2209⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6762,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z500,Z4342,Z500,Z500⟩,⟨Z1563,(R (R Z5170 u20 20) u84 84),Z1563,Z1563⟩,⟨Z2402,(R Z5641 u96 96),Z2402,Z2402⟩,⟨Z3357,Z6957,Z3357,Z3357⟩⟩,⟨⟨Z705,Z4640,Z705,Z705⟩,⟨(R u100 Z1799 100),(R Z5264 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2589,Z5781,Z2589,Z2589⟩,⟨Z3615,Z7222,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R (R Z7596 u28 28) u119 119),(R u65 Z69 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4860,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2050,Z5480,Z2050,Z2050⟩,⟨Z2843,Z6043,Z2843,Z2843⟩⟩,⟨⟨Z334,(R (R Z4160 u20 20) u84 84),Z334,Z334⟩,⟨(R u90 Z1322 90),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2235,(R Z5571 u93 93),Z2235,Z2235⟩,⟨(R u121 Z3055 121),(R Z6839 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z543,(R Z4407 u93 93),Z543,Z543⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5186 u20 20) u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2437,Z5716,Z2437,Z2437⟩,⟨Z3430,Z7029,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),Z4702,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5282 u86 86),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2643,Z5802,Z2643,Z2643⟩,⟨Z3663,Z7294,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3878,Z7680,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1102 u30 30),Z4883,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2076,Z5501,Z2076,Z2076⟩,⟨Z2897,(R Z6411 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4180 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R (R (R Z5126 u20 20) u84 84) u96 96),Z1373,Z1373⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5600 u96 96),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z578,(R Z4459 u96 96),Z578,Z578⟩,⟨(R u65 Z1704 65),(R Z5218 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5736,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3501,Z7074,Z3501,Z3501⟩⟩,⟨⟨Z783,(R (R Z4760 u20 20) u84 84),Z783,Z783⟩,⟨Z1903,(R Z5300 u86 86),Z1903,Z1903⟩,⟨Z2677,Z5820,Z2677,Z2677⟩,⟨Z3713,Z7403,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R (R Z7452 u28 28) u119 119),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4810,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1954,(R Z5428 u93 93),Z1954,Z1954⟩,⟨Z2741,Z5842,Z2741,Z2741⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4010,(R Z7746 u28 28),(R (R Z294 u78 78) u86 86)⟩,⟨Z1191,(R (R (R Z5064 u20 20) u84 84) u86 86),Z1191,Z1191⟩,⟨(R Z2159 u44 44),(R Z5536 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2946 57),Z6726,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R Z4236 u86 86),Z436,Z436⟩,⟨(R Z1469 u30 30),(R (R Z5157 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2347 u125 125),(R Z5625 u96 96),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4580,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1756,(R (R Z5241 u86 86) u96 96),Z1756,Z1756⟩,⟨Z2556,Z5765,Z2556,Z2556⟩,⟨Z3575,Z7189,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,Z7532,(R u1 Z41 1)⟩,⟨Z961,(R Z4832 u96 96),Z961,Z961⟩,⟨(R u7 Z1995 7),Z5463,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2789 62),Z5864,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4137 u20 20) u84 84) u96 96),(R Z7852 u119 119),(R u71 Z321 71)⟩,⟨(R u57 Z1250 57),(R (R Z5096 u20 20) u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2217 108),(R Z5558 u93 93),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u57 Z3021 57),Z6780,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,Z4360,Z514,Z514⟩,⟨Z1578,(R (R Z5174 u20 20) u84 84),Z1578,Z1578⟩,⟨Z2408,(R Z5646 u96 96),Z2408,Z2408⟩,⟨Z3375,Z6973,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z714 7),Z4656,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5269 u86 86),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R (R Z2607 u118 118) u122 122),Z5785,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3619,(R Z7248 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z7615,Z88⟩,⟨(R Z1075 u93 93),Z4870,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u100 Z2057 100),Z5487,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2850,Z6175,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4164 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2271 108),(R Z5575 u93 93),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3059 121),(R Z6846 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,(R Z4414 u93 93),Z547,Z547⟩,⟨Z1659,(R (R Z5190 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2444,Z5723,Z2444,Z2444⟩,⟨Z3443,(R Z7043 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),Z4720,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1863 100),(R Z5286 u86 86),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2655,Z5807,Z2655,Z2655⟩,⟨Z3672,Z7300,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3882,(R (R Z7696 u28 28) u119 119),(R u100 Z185 100)⟩,⟨(R u7 Z1137 7),Z4889,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z5505,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2923,Z6497,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4185 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1381,(R (R Z5141 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u108 Z2287 108),(R Z5604 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u62 Z3188 62),Z6895,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4468 u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1732,(R (R (R Z5222 u86 86) u93 93) u96 96),Z1732,Z1732⟩,⟨Z2489,Z5740,Z2489,Z2489⟩,⟨Z3517,Z7086,Z3517,Z3517⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4764 u20 20) u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1919,(R Z5304 u86 86),Z1919,Z1919⟩,⟨Z2693,Z5825,Z2693,Z2693⟩,⟨Z3719,Z7415,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7437,(R u1 Z7 1)⟩,⟨Z811,(R Z4773 u86 86),Z811,Z811⟩,⟨Z1924,(R Z5310 u86 86),Z1924,Z1924⟩,⟨(R u100 Z2700 100),Z5830,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3939,Z7703,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z4894,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z5511 u93 93) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z6563 u28 28),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4199 u86 86) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R Z5146 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2316,(R Z5611 u96 96),Z2316,Z2316⟩,⟨(R Z3232 u64 64),Z6901,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 Z590 108),Z4540,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u100 Z1741 100),(R (R Z5228 u86 86) u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2512 57),Z5745,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R Z7132 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7486,(R u65 Z29 65)⟩,⟨(R u90 Z899 90),(R Z4816 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5434 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),Z5850,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4036,(R Z7761 u28 28),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5069 u20 20) u84 84) u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2166 108),(R Z5541 u93 93),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z2957 121),Z6746,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4251 u86 86),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1554,(R (R Z5163 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u62 Z2360 62),(R Z5632 u96 96),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,Z6934,Z3335,Z3335⟩⟩,⟨⟨(R u14 Z657 14),Z4614,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1787 u36 36),(R (R Z5246 u86 86) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2572,Z5772,Z2572,Z2572⟩,⟨Z3596,Z7199,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R Z7588 u28 28),(R u65 Z62 65)⟩,⟨Z969,Z4850,Z969,Z969⟩,⟨(R u71 Z2012 71),Z5470,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2828,Z5870,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4150 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R Z5101 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2224 108),(R Z5563 u93 93),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3032 57),Z6790,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z522,(R Z4380 u93 93),Z522,Z522⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5179 u20 20) u84 84),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2425,Z5709,Z2425,Z2425⟩,⟨Z3388,(R Z6992 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z723 7),Z4683,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1851 100),(R Z5274 u86 86),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2613,Z5792,Z2613,Z2613⟩,⟨Z3642,(R Z7255 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,Z7637,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1083,Z4875,Z1083,Z1083⟩,⟨(R u100 Z2067 100),Z5493,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2882,(R Z6309 u28 28),Z2882,Z2882⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4171 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5582 u93 93),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6884,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4432 u96 96),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1692 65),(R Z5211 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2451,Z5729,Z2451,Z2451⟩,⟨Z3456,(R Z7058 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z768,(R (R (R Z4751 u20 20) u84 84) u86 86),Z768,Z768⟩,⟨Z1879,(R Z5292 u86 86),Z1879,Z1879⟩,⟨Z2663,Z5813,Z2663,Z2663⟩,⟨Z3691,Z7332,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,Z7442,(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z4780 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z5420 u93 93),Z1937,Z1937⟩,⟨(R u100 Z2709 100),Z5835,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3983 u86 86),(R Z7733 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z4901,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R (R Z5515 u93 93) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2938 57),Z6715,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4216 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,(R (R Z5150 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2334,(R Z5617 u96 96),Z2334,Z2334⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z6906,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4554,Z599,Z599⟩,⟨(R u100 Z1749 100),(R (R Z5233 u86 86) u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2541 121),Z5749,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,Z7143,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R Z7502 u28 28),(R u65 Z33 65)⟩,⟨Z935,(R Z4822 u93 93),Z935,Z935⟩,⟨(R u7 Z1981 7),(R Z5438 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2774 62),Z5855,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z309 7),Z4046,Z7771,(R u7 Z309 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2189,(R Z5547 u93 93),Z2189,Z2189⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6754 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,Z4330,Z493,Z493⟩,⟨Z1559,(R (R Z5167 u20 20) u84 84),Z1559,Z1559⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5638 u96 96),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3352,Z6940,Z3352,Z3352⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4628,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1791,(R Z5261 u86 86),Z1791,Z1791⟩,⟨Z2582,Z5778,Z2582,Z2582⟩,⟨Z3611,Z7204,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R Z7592 u28 28),(R u65 Z66 65)⟩,⟨Z1046,Z4856,Z1046,Z1046⟩,⟨Z2030,Z5476,Z2030,Z2030⟩,⟨Z2836,Z6029,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4155 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2232,(R Z5568 u93 93),Z2232,Z2232⟩,⟨(R u121 Z3046 121),(R Z6808 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z535,(R Z4400 u93 93),Z535,Z535⟩,⟨(R Z1605 u93 93),(R (R Z5183 u20 20) u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2430,Z5713,Z2430,Z2430⟩,⟨Z3425,Z7006,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),Z4691,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5278 u86 86),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2623,Z5798,Z2623,Z2623⟩,⟨Z3649,Z7267,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z7654,Z141⟩,⟨(R Z1098 u30 30),Z4880,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u100 Z2073 100),Z5497,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2890,Z6341,Z2890,Z2890⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4177 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1369,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1369,Z1369⟩,⟨(R u108 Z2280 108),(R Z5586 u93 93),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3119 u122 122) u128 128),Z6888,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z575,(R Z4448 u96 96),Z575,Z575⟩,⟨(R u65 Z1700 65),(R Z5215 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z5733,Z2463,Z2463⟩,⟨Z3489,Z7071,Z3489,Z3489⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4757 u20 20) u84 84),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1897,(R Z5297 u86 86),Z1897,Z1897⟩,⟨Z2667,Z5817,Z2667,Z2667⟩,⟨Z3708,(R Z7359 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R Z7448 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z4800 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1948,(R Z5424 u93 93),Z1948,Z1948⟩,⟨Z2726,Z5839,Z2726,Z2726⟩⟩,⟨⟨(R u14 Z267 14),(R Z3996 u93 93),(R Z7739 u28 28),(R u14 Z267 14)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R (R Z5520 u93 93) u96 96),Z2136,Z2136⟩,⟨(R u57 Z2942 57),Z6720,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4228 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1436 90),(R (R Z5154 u20 20) u84 84),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5622 u96 96),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3263 u119 119) u125 125),Z6915,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4564,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u100 Z1753 100),(R (R Z5238 u86 86) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2548 121),Z5759,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3551,Z7173,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3805,Z7520,(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R Z4827 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),Z5456,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2783 62),Z5860,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4132 u20 20) u84 84),Z7789,(R u71 Z318 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5093 u20 20) u84 84),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2210 u44 44),(R Z5551 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3018,Z6764,Z3018,Z3018⟩⟩,⟨⟨Z503,Z4344,Z503,Z503⟩,⟨Z1566,(R (R Z5171 u20 20) u84 84),Z1566,Z1566⟩,⟨Z2404,(R Z5642 u96 96),Z2404,Z2404⟩,⟨Z3359,(R Z6961 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),Z4644,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R Z5265 u86 86),Z1805,Z1805⟩,⟨Z2590,Z5782,Z2590,Z2590⟩,⟨Z3616,Z7227,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,Z7598,(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),Z4866,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2052 u36 36),Z5481,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2847,Z6067,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4161 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2241,(R Z5572 u93 93),Z2241,Z2241⟩,⟨(R u121 Z3056 121),(R Z6841 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z544,(R Z4408 u93 93),Z544,Z544⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5187 u20 20) u84 84),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2439,Z5717,Z2439,Z2439⟩,⟨Z3434,Z7037,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z746 71),Z4712,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5283 u86 86),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2647,Z5804,Z2647,Z2647⟩,⟨Z3665,Z7295,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3879,(R Z7688 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨Z1129,Z4885,Z1129,Z1129⟩,⟨Z2080,Z5502,Z2080,Z2080⟩,⟨(R Z2899 u64 64),Z6457,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4182 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,(R (R Z5138 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 Z2284 108),(R Z5601 u96 96),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6892,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4460 u96 96),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1712,(R Z5219 u86 86),Z1712,Z1712⟩,⟨(R (R Z2480 u44 44) u64 64),Z5737,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3503,Z7075,Z3503,Z3503⟩⟩,⟨⟨Z791,(R (R Z4761 u20 20) u84 84),Z791,Z791⟩,⟨Z1905,(R Z5301 u86 86),Z1905,Z1905⟩,⟨(R (R Z2689 u20 20) u36 36),Z5821,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3715,Z7404,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7466,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4811,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z5429 u93 93),Z1957,Z1957⟩,⟨Z2743,Z5845,Z2743,Z2743⟩⟩,⟨⟨(R Z295 u78 78),Z4014,(R (R Z7747 u28 28) u119 119),(R Z295 u78 78)⟩,⟨Z1196,(R (R (R Z5065 u20 20) u84 84) u86 86),Z1196,Z1196⟩,⟨(R Z2160 u44 44),(R Z5537 u93 93),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R Z4240 u86 86),Z440,Z440⟩,⟨(R Z1470 u30 30),(R (R Z5158 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),(R Z5626 u96 96),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3322,(R Z6922 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z651 u93 93),Z4582,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1757,(R (R Z5242 u86 86) u96 96),Z1757,Z1757⟩,⟨Z2560,Z5766,Z2560,Z2560⟩,⟨Z3589,Z7191,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3822,Z7534,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z4834 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z5465,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2790 62),Z5866,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1253 57),(R (R Z5097 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2219 108),(R Z5559 u93 93),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u57 Z3022 57),Z6782,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,Z4362,Z515,Z515⟩,⟨Z1579,(R (R Z5175 u20 20) u84 84),Z1579,Z1579⟩,⟨Z2411,(R Z5647 u96 96),Z2411,Z2411⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z716 7),Z4660,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1847 100),(R Z5270 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2608 u118 118) u122 122),Z5786,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3620,(R Z7249 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,Z7630,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z4871,Z1077,Z1077⟩,⟨Z2059,Z5488,Z2059,Z2059⟩,⟨Z2851,(R Z6195 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4166 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5114 u20 20) u84 84) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2272 108),(R Z5576 u93 93),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3060 121),(R (R Z6847 u28 28) u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,(R Z4416 u93 93),Z548,Z548⟩,⟨(R u1 Z1663 1),(R (R Z5191 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2446,Z5724,Z2446,Z2446⟩,⟨Z3446,Z7051,Z3446,Z3446⟩⟩,⟨⟨Z754,Z4724,Z754,Z754⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5288 u86 86),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2659,Z5809,Z2659,Z2659⟩,⟨Z3675,Z7301,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3883,Z7697,(R Z188 u84 84)⟩,⟨(R u7 Z1139 7),Z4890,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2091 57),Z5506,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z2925 u118 118) u119 119) u128 128),Z6527,(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z2925 u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4186 u20 20) u84 84),Z386,Z386⟩,⟨Z1384,(R (R Z5142 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z5606 u96 96),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u62 Z3191 62),Z6896,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u108 Z585 108),Z4516,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1734 u36 36),(R (R Z5224 u86 86) u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u108 Z2498 108),Z5741,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z4765 u20 20) u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1920,(R Z5305 u86 86),Z1920,Z1920⟩,⟨Z2694,Z5826,Z2694,Z2694⟩,⟨Z3722,Z7416,Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37974 ok37974)
