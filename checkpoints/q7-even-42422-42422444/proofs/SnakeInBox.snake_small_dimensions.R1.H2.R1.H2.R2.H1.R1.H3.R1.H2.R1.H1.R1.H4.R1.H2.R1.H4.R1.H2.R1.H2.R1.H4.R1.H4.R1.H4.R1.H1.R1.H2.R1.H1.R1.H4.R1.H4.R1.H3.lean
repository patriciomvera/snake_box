import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s21757 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 8412724198492798189612) (lf 286739) (lf 286739)) (node (lf 1080961229026295952) (lf 7969849198544423469064) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1008928926440472734) (lf 3449251)) (node (node (lf 10537345173) (lf 8855419039062914973748) (lf 10537345173) (lf 10537345173)) (node (lf 105015844192430) (lf 7969786166841337839658) (lf 105015844192430) (lf 105015844192430)) (lf 66527500738601) (lf 8412535036313332006936)) (node (node (lf 2080595991) (lf 8855401027962940342330) (lf 2080595991) (lf 2080595991)) (lf 114362968260804) (lf 16174948529) (lf 1026906483658915868)) (node (node (lf 128104447402149) (lf 8855473099850629562452) (lf 128104447402149) (lf 128104447402149)) (lf 8191327264458147414166) (lf 3391797) (lf 8855355982071061905448))) (node (node (node (lf 1122313) (lf 8412535051706494795828) (lf 1122313) (lf 1122313)) (node (lf 12148162708) (lf 8191075021639542636556) (lf 12148162708) (lf 12148162708)) (lf 15772459235) (lf 819754091852234763)) (node (node (lf 118209782161559) (lf 1080962874669400116) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295867589) (lf 8781541996272953114686) (lf 14295867589) (lf 14295867589)) (lf 131407411962059) (lf 918817894920978456)) (node (node (lf 6509830161) (lf 1026938369496236104) (lf 6509830161) (lf 6509830161)) (lf 16040714439) (lf 8121147495) (lf 8855464061865049227292)) (node (node (lf 129204361732267) (lf 1008926171352268890) (lf 129204361732267) (lf 129204361732267)) (lf 53332287332425) (lf 3391829) (lf 8855491090059883266088))) (node (node (node (lf 112710479126669) (lf 1035926877187407924) (lf 112710479126669) (lf 112710479126669)) (node (lf 991287) (lf 7969930269934786052116) (lf 991287) (lf 991287)) (lf 61029942616103) (lf 6346436649659320827928)) (node (node (lf 119307280507017) (lf 8265060179407863906358) (lf 119307280507017) (lf 119307280507017)) (node (lf 57730333745223) (lf 8781695123058330501190) (lf 57730333745223) (lf 57730333745223)) (lf 630829) (lf 8486529178191163850776)) (node (node (lf 1351717) (lf 8486457149184428113996) (lf 1351717) (lf 1351717)) (lf 132505178579089) (lf 210014103650366) (lf 6862999535715749363752)) (node (node (lf 96768634470540) (lf 1035953266674679908) (lf 96768634470540) (lf 96768634470540)) (lf 119311374647448) (lf 3375457) (lf 6863008545114027376684))) (node (node (node (lf 2214731785) (lf 8412670159695316156468) (lf 2214731785) (lf 2214731785)) (node (lf 105015911276715) (lf 8191246169420499304480) (lf 105015911276715) (lf 105015911276715)) (lf 9076870067985174806694) (lf 7527082313574408159256)) (node (node (lf 119859250970779) (lf 8486529194683838267446) (lf 119859250970779) (lf 119859250970779)) (lf 58829979623499) (lf 1080995317913600174) (lf 810733699665920028)) (node (node (lf 100617059377319) (lf 1080976068808933452) (lf 100617059377319) (lf 100617059377319)) (lf 1531272257522516036) (lf 3162391) (lf 7896026211044618059816)) (node (node (lf 16040452267) (lf 6493974564656153624584) (lf 16040452267) (lf 16040452267)) (lf 6510338139) (lf 3506539) (lf 7896125292435443646508)))) (node (node (node (node (lf 1351817) (lf 1026915281094344748) (lf 1351817) (lf 1351817)) (node (lf 3959840803) (lf 7969876220142187741192) (lf 3959840803) (lf 3959840803)) (lf 1585320401457315872) (lf 3187075)) (node (node (lf 14295441557) (lf 8634085131775761973300) (lf 14295441557) (lf 14295441557)) (node (lf 860289795624386718) (lf 8781505959779352690736) (lf 860289795624386718) (lf 860289795624386718)) (lf 62129453998121) (lf 837753101628162072)) (node (node (lf 14966595743) (lf 8486529196882861523002) (lf 14966595743) (lf 14966595743)) (lf 1695823) (lf 974899) (lf 8043735265026314502172)) (node (node (lf 128104984289445) (lf 1080980466855444564) (lf 128104984289445) (lf 128104984289445)) (lf 9076798001593970114710) (lf 3440955) (lf 8412670153098246389800))) (node (node (node (lf 92919001391241) (lf 819754096281436212) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228309015) (lf 7674701295563557027852) (lf 4228309015) (lf 4228309015)) (lf 6778806341) (lf 112158239719431)) (node (node (lf 117659959230615) (lf 837769594302578742) (lf 117659959230615) (lf 117659959230615)) (node (lf 1630279) (lf 8781623061066245931070) (lf 1630279) (lf 1630279)) (lf 130857656139946) (lf 8412670144302153367576)) (node (node (lf 123705863954585) (lf 1026943867054456904) (lf 123705863954585) (lf 123705863954585)) (lf 62127843434569) (lf 974935) (lf 1053928082765594652)) (node (node (lf 128654538801323) (lf 1035947769116541018) (lf 128654538801323) (lf 128654538801323)) (lf 48933972287513) (lf 3539285) (lf 6862999537914772619308))) (node (node (node (lf 13758734477) (lf 7822338320538517733428) (lf 13758734477) (lf 13758734477)) (node (lf 8120606761) (lf 7969714098252183502870) (lf 8120606761) (lf 8120606761)) (lf 108203214755541699262988326) (lf 8264898033328603856920)) (node (node (lf 972861642219094152) (lf 918834387595395126) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 57729796874309) (lf 8781695132953935151192) (lf 57729796874309) (lf 57729796874309)) (lf 7584211047) (lf 1053925883742339096)) (node (node (lf 11611218085) (lf 8486466156383682871372) (lf 11611218085) (lf 11611218085)) (lf 1080987069898670224) (lf 3482023) (lf 7896017203845363302440)) (node (node (lf 7449485359) (lf 1053968764695822438) (lf 7449485359) (lf 7449485359)) (lf 1558297154224275530) (lf 3514795) (lf 8412535047308448284716))) (node (node (node (lf 11879456909) (lf 954862085102796852) (lf 11879456909) (lf 11879456909)) (node (lf 104466155454618) (lf 8560262115688654241824) (lf 104466155454618) (lf 104466155454618)) (lf 57731273498697) (lf 8264952076524132401176)) (node (node (lf 1279039888305635348) (lf 8634112154473037873206) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 129207314784459) (lf 7584211025) (lf 8633886960198017777692)) (node (node (lf 126455515512999) (lf 8855401042256591503444) (lf 126455515512999) (lf 126455515512999)) (lf 118761551708356) (lf 3440925) (lf 8633895973994342301736)) (node (node (lf 1450033) (lf 7674566185375712411656) (lf 1450033) (lf 1450033)) (lf 6376087639) (lf 3457393) (lf 8855355984270085161004)))) (node (node (node (node (lf 1613965) (lf 1080958476622889004) (lf 1613965) (lf 1613965)) (node (lf 12550856883) (lf 8560181037701221892104) (lf 12550856883) (lf 12550856883)) (lf 15101272273) (lf 3383707)) (node (node (lf 117110136348821) (lf 8634103146174271488052) (lf 117110136348821) (lf 117110136348821)) (node (lf 175926021586976) (lf 8560262124484747264048) (lf 175926021586976) (lf 175926021586976)) (lf 132506789404841) (lf 1008889885857742872)) (node (node (lf 12819095703) (lf 1080966173204283450) (lf 12819095703) (lf 12819095703)) (lf 14027448523) (lf 2023651) (lf 954848890963263516)) (node (node (lf 8560081976655523119240) (lf 1008923972329013334) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 66526426882133) (lf 3375425) (lf 963862687287787560))) (node (node (node (lf 614411) (lf 8412553066105004310580) (lf 614411) (lf 614411)) (node (lf 1107989974220161190) (lf 6493974571253223391252) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 13134550210374361710628) (lf 702645109585575960)) (node (node (lf 2214797335) (lf 981884780365283382) (lf 2214797335) (lf 2214797335)) (node (lf 15436792007) (lf 8560226106682844512324) (lf 15436792007) (lf 15436792007)) (lf 876645) (lf 8043744270026546003992)) (node (node (lf 123705863905425) (lf 1080989262411497544) (lf 123705863905425) (lf 123705863905425)) (lf 62128917192781) (lf 16577781943) (lf 7527046293573482151976)) (node (node (lf 26941055131661) (lf 8634103170363527299168) (lf 26941055131661) (lf 26941055131661)) (lf 66526963769369) (lf 3490135) (lf 7896017206044386557996))) (node (node (node (lf 1433745) (lf 8412634130898297126964) (lf 1433745) (lf 1433745)) (node (lf 991257) (lf 7674737329858134196246) (lf 991257) (lf 991257)) (lf 131407277777095) (lf 6641602569237720039448)) (node (node (lf 50031738724379) (lf 954863184614424630) (lf 50031738724379) (lf 50031738724379)) (lf 57729259970569) (lf 132507192090855) (lf 8633832917002489233436)) (node (node (lf 15369314469) (lf 981896877006602316) (lf 15369314469) (lf 15369314469)) (lf 6107603027) (lf 3227913) (lf 8486313014205142695976)) (node (node (lf 7449468967) (lf 6272523563778688778248) (lf 7449468967) (lf 7449468967)) (lf 122610245001371) (lf 3506533) (lf 837764096744439852))) (node (node (node (lf 14027202705) (lf 8486466143189543338036) (lf 14027202705) (lf 14027202705)) (node (lf 4228341815) (lf 7969759141945038684196) (lf 4228341815) (lf 4228341815)) (lf 62129454243881) (lf 8855247886883911794712)) (node (node (lf 88521223397517) (lf 1080963974181027894) (lf 88521223397517) (lf 88521223397517)) (lf 128657491853515) (lf 16175194345) (lf 819740898920677404)) (node (node (lf 3288670247) (lf 8412724220483030745172) (lf 3288670247) (lf 3288670247)) (lf 118761551593620) (lf 3244321) (lf 8633913988392851816488)) (node (node (lf 132503030849709) (lf 6493992579054663139336) (lf 132503030849709) (lf 132503030849709)) (lf 123710025195727) (lf 3424627) (lf 8855392013067104190508)))) (node (node (node (node (lf 882795696851353736) (lf 7822239241346715402292) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 3557072917) (lf 8560262102494514708488) (lf 3557072917) (lf 3557072917)) (lf 1859683) (lf 3506559)) (node (node (lf 47832447000599) (lf 8855473082258443518004) (lf 47832447000599) (lf 47832447000599)) (node (lf 55530505183301) (lf 8560172060188781084734) (lf 55530505183301) (lf 55530505183301)) (lf 131957033582760) (lf 83570937364504)) (node (node (lf 6509830175) (lf 1026937269984591944) (lf 6509830175) (lf 6509830175)) (lf 13893198023) (lf 1859763) (lf 8412724189696705167388)) (node (node (lf 1400875) (lf 1035945570093285462) (lf 1400875) (lf 1400875)) (lf 53332287348761) (lf 3424585) (lf 8855464068462118993960))) (node (node (node (lf 9887797121270329483274) (lf 954862082686779444) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 450613) (lf 7305649324896429572116) (lf 450613) (lf 450613)) (lf 125909249589412) (lf 8412417942723020161048)) (node (node (lf 2214797321) (lf 1053942375476953142) (lf 2214797321) (lf 2214797321)) (node (lf 40136939708425) (lf 8191327255104513048646) (lf 40136939708425) (lf 40136939708425)) (lf 925773) (lf 981868289704280088)) (node (node (lf 1008894837821472912) (lf 1080992560946430024) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 123709085573325) (lf 7449862207) (lf 8633850937998068514856)) (node (node (lf 97318390292621) (lf 8855491120846208843872) (lf 97318390292621) (lf 97318390292621)) (lf 123709622509721) (lf 3490139) (lf 8486313016404165951532))) (node (node (node (lf 1695919) (lf 918833288083767348) (lf 1695919) (lf 1695919)) (node (lf 1414164371814629418) (lf 7969732118148251156512) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9076870068535266394278) (lf 774702706844860440)) (node (node (lf 120409073901723) (lf 981884782378696758) (lf 120409073901723) (lf 120409073901723)) (lf 57730333745161) (lf 131407411994831) (lf 7895981168451274506268)) (node (node (lf 15369412773) (lf 1026932873280389196) (lf 15369412773) (lf 15369412773)) (lf 14430150867) (lf 3162383) (lf 6863008542915004121128)) (node (node (lf 12819243183) (lf 7231799291609604079624) (lf 12819243183) (lf 12819243183)) (lf 122060489179290) (lf 3457383) (lf 1035922479140896812))) (node (node (node (lf 29139004497941) (lf 8265123228703135580212) (lf 29139004497941) (lf 29139004497941)) (node (lf 516127) (lf 8560081975002093977638) (lf 516127) (lf 516127)) (lf 66528037642341) (lf 7527091320773662916632)) (node (node (lf 86321998758028) (lf 918836586618650682) (lf 86321998758028) (lf 86321998758028)) (lf 5436448781) (lf 16175194289) (lf 8412553052910864777244)) (node (node (lf 3288670217) (lf 8634103163766457532500) (lf 3288670217) (lf 3288670217)) (lf 103367511405016791359471638) (lf 3309863) (lf 1080956277062434856)) (node (node (lf 132503030833297) (lf 8560081958509419560968) (lf 132503030833297) (lf 132503030833297)) (lf 122610245099679) (lf 3252619) (lf 963864886311043116))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1008900882584829996) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1466419) (lf 8560145008904202862600) (lf 1466419) (lf 1466419)) (lf 1843297) (lf 3473785)) (node (node (lf 99516339658901) (lf 981883682867068980) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015844192414) (lf 7969849217236121141290) (lf 105015844192414) (lf 105015844192414)) (lf 57731139051561) (lf 8633895965198249279512)) (node (node (lf 10805829787) (lf 963872582892437562) (lf 10805829787) (lf 10805829787)) (lf 114362968260748) (lf 1085498367650955440) (lf 1053928081825792028)) (node (node (lf 128104984289447) (lf 1035944470581657684) (lf 128104984289447) (lf 128104984289447)) (lf 9076798002144061571222) (lf 3424565) (lf 918826691014000680))) (node (node (node (lf 9740061028098951421958) (lf 8486322028001467220020) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 99517749035156) (lf 7969732107153134878732) (lf 99517749035156) (lf 99517749035156)) (lf 15772475619) (lf 918833285130780679)) (node (node (lf 118209782210711) (lf 837769591081353270) (lf 118209782210711) (lf 118209782210711)) (node (lf 15369609413) (lf 7969930293024530235454) (lf 15369609413) (lf 15369609413)) (lf 131407411765419) (lf 7896161310237346398232)) (node (node (lf 87046200935750735069642768) (lf 1053959967663112264) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 16040845519) (lf 8121147479) (lf 1026906485001322524)) (node (node (lf 129205167038635) (lf 8486529214475047567450) (lf 129205167038635) (lf 129205167038635)) (lf 66526963769429) (lf 3424597) (lf 1053934679835361320))) (node (node (node (lf 112711552868493) (lf 1053941275965325364) (lf 112711552868493) (lf 112711552868493)) (node (lf 434217) (lf 8191327227616722354196) (lf 434217) (lf 434217)) (lf 57731273252903) (lf 6641584554839210524696)) (node (node (lf 720660063086346376) (lf 8412634131997808754742) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 48933166964745) (lf 8191327260602071187536) (lf 48933166964745) (lf 48933166964745)) (lf 1957999) (lf 8855464059666025971736)) (node (node (lf 55528894275619) (lf 8634031101774372962380) (lf 55528894275619) (lf 55528894275619)) (lf 1080987069898670284) (lf 1974497) (lf 810740296735686696)) (node (node (lf 95119165653132) (lf 8855491123045232099428) (lf 95119165653132) (lf 95119165653132)) (lf 123159866687640) (lf 3408225) (lf 819749695013699628))) (node (node (node (lf 5435957257) (lf 8486457135990288580660) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 8781541979780278698016) (lf 105015911211163) (lf 105015911211163)) (lf 1908841) (lf 7822230218754297856024)) (node (node (lf 1286173) (lf 8634103147273783115830) (lf 1286173) (lf 1286173)) (lf 99740291179273090748661770) (lf 1080995317645164718) (lf 7527082315773431414812)) (node (node (lf 127005338443943) (lf 8265105231896812109908) (lf 127005338443943) (lf 127005338443943)) (lf 1531272257522515988) (lf 3277079) (lf 8043600163634562908200)) (node (node (lf 12819226791) (lf 7010483398720960593928) (lf 12819226791) (lf 12819226791)) (lf 6510338135) (lf 3539307) (lf 8412634126500250615852)))) (node (node (node (node (lf 1613961) (lf 1035922480349102124) (lf 1613961) (lf 1613961)) (node (lf 3959840787) (lf 8560172030501967134728) (lf 3959840787) (lf 3959840787)) (lf 1585320401457250336) (lf 3219847)) (node (node (lf 117110136316053) (lf 8855446060660679245876) (lf 117110136316053) (lf 117110136316053)) (node (lf 516145) (lf 7969876242132420296752) (lf 516145) (lf 516145)) (lf 66527500509225) (lf 918817891968155672)) (node (node (lf 10671579287) (lf 8634103149472806371386) (lf 10671579287) (lf 10671579287)) (lf 6376005711) (lf 811091) (lf 8412670146501176623132)) (node (node (lf 128104447385737) (lf 8412697199984778100822) (lf 128104447385737) (lf 128104447385737)) (lf 1777753) (lf 3506491) (lf 8634031081983163662376))) (node (node (node (lf 106507) (lf 837768491569725492) (lf 106507) (lf 106507)) (node (lf 3691307031) (lf 7969849200743446724620) (lf 3691307031) (lf 3691307031)) (lf 6778806309) (lf 112158239719435)) (node (node (lf 117659959279767) (lf 918834384642572342) (lf 117659959279767) (lf 117659959279767)) (node (lf 56630687899719) (lf 7674737355146901635140) (lf 56630687899719) (lf 56630687899719)) (lf 130857655943338) (lf 8634031073187070640152)) (node (node (lf 88521223381137) (lf 123153356161096) (lf 88521223381137) (lf 88521223381137)) (lf 53331750395977) (lf 974903) (lf 1080949680529866780)) (node (node (lf 128655344124075) (lf 1053962167626055770) (lf 128655344124075) (lf 128655344124075)) (lf 66526426865689) (lf 3359063) (lf 810742495758942252))) (node (node (node (lf 112711552966797) (lf 7896125296833490157620) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120606745) (lf 7969849206241004863510) (lf 8120606745) (lf 8120606745)) (lf 108203214782563847118569510) (lf 8412471985918548705304)) (node (node (lf 972865490711134344) (lf 8265096208204882935862) (lf 972865490711134344) (lf 972865490711134344)) (lf 44535120437257) (lf 7449960551) (lf 1080947481506611224)) (node (node (lf 125905692598437) (lf 8855401037858544992332) (lf 125905692598437) (lf 125905692598437)) (lf 1080987069898653840) (lf 3514795) (lf 8043591156435308150824)) (node (node (lf 3154468903) (lf 1080990362460094566) (lf 3154468903) (lf 3154468903)) (lf 1558297154224275482) (lf 3539297) (lf 8633895976193365557292))) (node (node (node (lf 11879456905) (lf 8043744285419708792884) (lf 11879456905) (lf 11879456905)) (node (lf 104466155389082) (lf 8781623044573571514400) (lf 104466155389082) (lf 104466155389082)) (lf 57731273498665) (lf 8412526029114077249560)) (node (node (lf 1279039888305635340) (lf 1035927977907241014) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 129207314800843) (lf 62129856716849) (lf 8855247889082935050268)) (node (node (lf 126456052433063) (lf 963886876543598676) (lf 126456052433063) (lf 126456052433063)) (lf 118761551708308) (lf 3473693) (lf 8855256902879259574312)) (node (node (lf 3288703017) (lf 7969714090555602108424) (lf 3288703017) (lf 3288703017)) (lf 6376054815) (lf 3482023) (lf 918828890037256236)))) (node (node (node (node (lf 1351829) (lf 6863008549512073887796) (lf 1351829) (lf 1351829)) (node (lf 1482805) (lf 7969930263337716285448) (lf 1482805) (lf 1482805)) (lf 15101272225) (lf 3408255)) (node (node (lf 14295670933) (lf 8855464075059188760628) (lf 14295670933) (lf 14295670933)) (node (lf 1613893) (lf 7305793463174249873470) (lf 1613893) (lf 1613893)) (lf 132506789388457) (lf 1026904284635660312)) (node (node (lf 14966579351) (lf 112158239719496) (lf 14966579351) (lf 14966579351)) (lf 14027448519) (lf 2023635) (lf 8634040082585348653084)) (node (node (lf 1044928033423917192) (lf 8486529212276024311894) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 48934106603545) (lf 3522881) (lf 981877085797302312))) (node (node (node (lf 1155085) (lf 8633913994989921583156) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161174) (lf 7010483405318030360596) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 127558718603460) (lf 7822122132363240767512)) (node (node (lf 1677910025) (lf 1008906378532159542) (lf 1677910025) (lf 1677910025)) (node (lf 126458200178887) (lf 8560262135479863541828) (lf 126458200178887) (lf 126458200178887)) (lf 876621) (lf 8265105198911463276568)) (node (node (lf 725166411895472272) (lf 125352379449416) (lf 725166411895472272) (lf 725166411895472272)) (lf 62128917192777) (lf 16577650871) (lf 7895981175048344272936)) (node (node (lf 24741897609229) (lf 8855464099248444571744) (lf 24741897609229) (lf 24741897609229)) (lf 66526426767385) (lf 3359067) (lf 8043591158634331406380))) (node (node (node (lf 1695889) (lf 8486421107193269551156) (lf 1695889) (lf 1695889)) (node (lf 8120508441) (lf 8191075029336124031002) (lf 8120508441) (lf 8120508441)) (lf 131407277777063) (lf 6715389545532692463640)) (node (node (lf 102815008792731) (lf 8634040096878999814198) (lf 102815008792731) (lf 102815008792731)) (lf 57730333810761) (lf 132507192090831) (lf 756690507358601244)) (node (node (lf 12148121765) (lf 1008918474770874444) (lf 12148121765) (lf 12148121765)) (lf 5704933443) (lf 3293449) (lf 8633886966795087544360)) (node (node (lf 7449600047) (lf 6493884492663606050824) (lf 7449600047) (lf 7449600047)) (lf 120410684874907) (lf 3359079) (lf 918828887084433452))) (node (node (node (lf 7674638256168252833928) (lf 8634040095779488186420) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 516155) (lf 7969786163542802956324) (lf 516155) (lf 516155)) (lf 66527500755017) (lf 810731503863889944)) (node (node (lf 86322065875085) (lf 102262635036730) (lf 86322065875085) (lf 86322065875085)) (lf 128657491869899) (lf 132507192074449) (lf 8264961085922410414108)) (node (node (lf 26940786663433) (lf 8634085149367948017748) (lf 26940786663433) (lf 26940786663433)) (lf 1761367) (lf 3162407) (lf 837761897721184296)) (node (node (lf 132503030849705) (lf 6494001586253917896712) (lf 132503030849705) (lf 132503030849705)) (lf 123710025162959) (lf 3473779) (lf 954857687056285740)))) (node (node (node (node (lf 73735) (lf 7896026217641687826484) (lf 73735) (lf 73735)) (node (lf 1387137825643986964) (lf 8781623031379431981064) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6913040483) (lf 3539327)) (node (node (lf 84022336846697872777953286) (lf 1035926878395613236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55531042054213) (lf 7674737351848366751806) (lf 55531042054213) (lf 55531042054213)) (lf 131957033566376) (lf 7822338305145354944536)) (node (node (lf 2214830105) (lf 1053958868151468104) (lf 2214830105) (lf 2214830105)) (lf 14966972619) (lf 1728691) (lf 1008892086491807772)) (node (node (lf 32438747504683) (lf 1053959968602800214) (lf 32438747504683) (lf 32438747504683)) (lf 66526426882121) (lf 3457353) (lf 1026913082071089192))) (node (node (node (lf 11611021453) (lf 963869282075738164) (lf 11611021453) (lf 11611021453)) (node (lf 8120623157) (lf 8560027921910960783380) (lf 8120623157) (lf 8120623157)) (lf 127558718357668) (lf 8633778871607937433624)) (node (node (lf 5972959257) (lf 1080963973643829302) (lf 5972959257) (lf 5972959257)) (node (lf 48933703852103) (lf 8560262136579375169606) (lf 48933703852103) (lf 48933703852103)) (lf 925741) (lf 8412724187497681911832)) (node (node (lf 1008894837687255184) (lf 128650914381896) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 132505178595533) (lf 210014640652382) (lf 8855211866882985787432)) (node (node (lf 95119232770189) (lf 1053965466160939104) (lf 95119232770189) (lf 95119232770189)) (lf 123709622493337) (lf 3539291) (lf 8633886968994110799916))) (node (node (node (lf 113261375897744) (lf 7896161325630509187124) (lf 113261375897744) (lf 113261375897744)) (node (lf 1414164371814629402) (lf 7231916398394055458848) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 8781695141208057757862) (lf 6715425574329711493144)) (node (node (lf 102265185861787) (lf 8412724203990356328502) (lf 102265185861787) (lf 102265185861787)) (lf 99135754527527676485877828) (lf 131407411994799) (lf 8043555121041219354652)) (node (node (lf 1026919682631073957) (lf 1035940072535146572) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14698586323) (lf 3211535) (lf 819747495990444072)) (node (node (lf 16040468655) (lf 7305586267904576503816) (lf 16040468655) (lf 16040468655)) (lf 120410617757850) (lf 3391851) (lf 1053936877918814252))) (node (node (node (lf 46731190542357) (lf 8412697181293080428596) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228341815) (lf 7305766428382346068006) (lf 4228341815) (lf 4228341815)) (lf 62129454227529) (lf 7822239225953552613400)) (node (node (lf 87971467526284) (lf 8634031091878768312378) (lf 87971467526284) (lf 87971467526284)) (lf 114912724082885) (lf 132507191877809) (lf 837755300651417628)) (node (node (lf 7046832169) (lf 8855464092651374805076) (lf 7046832169) (lf 7046832169)) (lf 103367511432038939215052822) (lf 3195179) (lf 92367030386728)) (node (node (lf 132503030800529) (lf 7231979435594699227144) (lf 132503030800529) (lf 132503030800529)) (lf 1008928926708973774) (lf 3375481) (lf 8412697176895033917484))))) (node (node (node (node (node (lf 1155209) (lf 8634103141776224976940) (lf 1155209) (lf 1155209)) (node (lf 3959857203) (lf 7305793433487435923464) (lf 3959857203) (lf 3959857203)) (lf 53332689952801) (lf 3506553)) (node (node (lf 117108525703317) (lf 8412724202890844700724) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015844126878) (lf 7969849220534656024624) (lf 105015844126878) (lf 105015844126878)) (lf 66528037642313) (lf 8855256894083166552088)) (node (node (lf 10805829783) (lf 8634085135074296856634) (lf 10805829783) (lf 10805829783)) (lf 112713499443340) (lf 974947) (lf 85769960620060)) (node (node (lf 128104447402121) (lf 8855491114249139077204) (lf 128104447402121) (lf 128104447402121)) (lf 9076770979996205891734) (lf 3359035) (lf 7896161319033439420456))) (node (node (node (lf 9740205143287027277830) (lf 8633895980591412068404) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148048020) (lf 7969759128750899150860) (lf 12148048020) (lf 12148048020)) (lf 128658297356515) (lf 1053941275965161479)) (node (node (lf 100066162573463) (lf 8264979114614571089974) (lf 100066162573463) (lf 100066162573463)) (node (lf 15369674949) (lf 8191327250706466537534) (lf 15369674949) (lf 15369674949)) (lf 129207851638955) (lf 8043735262827291246616)) (node (node (lf 88521357631641) (lf 117655797940296) (lf 88521357631641) (lf 88521357631641)) (lf 1712209) (lf 8121147447) (lf 1035913684256079900)) (node (node (lf 129205167055019) (lf 8634103167064992415834) (lf 129205167055019) (lf 129205167055019)) (lf 53332287332377) (lf 3473749) (lf 1080956277599633448))) (node (node (node (lf 11611119757) (lf 1080962874132201524) (lf 11611119757) (lf 11611119757)) (node (lf 434201) (lf 8781623037976501747732) (lf 434201) (lf 434201)) (lf 61029808136231) (lf 6715371531134182948888)) (node (node (lf 7969714099905612644488) (lf 8633995060882726027318) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259986953) (lf 8560262142076933308496) (lf 57729259986953) (lf 57729259986953)) (lf 62129856929895) (lf 1026904285978066968)) (node (node (lf 55528894308389) (lf 8855392030659290234956) (lf 55528894308389) (lf 55528894308389)) (lf 1008921229322190992) (lf 1966304) (lf 7527082322370501181480)) (node (node (lf 96768634421388) (lf 1053967665184194660) (lf 96768634421388) (lf 96768634421388)) (lf 123159866671256) (lf 3440993) (lf 7527091331768779194412))) (node (node (node (lf 5436088337) (lf 8634031088580233429044) (lf 5436088337) (lf 5436088337)) (node (lf 102816351084699) (lf 8191291205416773091360) (lf 102816351084699) (lf 102816351084699)) (lf 62129454243941) (lf 7896017195049270280216)) (node (node (lf 18143888236557) (lf 8855464076158700388406) (lf 18143888236557) (lf 18143888236557)) (lf 120410416455883) (lf 1076488969238724782) (lf 8043591149838238384156)) (node (node (lf 127005875314855) (lf 8412679184486756958292) (lf 127005875314855) (lf 127005875314855)) (lf 1531270608053633044) (lf 3375389) (lf 8264961092519480180776)) (node (node (lf 16040452263) (lf 7231844327605877866504) (lf 16040452263) (lf 16040452263)) (lf 6510338127) (lf 3285391) (lf 8486421102795223040044)))) (node (node (node (node (lf 1220749) (lf 8855491092258906521644) (lf 1220749) (lf 1220749)) (node (lf 12282405043) (lf 7674737322161552801800) (lf 12282405043) (lf 12282405043)) (lf 1585320401054597152) (lf 3416479)) (node (node (lf 12147990677) (lf 1008905280631341108) (lf 12147990677) (lf 12147990677)) (node (lf 516129) (lf 8781541988576371720240) (lf 516129) (lf 516129)) (lf 132506789404901) (lf 954846689523990552)) (node (node (lf 12819095707) (lf 1026922977675739194) (lf 12819095707) (lf 12819095707)) (lf 7449747535) (lf 679987) (lf 8634031075386093895708)) (node (node (lf 792726454291169416) (lf 981902374564741206) (lf 792726454291169416) (lf 792726454291169416)) (lf 53332287348821) (lf 3522875) (lf 954855488033030184))) (node (node (node (lf 221195) (lf 7527109350565335220276) (lf 221195) (lf 221195)) (node (lf 105015642742935) (lf 8191327223218675843084) (lf 105015642742935) (lf 105015642742935)) (lf 7047258181) (lf 6641530511643681980440)) (node (node (lf 1253401) (lf 954863182198407222) (lf 1253401) (lf 1253401)) (node (lf 14362984647) (lf 7969885260326791331908) (lf 14362984647) (lf 14362984647)) (lf 129207784521898) (lf 8855392002071987912728)) (node (node (lf 123705863938201) (lf 1035953265466703944) (lf 123705863938201) (lf 123705863938201)) (lf 62127843418185) (lf 7986798679) (lf 6641602578033813061672)) (node (node (lf 1417261) (lf 1080983765390327898) (lf 1417261) (lf 1417261)) (lf 66526963769417) (lf 3408215) (lf 7527082324569524437036))) (node (node (node (lf 81605370723245044590002182) (lf 8043699249423435006004) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 335897) (lf 7305793441184017317910) (lf 335897) (lf 335897)) (lf 128108608643271) (lf 8486258962213521129496)) (node (node (lf 972865490711117960) (lf 8412670160794827784246) (lf 972865490711117960) (lf 972865490711117960)) (lf 57730333745221) (lf 7449927727) (lf 6346436651858344083484)) (node (node (lf 12148088997) (lf 963882478497087564) (lf 12148088997) (lf 12148088997)) (lf 1728595) (lf 3383707) (lf 8264952085320225423400)) (node (node (lf 7449468971) (lf 1080992561483350122) (lf 7449468971) (lf 7449468971)) (lf 1558295504352788506) (lf 3391845) (lf 8855256905078282829868))) (node (node (node (lf 11879587985) (lf 8265105214304626065460) (lf 11879587985) (lf 11879587985)) (node (lf 102816283967642) (lf 8560289137286418513952) (lf 102816283967642) (lf 102816283967642)) (lf 66528037642343) (lf 8486313005409049673752)) (node (node (lf 1279038238836817932) (lf 8855491097756464660534) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 119860593524939) (lf 7584161873) (lf 810733702887145500)) (node (node (lf 1384489) (lf 8412697198885266473044) (lf 1384489) (lf 1384489)) (lf 972894631594852500) (lf 3490077) (lf 819747499211669544)) (node (node (lf 91882494582086001678942224) (lf 8191075019440519381000) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 105784551419033653416149022) (lf 3359091) (lf 8265096202707324796972)))) (node (node (node (node (lf 1613973) (lf 819754093060210740) (lf 1613973) (lf 1613973)) (node (lf 3557187621) (lf 8560226073697495678984) (lf 3557187621) (lf 3557187621)) (lf 15101206689) (lf 3441023)) (node (node (lf 954862087519273109) (lf 1026919679140855860) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 46734143692867) (lf 7674728344649111994430) (lf 46734143692867) (lf 46734143692867)) (lf 131957033582820) (lf 1035911484024619032)) (node (node (lf 14966841503) (lf 963886874261880904) (lf 14966841503) (lf 14966841503)) (lf 14966989007) (lf 2023603) (lf 963856090218020892)) (node (node (lf 1044931881915957384) (lf 8855464093750886432854) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 53332287348809) (lf 3547567) (lf 1008898683561574440))) (node (node (node (lf 42334217805837) (lf 837768494790950964) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107986125593821334) (lf 7969714097152671875092) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 127558718603428) (lf 7895909108658213191704)) (node (node (lf 5972893719) (lf 1026920777310076982) (lf 5972893719) (lf 5972893719)) (node (lf 44535120453701) (lf 7969930297422576746566) (lf 44535120453701) (lf 44535120453701)) (lf 876589) (lf 963853891194765336)) (node (node (lf 1008894837821505688) (lf 1080990361923141704) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 53331750363153) (lf 8121032793) (lf 8264916056523206393896)) (node (node (lf 26941055082509) (lf 1026943868396666976) (lf 26941055082509) (lf 26941055082509)) (lf 123709622509781) (lf 3391835) (lf 8264952087519248678956))) (node (node (node (lf 1433759) (lf 8633995059783214399540) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 7969849208440028119066) (lf 1531963) (lf 1531963)) (lf 128108608413863) (lf 8412490000317058220056)) (node (node (lf 120407194837147) (lf 963870383869182006) (lf 120407194837147) (lf 120407194837147)) (lf 48933703852041) (lf 132507192090799) (lf 6641602571436743295004)) (node (node (lf 125906229502117) (lf 8634103159368411021388) (lf 125906229502117) (lf 125906229502117)) (lf 5704933395) (lf 3178765) (lf 8855247895680004816936)) (node (node (lf 11879702699) (lf 5903633718300100444168) (lf 11879702699) (lf 11879702699)) (lf 122060489244874) (lf 3408231) (lf 954857684640268332))) (node (node (node (lf 1812127763) (lf 8855401024664405458996) (lf 1812127763) (lf 1812127763)) (node (lf 516151) (lf 7969849213937586257956) (lf 516151) (lf 516151)) (lf 66527500754985) (lf 6863008534118911098904)) (node (node (lf 87971467575444) (lf 7896125300132025040954) (lf 87971467575444) (lf 87971467575444)) (lf 1679437) (lf 132507192074417) (lf 8633895967397272535068)) (node (node (lf 2751782921) (lf 1008922872817385556) (lf 2751782921) (lf 2751782921)) (lf 103367511432038939215151174) (lf 3211559) (lf 1026913080728682536)) (node (node (lf 97318390276241) (lf 8560036922513145774088) (lf 97318390276241) (lf 97318390276241)) (lf 123710025162911) (lf 3506547) (lf 8412679162496524402732)))) (node (node (node (node (lf 188423) (lf 8043600170231632674868) (lf 188423) (lf 188423)) (node (lf 99517816152213) (lf 7305604284502109274124) (lf 99517816152213) (lf 99517816152213)) (lf 7181492323) (lf 810742494416699399)) (node (node (lf 84023517546404981246148614) (lf 8855491096656953032756) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55531042086981) (lf 7969885257028256448574) (lf 55531042086981) (lf 55531042086981)) (lf 1925227) (lf 8412634115505134338072)) (node (node (lf 6509830173) (lf 116556286296136) (lf 6509830173) (lf 6509830173)) (lf 16040714443) (lf 135255098540210) (lf 8486529180390187106332)) (node (node (lf 90068884478223274941366282) (lf 1080981566367072342) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48934106505241) (lf 3195211) (lf 8855473075661373751336))) (node (node (node (lf 13758505101) (lf 1008905279020531764) (lf 13758505101) (lf 13758505101)) (node (lf 450601) (lf 7969849205141493235732) (lf 450601) (lf 450601)) (lf 1892455) (lf 8855139800492854706200)) (node (node (lf 5972893705) (lf 100063611781174) (lf 5972893705) (lf 5972893705)) (node (lf 57729796874311) (lf 8781623065464292442182) (lf 57729796874311) (lf 57729796874311)) (lf 827469) (lf 8634085116382599184408)) (node (node (lf 2617548835) (lf 131949449314376) (lf 2617548835) (lf 2617548835)) (lf 132506252353741) (lf 210014640652350) (lf 774711502937882664)) (node (node (lf 792728653582860428) (lf 1080987063925211232) (lf 792728653582860428) (lf 792728653582860428)) (lf 123159866687700) (lf 3318163) (lf 8855247897879028072492))) (node (node (node (lf 1140957193) (lf 8043735278220454035508) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814563866) (lf 7305703374689027883040) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9076843046387410583718) (lf 6862999526919656341528)) (node (node (lf 119857371906203) (lf 8634085132875273601078) (lf 119857371906203) (lf 119857371906203)) (lf 99135754527523827993837576) (lf 1080995317913796814) (lf 774704905868115996)) (node (node (lf 1368103) (lf 8855491109851092566092) (lf 1368103) (lf 1368103)) (lf 14698602707) (lf 3260687) (lf 7527091329569755938856)) (node (node (lf 11745452199) (lf 7674521149379438624776) (lf 11745452199) (lf 11745452199)) (lf 1826911) (lf 3441003) (lf 94566053642284))) (node (node (node (lf 46732801155093) (lf 8486484157588052852788) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911309487) (lf 8560145025396877279270) (lf 105015911309487) (lf 105015911309487)) (lf 62129454227497) (lf 7896026202248525037592)) (node (node (lf 2214846487) (lf 8855392020763685584954) (lf 2214846487) (lf 2214846487)) (lf 114912724082829) (lf 16175145169) (lf 954848888547246108)) (node (node (lf 7046766601) (lf 1026937271326900308) (lf 7046766601) (lf 7046766601)) (lf 119311441649815) (lf 3178801) (lf 8412634124301227360296)) (node (node (lf 797232803100295312) (lf 7305766411889671651336) (lf 797232803100295312) (lf 797232803100295312)) (lf 1008928926708973726) (lf 3408249) (lf 8634058105779951190060))))) (node (node (node (node (node (lf 1220745) (lf 8855464070661142249516) (lf 1220745) (lf 1220745)) (node (lf 3959873587) (lf 7674728314962298044424) (lf 3959873587) (lf 3959873587)) (lf 1585320401457315920) (lf 3539321)) (node (node (lf 12147957909) (lf 8486511179185817124916) (lf 12147957909) (lf 12147957909)) (node (lf 105015575691422) (lf 8560145030894435418160) (lf 105015575691422) (lf 105015575691422)) (lf 66528037642281) (lf 819738703118647320)) (node (node (lf 12819112095) (lf 1008908579166224442) (lf 12819112095) (lf 12819112095)) (lf 114362968211596) (lf 974931) (lf 918820093944234012)) (node (node (lf 97318121808009) (lf 1053958869091172436) (lf 97318121808009) (lf 97318121808009)) (lf 9076798002144061472918) (lf 3391803) (lf 8265096200508301541416))) (node (node (node (lf 11342651529) (lf 8855256909476329340980) (lf 11342651529) (lf 11342651529)) (node (lf 1499191) (lf 7969786150348663422988) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 1053941275965161483)) (node (node (lf 117658348617879) (lf 8412553067204515938358) (lf 117658348617879) (lf 117658348617879)) (node (lf 125358554316997) (lf 8560262132181328658494) (lf 125358554316997) (lf 125358554316997)) (lf 130857656139978) (lf 8265096191712208519192)) (node (node (lf 123705863954589) (lf 119854821228616) (lf 123705863954589) (lf 123705863954589)) (lf 53331750412361) (lf 974951) (lf 8855491083462813499420)) (node (node (lf 102266259734699) (lf 1026940569861783642) (lf 102266259734699) (lf 102266259734699)) (lf 66526426865737) (lf 3490133) (lf 6715425585324827770924))) (node (node (node (lf 13758603405) (lf 98964100153396) (lf 13758603405) (lf 13758603405)) (node (lf 991285) (lf 7010483406417541988374) (lf 991285) (lf 991285)) (lf 108203214782563847118798918) (lf 756688305114120216)) (node (node (lf 972865490711134356) (lf 8855355989767643299894) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 48933703852101) (lf 8560289168072744091736) (lf 48933703852101) (lf 48933703852101)) (lf 7584211051) (lf 1035911485232824344)) (node (node (lf 99517413531813) (lf 954875279242330188) (lf 99517413531813) (lf 99517413531813)) (lf 1080978823360118928) (lf 3260675) (lf 7822230227550390878248)) (node (node (lf 3288719403) (lf 1080989262948466788) (lf 3288719403) (lf 3288719403)) (lf 1794139) (lf 3490145) (lf 8264961094718503436332))) (node (node (node (lf 5436219409) (lf 8855392017465150701620) (lf 5436219409) (lf 5436219409)) (node (lf 104466155454634) (lf 8191327234213792120864) (lf 104466155454634) (lf 104466155454634)) (lf 66527500755045) (lf 8043591147639215128600)) (node (node (lf 15944730714125) (lf 1026920778652483638) (lf 15944730714125) (lf 15944730714125)) (lf 129206509478091) (lf 1974385) (lf 8412526031313100505116)) (node (node (lf 100067236446375) (lf 8634040113371674230868) (lf 100067236446375) (lf 100067236446375)) (lf 1531272257522401300) (lf 3391773) (lf 8412535045109425029160)) (node (node (lf 16040583343) (lf 7305631303900850290696) (lf 16040583343) (lf 16040583343)) (lf 6510338079) (lf 3342703) (lf 8633995055385167888428)))) (node (node (node (node (lf 1351821) (lf 1053936878858616876) (lf 1351821) (lf 1351821)) (node (lf 12550840499) (lf 7969885227341442498568) (lf 12550840499) (lf 12550840499)) (lf 15101321425) (lf 3359103)) (node (node (lf 14295474325) (lf 8486529193584326639668) (lf 14295474325) (lf 14295474325)) (node (lf 401441) (lf 8191327243009885143088) (lf 401441) (lf 401441)) (lf 128108608659625) (lf 963853888912949272)) (node (node (lf 14966579355) (lf 1053944575440011322) (lf 14966579355) (lf 14966579355)) (lf 7449731143) (lf 1666396739890462770) (lf 8855392004271011168284)) (node (node (lf 1044931881915957412) (lf 8412724221582542372950) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 48934106603593) (lf 3350935) (lf 8265105207707556298792))) (node (node (node (lf 352267) (lf 8264979113515059462196) (lf 352267) (lf 352267)) (node (lf 855784546461073558) (lf 7231799298206673846292) (lf 855784546461073558) (lf 855784546461073558)) (lf 6778560549) (lf 6715317487938654404632)) (node (node (lf 18143619768329) (lf 963870381587365942) (lf 18143619768329) (lf 18143619768329)) (node (lf 15436726471) (lf 7969930296323065118788) (lf 15436726471) (lf 15436726471)) (lf 925803) (lf 954846691940007960)) (node (node (lf 123705863938193) (lf 1053967664244621384) (lf 123705863938193) (lf 123705863938193)) (lf 44535388905489) (lf 16577781975) (lf 6715389554328785485864)) (node (node (lf 26941055131685) (lf 8486529217773582450784) (lf 26941055131685) (lf 26941055131685)) (lf 53332287234073) (lf 3424599) (lf 7822230229749414133804))) (node (node (node (lf 1302673) (lf 8265060178308352278580) (lf 1302673) (lf 1302673)) (node (lf 991273) (lf 7674728322658879438870) (lf 991273) (lf 991273)) (lf 128108608643239) (lf 756688308335345688)) (node (node (lf 1269787) (lf 8634031089679745056822) (lf 1269787) (lf 1269787)) (lf 48933166948361) (lf 110620845065368920025317422) (lf 6641584557038233780252)) (node (node (lf 125906229469349) (lf 8412697194487219961932) (lf 125906229469349) (lf 125906229469349)) (lf 5839167571) (lf 3178761) (lf 8412526037910170271784)) (node (node (lf 4228243495) (lf 6051162634893771505672) (lf 4228243495) (lf 4228243495)) (lf 122610245066907) (lf 3457381) (lf 819749698234925100))) (node (node (node (lf 14027071633) (lf 8412679166894570913844) (lf 14027071633) (lf 14027071633)) (node (lf 1564735) (lf 8781650066171335786528) (lf 1564735) (lf 1564735)) (lf 62129454243913) (lf 8633886957998994522136)) (node (node (lf 1279039888305586188) (lf 1053942376416755766) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 128656686547147) (lf 13577312605488242360368) (lf 6863008536317934354460)) (node (node (lf 22542605918217) (lf 981901275053113428) (lf 22542605918217) (lf 22542605918217)) (lf 117112082825364) (lf 3522845) (lf 8264979106917989695528)) (node (node (lf 97318524526761) (lf 6272631650169745866760) (lf 97318524526761) (lf 97318524526761)) (lf 123710025195735) (lf 3391859) (lf 8634031084182186917932)))) (node (node (node (node (lf 1613989) (lf 7527091336166825705524) (lf 1613989) (lf 1613989)) (node (lf 3557187605) (lf 8191327221019652587528) (lf 3557187605) (lf 3557187605)) (lf 1013431976446263456) (lf 3473791)) (node (node (lf 1237015) (lf 8634112153373526245428) (lf 1237015) (lf 1237015)) (node (lf 46734412161093) (lf 7969876249829001691198) (lf 46734412161093) (lf 46734412161093)) (lf 128108541542568) (lf 1080947480969412632)) (node (node (lf 1318945) (lf 1008922871206674504) (lf 1318945) (lf 1318945)) (lf 16040730831) (lf 1859795) (lf 981870488727535644)) (node (node (lf 1044931881915941000) (lf 1026938370838528086) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 66526963769431) (lf 3408201) (lf 8486529186987256873000))) (node (node (node (lf 9887652997286160605194) (lf 918833285130944564) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1107989974220062870) (lf 8781370836397368541204) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1044961022799544484) (lf 8043483061248158040088)) (node (node (lf 1677893641) (lf 1035927976699035702) (lf 1677893641) (lf 1677893641)) (node (lf 48933166964805) (lf 8560226107782356140102) (lf 48933166964805) (lf 48933166964805)) (lf 925797) (lf 8265123213309972791320)) (node (node (lf 1008894837821505680) (lf 126451891093576) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 62127843385361) (lf 1693419988264484952) (lf 8412490009113151242280)) (node (node (lf 97318390292645) (lf 1035951067651424352) (lf 97318390292645) (lf 97318390292645)) (lf 119311441764505) (lf 3440987) (lf 8412526040109193527340))) (node (node (node (lf 1695903) (lf 8855355988668131672116) (lf 1695903) (lf 1695903)) (node (lf 34638576115739) (lf 8191327230915257237530) (lf 34638576115739) (lf 34638576115739)) (lf 9076870068535266394310) (lf 8633850929201975492632)) (node (node (lf 120409073885339) (lf 8412697182392592056374) (lf 120409073885339) (lf 120409073885339)) (lf 57729796874249) (lf 132507192058031) (lf 7527046286976412385308)) (node (node (lf 15369347237) (lf 8855464088253328293964) (lf 15369347237) (lf 15369347237)) (lf 6107619411) (lf 3244301) (lf 810740299956912168)) (node (node (lf 11879702695) (lf 7010438362724686807048) (lf 11879702695) (lf 11879702695)) (lf 122060489244826) (lf 3424615) (lf 1008900880974020652))) (node (node (node (lf 1220629) (lf 963869284357554228) (lf 1220629) (lf 1220629)) (node (lf 516143) (lf 8781541981979301953572) (lf 516143) (lf 516143)) (lf 57731273269289) (lf 819738699897421848)) (node (node (lf 87971467575436) (lf 8855355991966666555450) (lf 87971467575436) (lf 87971467575436)) (lf 5436448837) (lf 16175194321) (lf 819740902141902876)) (node (node (lf 7046766631) (lf 8486529211176512684116) (lf 7046766631) (lf 7046766631)) (lf 103367511432038939215151126) (lf 3260711) (lf 1035920280117641256)) (node (node (lf 132503030833321) (lf 6494019600652427411464) (lf 132503030833321) (lf 132503030833321)) (lf 122610245099727) (lf 3539315) (lf 8855401020266358947884)))) (node (node (node (node (lf 319495) (lf 8264961099116549947444) (lf 319495) (lf 319495)) (node (lf 12148162724) (lf 7010483400919983849484) (lf 12148162724) (lf 12148162724)) (lf 15504023779) (lf 819754091852234759)) (node (node (lf 100615985504407) (lf 1053941276905127988) (lf 100615985504407) (lf 100615985504407)) (node (lf 125908377247941) (lf 8560181067388035842110) (lf 125908377247941) (lf 125908377247941)) (lf 13355938164155175485482) (lf 8855355973274968883224)) (node (node (lf 6509830169) (lf 1008923970718318664) (lf 6509830169) (lf 6509830169)) (lf 14966972615) (lf 991351) (lf 8634103132980131954716)) (node (node (lf 102816082665643) (lf 8412724223781565628506) (lf 102816082665643) (lf 102816082665643)) (lf 66526426882073) (lf 3375445) (lf 1035920281325846568))) (node (node (node (lf 95118293082253) (lf 1026919677798449204) (lf 95118293082253) (lf 95118293082253)) (node (lf 450585) (lf 8191246162823429537812) (lf 450585) (lf 450585)) (lf 61029942616135) (lf 702645112806801432)) (node (node (lf 119307817394327) (lf 7822338321638029361206) (lf 119307817394327) (lf 119307817394327)) (node (lf 44535120453641) (lf 8781650087062056714310) (lf 44535120453641) (lf 44535120453641)) (lf 827437) (lf 1008889887468552216)) (node (node (lf 2886000675) (lf 7896161338824648720460) (lf 2886000675) (lf 2886000675)) (lf 123709085556881) (lf 210014640521278) (lf 6715425583125804515368)) (node (node (lf 96768634470564) (lf 8855473108646722584676) (lf 96768634470564) (lf 96768634470564)) (lf 1008925627905638552) (lf 3342687) (lf 810742498980167724))) (node (node (node (lf 5435957261) (lf 8265096207105371308084) (lf 5435957261) (lf 5435957261)) (node (lf 1414162721943142426) (lf 7969849211738563002400) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 9076870068535266164902) (lf 810731500642664472)) (node (node (lf 119859250954395) (lf 1008906380142968886) (lf 119859250954395) (lf 119859250954395)) (lf 1663051) (lf 1080995317913796782) (lf 6715425576528734748700)) (node (node (lf 88858040197222780681601030) (lf 1053954471044661324) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 46734814781461) (lf 3326223) (lf 7822239234749645635624)) (node (node (lf 12819226795) (lf 7969669054559328321544) (lf 12819226795) (lf 12819226795)) (lf 53332690034775) (lf 3457387) (lf 7822338316140471222316))) (node (node (node (lf 46732801187861) (lf 8634058110177997701172) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911309471) (lf 8191327237512327004198) (lf 105015911309471) (lf 105015911309471)) (lf 66527500738633) (lf 8264961083723387158552)) (node (node (lf 4228128799) (lf 954865383637680186) (lf 4228128799) (lf 4228128799)) (lf 112713566560397) (lf 16175145137) (lf 963856087936204828)) (node (node (lf 97318121824421) (lf 8634112170965712289876) (lf 97318121824421) (lf 97318121824421)) (lf 9076798002144061571270) (lf 3211569) (lf 8633995053186144632872)) (node (node (lf 1080961229026328720) (lf 7674701293364533772296) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1008928926708908190) (lf 3424633) (lf 981879284820557868))))))
set_option maxRecDepth 524288 in
private def p21757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f8e2bf85fa97c30d745bc4bdf96960f2a5eec1df00b52f6e298851c8157042c0554bd98422099a5ebc04b01f52f565ea8bd70eae11f444a4bd7890e11e43a74bd591421d54240889297a70d3c1c6836297930d3c5e44bd187c62f3e3048bcd88122f2e2e3861897930e343048363178f168c30a4bc584ea2ca25e1c08304412f062408536977f0d741eb4bbd84de18225ddc5670b852ee61ad8368976f108421c82e9001e0c125dac04b03892ece28c843897630f842044baf86b60daa5d6c50b06c12eae1ad836e9753083c1114b6580962d925d3c04b01ae03e25cdc51f08420ba41ea8b9b094d2e961ad829f06dd2e8e0508ba18a660e225cfc53304650db61ac836c973b053c1124b9b89860f7429d4b998a2e2e5e21a8b95802e10ca5c9c35906d52e4606b8b8f85d20f6a5c6c29f08712e2e2998b89814208ca5c3c15515f12e160d1826c970710842534b8184e609725bfc2e907a92df62e1840696f714cc05083b707052de606b83d696ef00341834b718b7216d430c85c316e210225bac35116e716dc2d1836296e3147c146853e96df077c1424b6d828e18025b5c08f06dd2da6192840696cf0e8c1b1836100ee0a4c5b2c0fb060e045c192840c96c70d6c1ea455783e2155a097c12f024e016a5b0c57d0ac92d7e0d184a896bb108421a4b5b8346099a5acc1a3168f083c133425f840a097a5a2c091044903ae08e80ea95f70d441e645e58bb21792578c423094d28461fb875986ba0f52308c10b01b50f3e1e780dc8c1b0d741f783d48aa30c5c271454f86b20da209ec1070509007e09e85510a9e007a300c20d043d17de088805a8beb044c05245f3884210ca2f8c2850bd70a1c108826c8ae304542b845e789a6016a2ebc323070115c60f38af08ac70c5420041238ae2048a2b0c20504b1000e57d80028a1f1634287438183ce138a0f6c321055d071e0e381ed033901d62af856300e90b8e2d885ec846f006c2b08074845f14cc1184039845e145411b402b805600e2160c38107050096015802482bf118c160402385aa284200dc01b0045007e00f815e833b00bc0ce403180620b8a04ec01d0139172630085f08b5f18042eb45998c0216ba2cac6010b31159e30685668b2716542c9458d8b2a16322b7c5950add171e2e485c68b7317242dc45b18b9216c22d3c5c90b4d15b62e4856c8bbf17ac2ef45d98bd617622cdc5eb0b35173e2f585ce8a8f18442a345d38c22174a2c7c58f0bcd16fe2c785be8a1f17dc28745ed8bea143a2f2c5f30a1d151e2f6850e8007151c001455f803e157a03ac075003a1792377c3ff0802182e1ae83da845708ac00045ef821e01722dec7b3048e1ffa2cec1e109c90176038831500b500e602e80388af309d4377455f83962d122adc60b0b39155e0fc805a851308b4144404d8abe01322aac60d0bde143a2a9c2730eb1154600d816f0045000600d85510b7a15e40af8001168d154600d8553004501762aa804c806f156c02640258036017401b80250aa2155a5abc35707be0f2a5aac1d905092d4e08180fa96a3184c2c3c60d0b0d1aae1d388428c7718ec03c807d0e1918ee355807f0c75152e2a585a6969f075c0b34b4d869610225a5c6130b6b18342da45ff8c0217fa2d0c5b10b9218622c2c60d0b4115362a685848c1f091c48746098a520f8c29f45f9840e09ec12d457f8c22183c59b457b8ffe0fa43fc4577833a01342bb857a8ae315c42a8c5f90aa115f6308858483db15ec2bf81ec8aeb15f40f645598aea182c2bd45558ab218242aa4b4980ea026a2bfc60b0afd1576188805a813701342ae8afb013515ce26587b88a9f153c2b945e58202026a2bbc60b0ab5158e2b185e50aed2d1e04d80230ac315842a7c6090a9d176e30685da968b04fc0af457d809a15f430485588bd3078c0b445498a9217a25a1c51f0a7a2b7656e853696830c941804283829e087a140c28300aa0a0259fc3ad06661214583454b8a96181259ec0a104692cee29084730a6d2ce606880e8966f147c29f45818c1a160259ac083165d2cce0378136966314b41558374965f08341104b2d822a0a1402c840096572c8c2044591848e1eda2a6c54d0b212ca6295853e964f083c1104b25880e2c8e2d0860d0b852c861ac83b7163f02141b54b1d841e022c11045f18be2143a2b4c5690b4718042d14b1b8b7217242c54b198b3e16ce30885b2962f16cc30885fa962b01b40fe4b1386ea167c2d5c6110b552c460d4826a8b0718042c14b0f83be069a586c1dd03512c2e14f830096130ba41804b078a6e2c16203834b8bfe18042e243438686014c1a54b03871e2c061a7836095ff09a413681df03512bf618c82f285830b0450982bd141d0b065088a1505822832508c2d30576284257dc5e50ac52be6107821e870314bc1c08af786320aba57ac31905592bce18d82f295e30c8c02d413b8a22145c1c141358276013c09a4aef80aa04da576c06d03fd2bae0ed84e295d30c641764387870e144c1c043fd829e10ea1fdc3fd00ae0fea189c313055d2b9e17d831105d92b9618982ac8b9b18342e64ae38a36144c0b2823495c3146c289810b021a08ca56fc2e107992b762fd8adb8c22183a56cc14b02aa1d5256bc20704e2096256ac1dd02d52b4e1ef8ad186ae0f22567c39506562b2a566c241049e1daa565c2ab05b5) (ReplayFast.packedGroup 6 0x26e60248a2118fe26e402d827f0472237263fc04904de31fc03f811d19860d8c2d485850b26170c148840d03d20c946554cc5802e0c1a661c3a1071a248a65fc23911cd32561728cb904de016c510827f197e12c464a8cc1994a091c3918c53132d32fe65f89870482233a65fcca7048e1ca4629899a81cf0f5c28b80e7197b28840304c978c1221ca62bc6170a79039e1eb851b04d2067c28b8bbf05ca150c65c80e719720b94258805b04fe2884529c895104309044104a2185461c060ab843881cf09bc44486e910ca21cc60e811d17920f8c0248a5301ce28820a2c701028a323a51dc24713111e8624782008e4f091c63b4145997a0b942a18a41067e010c64b83070526005400b81c518ae07d40a28713896212bc31dc247138d05161c581450e4e169c65d838b06ce0d8431d807f069e0ee438947278c0a12dc63b8c511809051624d89850e4e270c4e689390f4201fc23f8145147532f62a182e51482010c64b80608e571cac03f8988997712dc4bc4cb9808632b265bc5c90bb932d612787549967132453c4caf8206016a380c0490e02323c1728caf192f325c658c2a3060d32be1728a41195a26cc4dcccad136212dc4dc4cad868207e4655c3071953005c0e24ca7848e26ea652c24713691c060248701191d110e2218adc994712c4650c24712f9327e1238986956f15f42e04701956e0b943808c97948201c4641c15703891c0655b82e50e0229041a08c968e03098c55b8325019e0b9464f8ca1069201c403781c500261c0263ec4af138d28c61d083a312651c7e1d083a3096224ca381c3a1074624ea380cc750e061c041d08c9119051c0625887008e071c0c5188c910e3d28c66488c7c8e070e84518870299430b941a08a40993f2adc1728a410682018255bcab7191d327643384af10c9326e1218788993313fc21a4c9792f625e425b8984956f0c1c1728017148207140fc85448ad301fc51b856906cd28de08e80e88e0324c455b8701098e047451b4c95919a09044be4c93823a29ba648c07f177704742068bbb01d128ce0ee81aa946301fc08e8a31051628ca647c1ab00aa036a646c3a107460e344924c8b87420e343474c89913e321e1208824990b209c12088a0990712bc2588720936712bc25889b29487221425888889483067c06c805a92f712bc258897a946b21842588864880b28d452084051485196e33982410cb53206265889898ff1c7c63ec4b70e4d31ee123872298f3091c3944c77939a12dc4e24c7583c21382639cc710a6e17f42c38c7309622e044184c73970220ca638c8950962227a637c24f0ea531b61d083a3108d31ae2ff8c0498932054120884684570e8c1d2867280c3018444884af1125018625b84b11139006e030801a83a3149c0e8417582ea08aa5f8c3b717e130ae1288c2a97cf119c5f349f983b227e226fc10f09bd0a260888288889f113c62443cf821e0f3a634c1dd034d319e24882ae98cb035c1ec4c6387ae146c1364c618646317e0f0805a989f035c6274c5d842208c262dc51908b9316628d8234969f083c134495582fe2d3a32ec251048e1972319c63318b212e425b895498b318cc4e184bd12b918ce25784b30962255a318c6330c620e9c31f4c5780e201b420b448988f61222243c47b08de12144e044718a62107c22b416f82de11b4243877682df1dec238893682bf05bc0af4187830e01ac100465f848e094432f402382de28540118a18956f20fc48c807f0e0105be0b78ab698ab093c3be4c5380fe2f22628c4891266121c3ba4489891212143cd446588ca11ec23c893697cb24cc5f2892c989f0d6c1eb4c4d821e036a56ec51f15ba14ea26fc31b07a20ffa26ec4dd00b2137a625c1a3037d31260c181d702d1311e1a88360988b16142e1840c98870d341c449e98bfa0d444f3c58506c1277621982c58a2e0dba091c9e513d20ad44f340af856a277200dc0af0246006a0e8c4c9088d05be16182bf058a2b1200fc1d102de007a5f8c53317e13106282844694cb299415f8a60956f2adc16a82d715752ade55a82d9156d30fe28b8511070930f624d849908bf107c21c445b88be144422d4c3b8a3e14ea61cc2e9094d30de0258306986b09cc59b4c33843210c24eacb2306cd07f61a78b30816b02d44ea41b7836e07f2618c15517672ecc10f42e38a5a0b8c59844a58946129422b422b816608aa617c1ab042209a2316c63f048e18b2144c1e3051130b6029805109c9284617f82ec8b1f0b9450844cf8b1e133a615c24d048a1d5a342c2510d0930a61238874984f148429b4c2586b2308e299851c984302842998c1f86ba0f5457b8388983b041c5ee4c1b85d20c1260cc53306fd305e1738302982b0f841e44c1380960702608c0ef0ad20d92607c155038530362d5837698172b6c29e4c098bda169c1b04c078bfa301628f85369807146410f4c01876a2e4a5ffc46308692ff61a8836297f709ec1ee8b2897f3107c28e4bf787c20f2a52aca5514be03945154bf583ba05a25f9c1d702fe05a2282c5050a160dd25f8c0a106b20e0c1c28bef863e0aba5f6c18102d12fae043822497d3043413180da94f3149c29e49f980da041c02d49f580da042402d42b386420aca0bcc1d5036e069a0b8c17113f205d453c417182f605c40bc89f497cf11fc23c893497cb11b423984671261)) (q (ReplayFast.packedGroup 6 0x49402d46ab8d562b661518c37146b0c44179470b90fe1c2c43247138bfa18142c285c716cd1aae02582df146a1aac38984b100c2225451d8543110919ae128866a94770d444b685b70b6a168c2e18b66904f186429d47138d56018416f85430e17227c444870b074625b45b982930b6a01dc2e18b648d5721fc258887a89c307840d5415f81ce057c0d5845f80b20bca0afc15f08be138451d82470bc312bc4c344e188be057c0738713048e13822d9c0a1070d13860cf84e115fa066416f85e1095e26ac394835100fe1aac1b1859f15b616cc57d83c9019e0fa44cd88271966272420f852f08ae123c482482784de09d461788ee8d570e2c35589c9083e24ec1d4838f0d92266c297838708ae1184050848f02cd1aae1c5807f06a2149c2648239120a23bc0a586ab019e30bc137853d0c2616142da836507920a4c1f484391336145c288837e8d572bec2dd85b90ade1864074828d196500ae13b802a8bc32bf416f89cd135a17844e5824304721e9463988f08bc3149c265849f0bc2177c1378c568bc30d4420e8527093e17742f085c90b72080c58b8afa88bf057c64e82df02be039c3898b19033e138457e86ab095e117a2edc4850a6d117e0cc888106a22e9c127824115b2209c60e85fd0b0a176c1b0849f0526117c44c4c1d980a118c2388899167621125d3c3a710891aae16f8b19033e138457e889d10fe2e9c28a85110d5630741378c71049e090444b8753104a31ce2478470983b09a412780cf0ea62bec0a585b7086a17fc2318c04974f067c57e8ba7183a09bc127875318e2225c20f848f08ad31c6264846d168530761208825042230bc119810b01b92f0613a8824974f2e9c28b8a2096332284257889e904714341b1481f8482208a393c241103d1c4e0af8727095e1c4c58c47278e4e0182270c31d09c12e9e1c5839106fe21ca5b9c96d06a20e8c5b94b198962224a58bc0cf04d103be08e80ee957f0e845ba896c94cb0fa45324ab78a4e132429d4a9984fe08ca532c2ab157d290e13a88148da3090c36841cf839e05d24fcc3a51915279e2638c8082bf039c0af89e693db0e5c1d689149303090c3cd496d86a23052485c351182a0e8c58b8c048f130d841ba82b5080d09861f084cb1925057e18e833b00ae014c2a18a43026e0982011c15f00451c2e43f8889113e0d441d18425982a2c641b0426183720c1c14981f703d2067c57e80dd05460054005898109fe24144f68261050e1094258897d12e21c2c4b68789123204741f0848b14d9109613784b1084a14cc6604425896209bc212845b08ae08b428b890a884b12c4212851d069a3294258871f06c216a42c98291023a31ea4f6c19f185e27e24c0c19f13da13fc4c0828714ca2adc54c815e956f008c54cc3bd078a02840614a65896220fa521ca4300920c1a3a6c74d049e22324f6c87f0dd2222442183e1023a29944f64a53848e26aa521c2ff195127e6258823904861d9a4f3c0e705e526060cf8c2f1301261614d89e6930312c4529490f84722352485c3891981241612182470f451b3e12786ce9063140418347718866162e27e83068a1f2c5c59d4145849e1d32073c0e70a1e20c4172804b0a1e05143b8858b03891dc6287877091f70e8c1b348319062004c00b8bd7082a30da418c04b0ee207123c5cc6f113d1dc60ea81aa8b1706ac0288017069230da287c04b05ca035c5d380f707ae146c13489f904bf004c0e2414580960b940a2850f04be06ac0ea81c502ae05242c58a350962326a2c5c86504861e2a287c145009603e407b8543195a02040d580550271097e17281450096066406781ab03be07540e2801302ae052400b8c37067a13f42878771096220c412f858b0b8e329438f8b649063091c4864771986e0c945eb81170ee2329c12f8ab70e062d923b8c90b120a243c3b887030a3e2f0437cc34b0819143e28784b118e22214518874f107e147c2458c728a1f20cc3a98843113e2244139848105362a620a2c04b01ae03dc1eb851b1972307413440e785ca06640a283d7177e0d34289851701ce28cc28786f918ea327441882e518ea28cc0cc82df055a118425788fd12d226041028529083a32dc24f483191f6261413985610b1a186c6598c9512fd1be637c88311442328a418c19911f6259c13985610b1a186c304854312e51be65108a348c1f0aac223450f828a039c1eb85170a260d345df860f1062143c63e449f883a132c24f450f94420b942a184b1194a1be45198199071a0f8c5218c9700fe32542874c97848e2f245e7c2731219290e29484c30b3a13c429d845d0c2a0aa42cc83748df3091c4cb450f8df209cc2874831997a150c51084b1148620c4373886f07c60e34139811d179d143e37c871d040a158420e852d0a1d26ce14d8b028e430a4c19283068c1f051407383d70a2e2efc0cc87210c1e26ca4bdc5a70c0a3012307c54312f6183c13985610b1a186c3048ca6992b0ab42304c7f812e0dda390c51710661ba439088890a8632f2390c873071a21cc1f18273023a2f3464b40e787ae146c28b834d177e09a407387210a8626cc63eca210e2526e62588c7c936728843934995871e24ea4bdc24713351c860cf8c950e422654510897a932b26145108cba8e43325413782e51372288425889b3132a2f2403f84af0e41265625884af1329) (q (ReplayFast.packedGroup 6 0x11c42a185730f6a04dc08e83e114dd17ae2f5826a99fb0f8c29d4c9f848e1bda635c6030bb2111a17bc41d0996183a15ec2bd05ee31ac64f4cf5854610ea64fc2bd05ee1ebc25a886498d7327c25a82470fe52fe61d688388f13171c2d885a70a521e2215ecbf905ee31ac15e82470e52322e25a86dc8f130d3c1f1878897f30af417b8bf918d7035c1eb851b15fd3066151843897f31b5425a86e89587146457f42bd8a860af2202c2110a6208d21e9c493096a31ba15ecac305ee0af467a83d3100612d44dd43d380fe0bdc11c8bf907a60e2c1d08c8d117a084420243d3823a12d459588ef133608441e94bf9823a01fc3ee87cf07420844681840516561fe2561c2f7057a1efc25a889e87a7340c20242bd848e33d417b82bd096a2224644811d04220f4c4448d0310860e8c44b8af7167618142e3840907c621cc52cc35d18310f4e20f853104220f4a202c35d183214cc5fc8af687a72bfc1e9851c857b33d464582f70f6a0e8c08e82410f4e084452c84051a06050415e8ce306ba2bdc60c4a59864a0bec27e840d0f5610cc2e2841f0bfe2cec3dc440584220bdc3da83a301c6340c202813519fa0af63d58af50f620f8c2048ab91586171415e8c6a880b084452c8a6700262bfc1f1840507a61ec403d8cfb0ca1340e1e283bd06ba30842998bf89a0301540994cf585ee33b467a8cff848e271425f880e9047208c10d4cfd86ba33ee29980a1070533d617b8cf519f312c467bc4b5101133d617b8cf3848e33b665c8ceb8f7612fc4484ccb90e630843374cc98996226a663c1fb03e6016a65cc4b1096a1eda383c4b30e0d322e17b8c8b0e1a091c3a64c8b85ee322c1238c91896612d43f54471891a338c22d850308e22552645c2f718bb12d425987ac963314c462e474d901e13044af470d8f761b4626088548d9f091c42445dd8bba332443445dd848e2c6217bc2f70e1a32e417b8cec8b6708e446f42f78a860bdc2ee8c8b0ada15a63a68507848e331a17bccb919961774645856d0a0e0bdc36886e885ef0c64675889f12be08e447782110b6609b4067856905ee3242283c5dd1972332c64585070ada1b3c65f86ec8d9f15b412386ce8a0f17746458cb90a0d15b60fb814b037d141e18c856d19e612cc11c88c90422141c136838b071a0f4c60c894c8a0f01fc108826d04ce33c41e9826f0b52186c6298363129a141c2998ba10a7a147405084cb048a107c3634cf3896621622b6c247096615b2678c56f0b2604741368267019e09bc0758291006607a40e0456d8746090440b821104da099c06783d304de15b430c860904a233c22b6c11d0ada171c51b840900f60f8c678c6611746212a677c9bb048e22224bfccd7138925ce25984b112b1250e1238ccc8e1b327c43246f9847223222eeccb9191617742a18ccb19ca33b44c389430e1a25cc4bf811d12360eb419586f9167533b63818ce9848e12cc4a34703896621222eecc8b1972332c2ee8ce919da257c394807f0e0531165d08c1901420f12381c54313760474381893b052e0cac622836699db322c2ee8ceb848e33a644f824f0ea6339e0a5849319b707dc5e9c197000a07122eecc8b1972177466d45e384861e0a2eec4b319ca150c0cc8ccb05be091c383895312b601fc24f85dd0bc6168c2b78bd3146e25340678bbe99cb107c24681570869338e20f848d08693386127874499b7322c65c81990a8612cc66d4cdf891a11c266dc2df10b2213c1d18cdb10a6337620f848d172d336e24f85dd0bfe2cec41b4cd986220bba668c85109662242595c3e316562f4a645ccd119723364645492387220e9c4914cd98962091c66bc4bd12bd322e6688cb91916091c259895899ab2244669c47f1085334665c8ccd199f224425e885486330c641774ccd896612c44284ccb81ae0bbc2a1805300ae011407c80f7010204e2664c23911a1331e1218794998708e446c4c818a32288263ec757047a20a22f5c0dd0bd5117e22f8cb918f9117e0738cb9190209ac136821108be0a1a660c51f0a4e2702640ccb9190132fe12186d2997b099c08680dc997712c44304cb981ce0b9463180d9196f155c656c049038132ae17d831106d20d6c1794ca586220d223cbc48b08e61e5a35dc11d02361aea651c2471265326e45a8241126529065208c9a993b11e423f884499370a840248c9785e60c441834c93848a1b12647c2a100920bcc19d8306869710241a5853693170f8c4c54c8b848e2712640c0dd18fb015c1794a4186b6290462bc2a116d529061ad83d71482323a5bec247197d2906172825f86b6290402182a1060e0dbc038825e83bf077c3a3c10d05091c7e2da8b7c8d57090c3d2415f849e1d1a073c15f01ce1aac38f824718ad31ee12088e498eb033c07b4c5795b226e462b4c738482238a62bcc57048e1aaa62bcad918ed2e9e12286c88e3f039c0af86ab15b22e9c62b82470e3e12c44be471f89620b7c38f854313691c7e1a883e112da16dc2da85a30b861c7c60e4c5795b2091c25889a6974f039c0af86ab174e327c57e8543185f012c16f8c2f1476329a617c35105be26ec1f08c150b6e16e42da85a30c32170c5e288ef0b6630762048363022e01dc5eb45b387160e941c686c90b66266a5d3ca530d552d9e2198439029612625b2c52b04ea14f258cc24110312076120881c962f) (ReplayFast.packedGroup 6 0xfec17980ed05e202141b8836f07160d3428b851b08662bfc158846309e2033c58e8623113e220c43b8cc9108e299444d4623980a17f42da862318ba1b42311c7bb0f5a2b7c3d942f38c460bcc015815917192c161d88397075a1a3a57ecafd073e0ecc48f4afd8d220e6c3594ad9848e08e412286869587090c3b64a6d992e0c12529c1d503510bc6178835b01ae0f6c627831b16d60a7c17742f185e20a7c520c2470e991c2e38584b3096a12bc3f44a3b803a2d22178c2f1048e28ec32bc657096a12bc4084a3b8c461d36648874c946f12d425787cc946b14c40b2841f091e1162311cb0b060a13f421985170a32188c57f49c3958610ca4c5c2470b650ab622e845906420ab24aec04706090bc6178831b09be0ffc02a811516210bc610982f0901b0f8c1cb8adc85e7145c17943cd819e0f32402c35108491f9e1c68b2a8e171c2c25c84bb0fcd1c2e4ae84c11019195e4e684bb101d18762cc85b686330c6425d84b710090c664e184bf10190bce28c8aff05e6015c62b80dc85e300ac2a2425f88c610ca015c25f05e2097c01580e70632187444884bf191e1eea30ec0e704be323c18c802b19fd172e56d8bbc8633097c0738c8f0c3a0c6212fc54304bd0bee125865684bf097c01582fb113e2224667802b01ce313c374835b07ae033c3868ce50e1615bc2e5898b131f0eb4421498b823a09042048251104a0f8c66542fb8056039c627825f06b60f5c06782fb048e25fa17dc2a506b60dbc1b480770716329c12382fa85ff13fc0e242fb92be1ca449d832b1775097e17d802b01ce0d6c1eb82e5131e262c17f8ceb01b2155c12f81c09317039c1ad82fb1315263e1ad829f13172ddc1b742fb81ce0d6c1eb802b189e0bec1b7807719560e2c19280cf19de262c5dd86e893172eec63c494383e606322f5c3e1131500ae01585eb05e11ae612286b88bd7039c0158c8f0bd51c0e04283c28bd717ac07387030056187467c45eb8056039c64785ea8e930fa41f089908e0700ac38182f08cdb0944336470381ce00ac64787028e0f093c3a4470381ce091c01585eb0c3a32e2311c0f306dd187614f8a35008e0c1a2f5c02b0631177e19584068ae70844612456b87d2263a24fc51904cd0c66179805900ae06a42f5405f86b6250a015c0e706b60f5c0678c4f00be00ac18c854319221c1c5368ce505be1c2c2b585650bbe2b6c259895b0996127c5b28a7903322b64464431981ce0d6c1eb82e50056017c18c8c4f19160a7c1ad836f0a8601dc1b4838b07ae033c5ec8a37023a15bc2e5840d064a2dda2b3c49308750c6606c825f196d00ae18c805f048e12d4073829f01da0d6c1b7807706d20e2c62783d7019e1c0c36a802b0f5503b620f848d086500ae25a861d05ea1ee42b98b3b0bfa00ac2b387b501da0cf4019830686330c640738c4f0966091c3714319848e039c1ad83d70a860c6402f80cf0c451c2e51b8077054a0dba311c4b3096a31744278623075a20da311c6230482205c385802b180a118c127874501d7052c66d402b8a3e04742fe85fb0c0a159c56d85c701d630ec29e802b08191c2e26184cb19be214a22fc2450c59017e258805e861708e43e7405f88be33dc123870a80570c2c1f3805f0055250e1b48015175d1c2e65c845f88be1c0e17280e706b60f5c06c8a41196d11c6108827d04cd117e4a18972857b0d6c00b801306dd039e07382bd130e039c15e824710c90af607382bd08e233a4123845f096a1fca238c4b108e117265828c048a1f07dc0e2447181ce328415ec0e7057a1c0c22f84b50f5d0af60738cba84c30d3c4c640e78a86039c13082bd0e162bf467582f105e60cec18e847100b20b7c60e8a530a1e17244dd89c912da0f8429385b90c322f1429f88ef04de08440d482668b93329c28f835105be25b44858b73147616dc231821705fe172420c84328a1f11c42874c2f897e1eea529ca5310fd1e2e482878a8e170af417882bd05be039c1308c1d0e162bf46178a52983b31e43744b71938a2c66123889094df0e8414d836081cf150c073498184a2199a073c2bd01ce260457e82f3063a0bc419d847105be29bc58c8b7117b312d44014b7192da0f842dc8619135612d44054b19896a1ffa537c2df048e29ba56cc26f17b129be5378b1912da0f8456c85b9113618644d54b19896a1ed256cc3a312da0f845b84abf851a1022537c4b50f6529b625989529357132c293853a9303039c15e82f108bf117c15e8ad8828b059458c40e781ce32e41238cf881cf05144d5824708be039c60981f709622602530c2430f2526ae1238972828b0af416f8ccd08be0514441888d06a225b41f085b70b6a168c2e18c6d1839051615e82df08be039c0258c1303ee0f4c51d814487a7093c3a54261857a098468183d31a09143e43f889f1112225c4218c6d0a1e25b21e9c2f105e60cec18e8afd08e2015c02980e305be150c09b83d300fe091c4d589bb157e24ea1e9c87f0f76227c4448897023a0f841e98a6114da10fc5374d0584c2340c675ccff19d5340e07182bd08be0bc2130c0e31a0a117c15e8afd1a06341c179805300ae0cec18e84710a8604dc25a880b100609843ff4d079a06038c682845f19f1340e1238d029a0b0af417845eb81ba17aa681c0e3057a0bc422f80e315fa12d465c87b305e6014c02b833b063a)))) (q (q (ReplayFast.packedGroup 6 0x2b266018434958f12b426a81a68fab1f5c1d187d4954f1f7440183a10fe52a1e0928113019513d627a84a894072b245538539158d05ce5438a0302e629f2665c1e502d103ce079868d0762245a079c3ab07461a42078c0f101e60332383c2470e0d2636195840c8cb70f8c4c643a5874a196c66589748e83091c127874084bb09cc29f8b5104b9347606a812501e9346e1ab83e916611d8e3b183e10ec934661238be28d6f216444688691106211c35b8b249a2f093c123875108e61d0a68ac0fb01f20494070450797c6091c5f1817d0a0e090c1d0877a9a27012c181467d8cee0e6c33e4d11814200e2681c083044933de28d823099730f145d183bc99632f8c1238239183b30744684c2b825a105a5b8c52711d51ade44183e910ed0cb61968aca8d6709cc12c46b18d621adc1f486b293f327e46584b178c8a27ca2c5cb711856162a321cc2b049e190a4f9c9f3047a08fc32749f38d0e09343b6464584a2090412786448a831e44121887682fb1e34121886882f709d413988a882ef09cc12c8b510a8105c60b8817d02f605dc4f9452b8a3e14aa09cc05300ae04e2548c12b162d1e86553828b152113d62108b97084212b418e8157037e13d43d04c7d84e632ca631c3f501460e223d0c1c3086a06fc01f81db0f422baa4aec73f12b917c621081a3095231f406b8c6304d6079c08a85f098fb29342108a4f834612a4256831d05d925764ae8c7c949b1084510473f848e1cfa4b3c2470f55248e12387b08727293c52683a907262492351c3a707661a8a48dc92312360e6c4b34cb78a5e1162527c96b0d5e0e7448e4a4d8d320e3c35a49d9949e276415f8a4c86ff0e142fa837e862b094418a4c9781ae0f6a5efc52713312dc66158672965701440278286920b241444f447b88f6228258cc1950012063a588c46913952c2e23f848108f21de24d2c1d9050d25e6120824710492056123881491af0c64466c54305e11af612388668c1f053410f429d853a1af2262c4c50c1d200612288688a5714a429588d48a7714a41f4835717be14ea35ec29b122519561a8835712d5168e19f833900b50bc635e85a305e220022d1c2f10d7a19545b88b1105e21af432a89c512f223344718c8d0b45233617886bd0caa27144bc88d705e21af432a89c5196e23322d1c9a50b462c6246bc9a50b46233611d88908cab2cac35e82f119ee233459586bd05e212d41288655048e2cd465c48cd96561af4178882116160bc435e8b2b10420bc435e8b2b192e090446685a311ad33de108820f1043091c4104b2b8d7a0bc467b46bd96561af41088d030962083c643447b88f6211a3f7c2450d7d1af668182470fde12c44448d0304a21af2687c86d073620f2686c5a106ed342e28683ca8fdf2cac3f74c2f964221923f7c7ef096230ba684c2510ca1303604b80389657091c6814ad9981a17ea3fecad916551ae635c88828fdf2c2c68187ef192e168c25884bf0ff9341e12087629a0b09043af4d0385e233fe6778cf7138933e62998b3c99df12fc258880e9987091c442481d848e21822d9c5b311191be6123881c8aeb1be442c44eb9986220a0e4c06709d607242ba4c5d819e31723f7c4bf09621fba675c5ab0bf518761ef861c93630aa422b461d8c3a0f2a400c9b1096a2002674c52906ae0fa45ef853e99bf011c07d4bcd979a14fa18cc319095e12d425888068d630f841f186b099b7020402380f8999f0e8414d8c46992f035c57f461d8c3a0dda645cc97191533361c18385063e0ffa65dc0f5001a03da658ccb1122a0e64346491f9976247c1c986909943014c20042f185e2328465bc0d7196d332e1d7891c994f015c1a24c0b849e1d725a0c2df16811af65e186bc8b6f302c2cf45a387c20d4410783a30b4616dc30a8bf7166e033c1378b4e8b47168c6538362999301dc5974cb7841e2bfa650cc25194232dc3864cbb871e0ea43594cb7841e32aa658c395075e1a8a655c08d02b2088a653c0770441328610982f0964b0a5c19583a1164a311a64bc5b70b46311a648c3e3156d323e00880f8991b035c1088afe85df0c6c1774c5d80ee03d2520c29716051c7e1ae82ac886f107c21b44258e3e3052170c35105c20e8414b842485e32904178870d98ba1c32520c2f11481322e1a883ca97b7107c5ed4bf786a22fda63cc49302a210ea1d2c3a50cb531b61d183a707561a4239fc241049e1cfa627c0471961309602382a314d90e961d283a91255307646f83a111790bc62a282a305e12fe64d0835112e92f8e5f18847111a0e844344be397c631b45fc4be3907a0e9c42f4bd991960e9c4594ac38cbe211c12286989387091c4aec2391585196e35f869907421aba2c5c2430c9d0c5656c865a85e30bc44e180470b150bc617880d701a625741ff84df062a0c025decbe318092eee18d840093db2ef464689ed17752ef660e8bd91779031e07a80ab018d30764b189750736245a5ecc391074e247a5dec92b071e26425ddc96b072a24724aec0e712b90bc615282f096e70f8443f4b6b89821eaa5a4c39710752cae339823f10511c0e1b4870306dd0bc6178835b16d52c461078b0b8122088256fc3e307c221aa178c2f106b22daa334c2510cd129965328669073e21b2532c3b1072e1992368c11701f5188e44e848510850bc62a282f107860bce047837085e3) (q (ReplayFast.packedGroup 6 0x1fac3e9847f08e612143f187e509a61fa26a0c7eb09161f4a69fc34f072225ec1b143fd829e0ff400a82229a73146c28a83828bcb17942234d2b8846116230bc5d90c2d326624784349907053c3004c1d95aa063a58dcb1b0795305e475823911352f7e0d2819f05e1040e08180da97b3077402d4b9f884212a25ccc5850b2d2d4e2118b5e96530b7c2534a8b81a22d5a542c20504b52a061a78374888711142214a27875a2d3459d4a2389862d0a2a3c2050a8d26862c28b0092bf2d7c0d1849e8137012c182401d803a026a485c407179614fa482c1f7028e065a415c147043d1dc604587708d07094434147fd892610d23b8c3bb06d51d4e0a38af88e97047420447458e8a273425c895e8e8b12bc259896081230f8459440258122124c0128727829e2b22368c0a119f6146c5cf40eb854631e2012c091092603ac01246b780220712156c53102ca0ab2012c0910cea0244269802485c301dc368428993161c9a09cc3150ff900962a180910926054463c800b032e064c0eb816b03f610d42108b0d0a32005400882f10d6e04e417080c905121404158851905e21adc01180e313da0094178827311e6091c139882a8d6f0f1417083bc8ceb0a9463c465b8a32144411945e38a3e2f7a27fc2730ce9134e0a88ce285ff045414242e181422e7c09e80c282730b8409c80fa85c3016c5a980f881e314c422e40e797b23072048c0f10122039c0aa8af902aa0bfa073c0e704c2039c07882e109e6021426980f901f60dbc09284df86b60382269c2a501cd0b8607380f112ba13cc108808501f60a941b8836f017e144c28b8233046a10cc21c827d17d9039e0488ce50a8603c40488c8305c2039c078809109be07c40d581c30012134c3a444df82ae178c0e240e785c213cc4ae809101e2150c2f880e705460c12073c21101ce0c6c26f80f704da04945fa858b08010b8607880911906024407882e102ae0bfa269c4f312ba2bdc32d86b7077a140427f802305df109469542e18122150c2f8856909fe2e641778c9709a6093c123815f084a1d2c3a982e10e891d2628083028e83040c0704721802603ea177c2ef01cd1ade622851b1a5d196e18d84df152203da321c7490cb6268230ec33b182d178e2108c9885ff0bfc21a84210a0d162e1088cf88a0f070c0e281f10355098615280ec81230984048826101e2141c14f85e306de0214279c4f30b15178e14f85170ee1141e6a48d3b09820ffa279c2470c85098666e82610bc6141c27989f28bc7098427986450a0f083465544f382b2340a130c2610a86141a212c24f1a5109862a1826087ff178c42c426181e215a41ff817d04c2109469f8904884b13cc16f82e90c3a0d441f088050e42109230eca61110509861ff82610e99134e69c856884c30ffc0be858b12ba03c46a08d3b04c2195454084d3077a187435b824303d6211c42c829715151ade26087828c3b005c5428a2304e62c3c51344d39842137c04080f884c303c42b483ff02fa162c4ae8d450422352c06784d317ea098c67c80390d6e09845ef809704861e4c30e879087ff03c46a483ff0e82057c2b484f305be0ba468b824f048e242c3a543ff9a92057c2b4895d01e20bc410884f315ee0b9c17483ff1a9a0d341a78c450e0d35363898d171809352e06b8d449a93093c123872d09821d126a3c3ef177d13ce2798a829a8b0bc421080f9185b0054009843881230244152836f0a2e056421c4a8789a212a2284c5090a7d2a1626088f8950319542698a8705d929d6634845a94e7005421c4a71985a140a515c0150449289e53a8a85036a28aa1ffc3ff09be289608a82689447288c5408a27036629ca511ca23035e06d45124a23944606c453847c184ea09cc3e04cb784e6096a279cb8309e60c0a38fc5130e3d116e22d8cb715e9308e1ae8c229a8707540ed84a89a83108427f8b96994f07540d34b95809e329a053c10b014d2a0e2108b96947b14645ca40b782160292012ca3d14ea28ac5008a83016e06cc0124a8780b2069a269c421095212b426982ec81e300440788a871a6f02441b7851b04412a1e0088d410a8603c400880ed0ad2003c21c851708420dbc0428ac30b160eb454344f5884213d25eccbd9075a34da078c0f1002235060228d4096e314fc5948b709a83150c2bf82f081e3150c0784d3f896a34ea69ec79f0486226a69dc73d04861efa5efc52917bd03c600880f11a76141a078c01101e234ee0078bb281e30044078857f8842003c21c40f192ba0044076800f087210ec28b851908c62a1c69780f1008e15fa697c0a119f217a45cf40f1800a0ef40788a878e82162a078c0f107ae2a1c582cbbb07b513960f384e48cab10845824313862607b428142618caa09825b9c65504c225ba06ac3f901aa0f5a3a0c2471a5e093c3a984cb0ea115fe2b48d391a5e301412387410bf62dcc139857e9a7305f44828d390486216442382e1110534e63c9877b05c21e0a5b9cb7307c2132c43e4d37915a22cc1d188bc9a6b1dec3c683a10f2934ce3bd879506561e0a698c273114534be68b874104e62d0a696c90707c6240a695c84704861dea694c2470e85154e13a8552960b2b1c5c14afd960a2bf2693c2430f21349660285fd0b0a057c1b0834f0e0d057e123815e9a4709cc47f4d2180a2013c1424d1f848e1c32601c2470e59) (ReplayFast.packedGroup 6 0x227a267c34d18fe285a194c03111121d2c374832901ae045c65d443d84de0a341398bc110660ca42e285ff028b227c3c5814507db225c59d8842865300c4204888885eb0dcc0188889113a0bd444f878b048220944fc85fb15b618246488b3d04de245a17ac03111120a561ca884281ff00c4444889f131e0bd4337829510e603fc3dd84bf11220ca41dac32717810ca60188889166e18642e3874b104d03fe439829505ea19bc34680ff006222240fb8241104a0c9c5de890b064a140c191859d19a90c9e13782731716084441942f584a2227a07fc29510e603fc44f8843112e118c0188889075a2ef41378a27178209cc08f8533106619bc1088b8881ff118c273803111121894313843d1086227c1d68c050c0a171c5de8add03a617241938409099e03fa14ac89f113a00c44448b3f108509e604280cc83a32b6429b404d87762c7a01bc35117fa31741e540318a86227401884b910a900c6277878b0a86018444e84bb0f762f9444b84ed09d20bd444f851f080618943138843076a0ca419b8865074e176c6388add0bfa180c1378279178209cc13b85850b6a17644198037009a08442ad85bf04d2033c0e883ed188e2bec14a803083a32f9444b8b0105560a4c0e844ef8a9213bc43245498f160ed62a1889f0c46210c44e84bb0f76018428f8be50296225c5c684c90a2e10641b4852f076a21ca277c543113e188c421889d09761eec030851f074e176c30185fb0a922b6c3c58be5112e1324659828b09dd07465f2814b112e10e420c81d093f3176c421496385622aea48fc3b9070d245e0a28896922b07dc3c54827804a1ba2353c529069e0dd42d88826888f106c2348446817702ec55a46a380fe0d9a074c07f01d11a3e153801106051a361238c6e8997321411c824711e1131e26389cb09962732263c4c70992272227dc31709f516760a58ce316ba16742b644e3802a003460d43ab895a129c0f084e2873f0e7c1cd86a2873f1a341cf83ab12291a3634683910d1d15de4fc891f122e1a9c1ce8962805f00bc2bb421b840a086a2f4c2330bd208d25b0c1e302d509c6068811b04e22ce45b081dc8da309bc1ee86d09af308445c54d0b81422172680c35d16fd31ae0438b2e97a30e345e84c419a56145c5c74b3d90e620cc588c2730c110c9e1d6832707ca17222e9c52d0b56174c62045058a5a14142244a11966e26fe30985b38b0e16d4685825a81bf036c06f810f07a903f60288d00803703f400d452f87360aac6358b3a870b14bc0b28b3d1a2202842c5851b07060e14690831f022a016c0ec802710ba0632144c2890b651fee26084bd0ff5153625681c3063a2842243c27115ae1534148446588ca121c588847f08e626fa588c4871622271a6b8c8bd0472211a588c427090e2c426a5c1a30385143e0a4850e992f0d6415644a59aaa2a1c57484a49533027c1088a98978713445a945e789aa179a1b7c2a106dd2eee6a58600972708340438222943708340a9821e90bb004c00480c88e1f34842fb407d8e1e01ec03e86ea8e1f1c3c03c88668e131b94384807910b91b9603d807d0dc9285e289851b0465283e155844a91b7285c50d8539140102ee1d282cb141d02d605d80b48f8f124c1fe467f86b20da2141c3b71725094e12085310a2a2eec10f8bc30cfe094c3b281470f8e0a0c25f88da977714c41444b7996f2325c5128bba9a63068c2564d2b85d212b266cc1530126088a5f3c5190a2208c25f2c14b193113fe13a84fe85fb0bf466c446597ca2f9c232893c98db1374271831d0959316e1738af0836f07540db4a49884210e2229c45309c513ee27d8348914f015c02783488d4300fc07d43a5874a282415f8aae874b0ad415c8a1281e70e940798c6d07660eb435346618cc209141288858838f07dc6b840bd84ea09cc453406780ce071a05ac0b513d602cc52440b5817a02d2051c0a30a660e0a330c6a1048e19825e3c0a107792d3e123874e947b03645a749f789a234aa4f8c26d021a099a0adca3d02b527be13982751149274e13a8d308a77034429d49cf978e311a0dac14f193106ce1a7839106c506c628a851908ad06560b28194835f06d40d889cf035e274a0d8c1b1036627c24e8c51518b511760b2845d0a3208c20dac9d113de06d44fb4d7782ca07dc248818e9aeb051c68142c5853e0b145c641b983720764136810d00b535ce15287009ae3051c0df4d6f95f2004c5934d6d88c22bd42534381863a0e026b5c86f08fe20ea693c2471a4d35a60b5818c9acf00ac1ea4a3192fa28c44da4971874e25c2494c929146224624b8c3ad12e13596388807d0dd907ce0f981610329358e1ad8c4d87b631341ea4d61829610d21b4c29f06d1357e1748c64944b043c51244c588de13126aec53301420e126adc3e118752c1e29183df160d34361a785290c120f8c1c68d0c96f70d645bd4c0198020ed46acc01506d12c4e580834f1625355e05080c8950f108c5434d5589a22bc26a9c63f048218ba67bc51319ed03fe07f8065009935462498b5c9a9f05940c749df8906271a05dc0b1017202ec4ef41dd840e096a0b3c1dd02cd35364d78977074627026a5c20d17e7004c1104635823e047431a444f889e2fcc21c4c99883e32626a4c005031935161208247102d350605080ca8fcb022c11247d387be1022269cd410e62))) (q (ReplayFast.packedGroup 6 0x1f6a4fcc04b0385279602580f884b3143412c49df848e20da4eec42118720a8c27885f2931f2e3c06c82e916120d043cc85e7034a12aa4c2cb8f16fe0ba413184ab0ae20d04498c03d0605127e0d1849f1a6115fe008857e922f01a40ff4915922a098c5c746ef86461bba48ac2e91a5612ac21185d692172dfc6af851705d234ac5f483d8853b247414e893291cb091c41f471f848e00721ccc3990e3d141e1cb834a86371d0407d41f980962ed40f881f917ae03e4657833b1a260b9c18d8507175200aa34cc06d03aa080211fc8e50d3208fc45e48e58482094433b48d78426091c6b844c5883a131244fc155159122760aa81c4912f0f74621403787c200da448c34f181122261e382ec90ff02c44f248799872145c5bf487387222c02432c015191d11ae432846b1382120c49b446b88ee11ac49948658ef61e6c234879e90ab0f8c1a541e1894e12b40f081a68f330cec1a0805a8c770a7c4ee43ff89d60ffa244cadf0c7621e223ec47d16163144498848b0f3111f623e893d13be1e9223ec48918a211f43bd4743849e1d0a421c0dd04d100b60168a3a9067034467447618ec2090411e87908ec31d8412788d48ecf20cc473824f0ecd20ce120823d0f351e3e1c883a30f1d209e08381368c5b108431683aa904b34c418e8b5e9013052c64c842116cd01ce014813100e51fbe3eb83e5848e0f923ebc6cb048a22820e5c247108906760a58d50827f04fc0e5819c8f77068c0e04797828e089231dc3e910d904ee31d813a8f130e9c1d187d68ecb08b45b0467186ba0e0a31ec809096e20421a4c07d0c7a01fc338407180e20d221ccc37315fa24ac1cc86988ebf1d943b683a30ebd1c7e57e86b5124a0ebc4c847098a2a146422c46e98606004418046df8dbe256426088088dbf12fc25e87ea89a712fc25e84d28d4b0e3c5818b9905b50da61b4851717190b8e1ca835707be0b8a34fc4c318711a7629383e10a7d1a365918bb08b7f16fc2fe428381120a0a344c3dd0e9519be1b08293149118961f086248cd72b9c25345098b7616e42c686190a11028e1fa80a28ccf12bc25988568cbb12bc00e456584e6034459c856515b615f4284463f834212aa2cec65d0b3918ee5f78c3e8c5b136c578462796360772312c0d11421188e50b81e30061184664f86de8af309cc2bc45cb8e121a9403f86668b7f16145fe40798b7e359403d807910d116fe357863f00fe19ca2cec835048a1a222bac7ef1119156e13985098a1232da23dcc9d08f5152625b88568a6b1aac45044fb848e214222fc62d08be094437644ef8f3613b6121889489d7091c67044e98e962f2c4d544e1910a0474373419b83362f1221ec8e5096223b20dec183146606f2204c69d096e1a7a203cd450ae910060f781e583ea016a0b5cad502d607945cf43ed8296159a1f2c2510ce10ed631d889287270e4c1d8c2470cd50e96651883e873f09cc54243938d8a091444a43778a32145451984e108b10ca61ab83e906e90c9e1f185de861b148c1ab83df0a6e33ac1ba4309848e21ea161c38f0f110aee2948cfc856f145c38f4265884e235a12ec07109f5042e1ac8c0081c3042c070425b966e2dc20e4c30d0391082e2998c6284130e7c1c9414588fe1e5a090caf515ca0c0a08cc4a7095a0c8462f40ff8df213aa05dc3d115e500c62898c58805f00bc1d282c305760adc503402f805e00c416782c7141900c655582d5140900be05d8aac803b00c4444889f003a00bc1f1887307c221fc120882506ba046412d889d07aa00ac421847f1122009407f402f913e046429a802f0062222409088730812227c28f85c115b6090429f882504a2082a090c02f0062222420481210b961702090c373113e00bc0188889081217142e082410bfe2b6c41281451679046644f803111120484439839707c604620e6c5fd06a22612090c25b113a227c0188889003a048408c83e110fe0d740e682731ace20ca0e6c0311112227c090802f003a04641f0887f0482209460286070b2618142e3825b113a2d0c1288291098619bc3c581e9081a0c9428184911841048644f801d006222241d183b110ca19bc5bd8c868233227c017803111122d34602402f913e00c4444811f0cde09741848327005e0ed45de402f913e09741848327180a17f42c3801d006222241328891023a1ba408c81210c4a0f941f0887f06ba2f841eb84bf1066033c1398cb717022d0c10481cd005d0c9e132889119a6227a184c873108600c444483e304ca224412e889f08fe0bd61468bbc852b101c5a083c884cb00c4444811d0dd2096c012889c84bb00c4444811d0dd2047c337889f072e0e8c617887284b7139c018854484170c9c337420387c6242a0cdcbcb0e95044e1328cac81ff14cc5df861119ba307a00ec3dd0a3e00c444480ff052a32240188889087a14fc30c85c7081203fc018888906e60fec21e853f0c32171c19488330e961ba43098587022e047c337801d040632dc06780f500ee02145e48864803b00c407f837307f610f429f86150b3218642e38329165a133c2ff81130062222408c8121051e047c07f837307f60bd421e853f0c32171c1948833165a089c30a85990c26161c31380cf021e097412d84010a1a082c184832306ee00740e6819b151224543dd411380620fec1ed831b0802044c119853107da) (q (ReplayFast.packedGroup 6 0x12143c786e1004618ec0a786fe890b1e3c3bc86e10046122c242863b029e09043b5478f8eea1de40118485099518ee31d86e08ef33374370c0230dc222ec23f848518f51c0e1cd83a712c91b8637087790482008c381477988fe1f6a3bac02314211b8637087750046118c3b38377828e1d4c0e38377043d1dd6011847f01ce1d4c37f472182c62c6238ec2510d011c0e3e484b511c51aa61d983a70d511b860118a1108fe008c4104667800a03ea0ebcbf503ad11d6333801c88db003c390425f952203ea0b7c5190bd103c6050891e809b0134381402381e205bc123825f004611b424286e0804703c4011816f048e11d2370cc83108111d623a86e108e6320c42246e199062262360c15116b911d60a88c9882df008c12f816e83af05a40eb81be82df1b040b7877908ea24d2360c48b090a11cc3ce46638f1e1b8212fc663002e03c420f825e8cc703c431dc41f17fd139612384e48047150c01144e584a2198a03dc07b0cc903965168a5701ca299a1fecbf5199612a213fc09f04fe00e20bfc13d0071008e078802302fe118c10683fc833b04744c6417f8d8205fc01180f108c60674123883709ca35845b544e5884212cc00e419d81e211cc1238853098212cc3dc819d0039008e360863b00462a243608d1680df2e5459940238d8218ec07886c1004a1c7427280a1013e0ac401181591725008e23180230876004c0374023802a002c011406f8012008e0668051026e05a4037806d0045139607886c108c6139238ec463077a0284272cb970a32139234ac00b019119362318647854a10ea31dc2510c7611d424586948c77191c239864c89cb14442f4417f82fe03c407580f109ca056427944e588c633d20bfc0f1054605fa0b8c1fb104d008e0b880231a5105fe0788c7902fd10ce1f1874a82ff1b040bf80f108c617cc21d8433077a00940ab80090026118c42e80cd013e014409b8b150f3229c2219c4630627022431d417f81e205fc119c3b70cfd05fe07886c10142118c0bf813b054610ca0bfc0f10546028429986c101e2118c21d84330be6145c28c871d19f208cc0b0817f062632e408a87990a060c8c272471d81e2118c21985191a5e1b0666e80f08c4b014c02b813688f7091c43140f188f6150c078448183ee312a078c48101e211cc3ba8938890303c4239877515be1202078c77501e218944848481048e22ac44746258eea03c412886c10c4a2a2445746258eea03c44d782510d8209cc28f89771a9a091c4478b350e3a04743128bcd17a2268c1ee8c21132519b6123866c8fb3091c438477581e2119c23f8481048e21045b684bf0fb115ae2b5899e81ab0d7406a448181e205160a28481028a24b43ba483d834e12aa3c2c51707a91d0e32d845684971ac412584888e1f013c65047099342184a373c0bf04691b863c283970f0d192e13e827f00b509a604482a106e1029e10880a704d1135e0df847d801e070222ec92107222462078c47d01e231ac22e447d81e2093c123874308fe1d3a22ec24f04a2192c23f8646864335641b540f188f603c422e832108f911760b284630142101667c8d11080a1c2401384d7032604f400980c286430594298846308b903c623d854302ca14c423180f108ba11f2078c24701e2059423d8463064222cc137870f0eee35ac370883d08fe2212370c46308f614c44fb801d07c60e5c30486190b8e1d2c45886e108fe1b9a458c4b1107e177c62b88508e1f20e423f886088fb2b0c23f83b081e3091c0b2853108c603c422ec20d115608c411a811116aa2c62078c46301e211fc23e40f1907a03c441d432182ca14c4231823108ba00e43848321013e135c02d8cc70052065223ec88501e221ba13cc12d04f111ee23e82470e1e22c423d4aef87d230d222cc247111503c61a783e3072e14c4078851917ce08d413780971a1903c628f853101e2116415484c306ea168461d4ae787720e1252cc3ef14b12b7e45983a4956b091c437470f8e1e2ad2497c2470dcd1c3e387892f1ade091c5ea492f91561214472470f956a1214387892e956b11f41238251112622cc361470f88c611f423285310846059422c84d909b62ad4242870f07492ad6232853108c6108c23e816508b2136c26c870f13a7091c44949bf87c62f32459c14d172522c60a686008e1f083411a870f046122be123888e867b0cf4456cbb5002e30da455c20f0c1d228e13d809107c203444df423f81ce22f4499823f142208f43bd84bf0fba1d6e04387968de312fc3ee40e784822ad411f8c9b14222b7c4e988a30de2093c3ad80e701161e5c3e140e791661894458811d0a3e22b40738bd1179a22bc1ee88ab06ba2dfc25888b8956b150c55a467187de19c256fcadf193522ae25e88aa95bf090411f8a11049e1d6c6ba87c3897e1f0a56cc04b01ed116e0b3845a956b2ad445dcc9b048212dc45d4ab592662ab625b893c8dff093c120875a8dfb1bfc37e4aab89b2136c02d492d88ea24b2544c08b165d24e61288692925f24e4257892e8fcb054c3f2405180a22bba508ca111ae104ce029805702650c6e18d80f8947706646094a33809634521c4c11107111dde28b8c968903120423387768dff1c141c886fe9423091c62440a7814e08ca49cc4b1096e24e2506c0db07b128160418bd6879b012c04d80f905be0f323edc4bf0962) (ReplayFast.packedGroup 6 0x35a2229c453014a18c61e28ccc88a7015402b81a703fe12a40cb84530319024e049822488b7069c3a943898a2a146c08a838887072c141eb42d985b212ec25c84b70fc50b6616c88070982255a16cc4bd097e1fa216bc4bb097e271a057c6a1015d0b4e0cb845503190b3e1e28bef055e0b5c1c142cd93ea34e2165caa305962a5a164c2cf05920b6416682d3140d0ace22d82b305720b2c54d445b952a27ec15f8a92873b18c41d483b30e210bb657b81ed17050b5617683aa859f0b2416a82cf058e285216aca0b05aa2ac216bc05701490b46168864f075a1922168c3b3075e1e52164c2d705a20b241658a1885a3284c1688ac4866313446aa845b150d0ad634b868b06621a42159c9fd056a27fa091caf505662e0a057c1230d7e02c405789da87330e6457e839c84bb229c12e855d15e11a4e34984b70d2d1d4e63684a885af2acc55782d714111c8648d899b132a261a370c14f0dc22e7237acb010fed1b8600a8bb28d4302cc35089d88d7f21fc4ec46a185960ae45284699933a0fa44d6439d873a0ebc1ca86b4873b1afc1ce89908cf7001c00482248c772fcc10f43919862055451543278a660ee4050867082370b1414f800f14d9031639083270d420904062811b0c7623141f787cb0a860e4231dc721064e0904350824f0ed219ec25c88ec818b0904350811b018a0c9c390824f07de1da43e5867b072312ec476432784821a84471875304821a8408d8721049e1d6c3b440c78a462152062c2410d42031437a88dd118a031c390811d064e13043e54327890a1a6446783a3064e309c12788e917ca1da2193c6050b8e263445c40c78d42090446284bd11c5031612086a1023618ec12080c5064e046c39086e10ef1031608d80c7064e031439040c78d42090446283270236121446980c7119e0e4460285fd0b0a290445c432784821a8408d83270c7725e4127863b0ed10c9e12086a1064e23b425b88e28ea712fc3e5432784821a8446e83270ea6231445c80250d42090408d8b21119e0e8c24288e30e420a6c0418c050bfa17342c284bf14de1f2c28581f9028210c23a9c2410d4212f43a947218d4225e2193c6a10482234c291848511ba0e5c29b860511720c9c16188ce864f1a8412088d31172237408d8085064e231439087cb097e1d4e01288e28e430e5c291848517ae045c42a43278a4612141cb8537064e1812063cb21018d1c4e04482c48d43046c35087130e420fbc120824f096a28dc33d872e8e4309043bc811b0e2612c43ad87668e27090438984b5095e132c070876a8e2712c441046a18d421c4c120824f095e12cc463867b0eb91c762ff8c268e2712cc6a243278b8e0c9a350c241096212cc461454f869e1c4a1e6cbfd188e01dc1e643ef810e088e0aa8c8104450bf609586a081eb0edc2a740e192ba2f940a581f70ada124c60e40c5877204b404180fb01ea001406282fd01c2003c5d442fd877218341f782fd18551c0e01285448dc304b450246ad8a323062342c685074e0e6c42d468590760e4441c467d896a1ef22f5c5eb10b60e5c42f445d8e06117233dc7c7029e14643fe4679997a09b233bc04501f5031e09680850776031a08dc88f0236090412886790cf60e9c33b46798482094408d838b0d0a19f433f84b30cf11a1612086848cfb0904128867d02351a6e45886968d330554152869a8237046c3224683987a10ea21bc3c506fd0d265da869913f10c562598730820b041405241c7811e0b120dacb45002e34da08dc2410d060d242a181c70482121409a81b5062a046c21b86ad029e1b841e28a37092629a2356c7db036b06d41a441c78482071c51b8241062a18bc3a9825106321a0425e8678838f0c540e3814f0f9a1ff20e3c241036a094432984bf0d0106d61208315036a071c342c4b10e390d26257868480fb0d2403e86ac838f124c0e3471983ee1c8221bc4b509661f1208dc43702361c62390c1bf038a2b546a44719896a194a379c0930f2d1b8604982c48d770aac186469b8872146466c446b883e04ea13cc3bb04f105160a2846a865314a4194430d872e0c322a6c397160d14be2a684a888e711cc29746398dc2305a1bbc377154d131629684c48c5f05643bf443d8d7618e408f8718886f1bcc08f862e86ef1f543c483ad0fd907be2478436836b06d45b6837717ca07bc120843c83df12dc2578c7282c7058c0f7818c86ef12441bb409985360a6445f869b013224fa0dec00d000e06f40c64319828e012411ac1c5038607bc0d5420d85360a6434d41b5836a1f6c18c820d0a6205941188235022222ac248828516aa1c82458c3a707661ab2447c2410d0521c60498861829a089242ec4c313610f3614983cc90a705345f545eb87460e44436456b8bd615aa420c88507462182413c0450a1d0f6606c882707b2146c512482781b20f6a40fc087164d1f6e12087788f9305343bf478f8a360dfa3bfc08d04491de63bc87c909621f2a3bcc4b5097e238a3b5c2470f4d1c9e25a877e890b1dac24284630e4e1e3c01186fe890b1e3c24282410ef110d621a87cd8a3232aa0e3c1c7028e07dc60e478f8f1e1dac231879d82b22b223c7c47308fe1214011824111c11de601188b508ce22da3bac3ed02961ada3b5c77508e6121401186e1848e207a342c2410d0918ee0a78d0289171f3426088c6890b))))) (q (q (q (ReplayFast.packedGroup 6 0xa4c22d828b00aa036c6a3864880af100c204863d09e63544524842107520a4c02b86498412110202bc21118460b5402b88428c7b2924201842105262d7420483a90c7a150c24c816182c2344431d463d88120844524840305260ea43198d51171618ee25184418a3e14dc2fe8585088118ce5ae8543093118c63d78b010f6108b6116818c889f10e421d844f17cd189e0668bc701850c562478d4e84931c3412483148c1f0d641db8533014233322fcc015018515de0cb800b08751456050869488d702841dc846a8583156412482c080fb145403e8366891715dc245443d897210f22fac8fd160224022acc5590f7a130442b4577897612e43e245639092311c426455f85262b3a2acc4b909761eb218ac559062a1ce22acc4c10e4d145616c84b909761b5c35187ac89ff343c1d68b4888830b642208437960210da191c2e9187234c41d5832300ae2832271c1a30a5d128e12386848813100c4ae80c50806354420444558022352a21bc4371295114e25d896688a30ba461c83ab062e1ba2226c36105b1110625d836716021b6421fc07f0f6110f616c84bb16021f8221bc2d909821bd2204c4cb09723512201c21f0a3229cc11243f594462e7a1ebc3a7188d0f1625e84bf0e610b3e25e82ce8753118c5ae8484873b1cdc260877c871b093c3974387873625ec439427b84f60344313411995d204621bfc24f1a09074629181d0827f157c2ac813e86db0edc1b640358da61e0c01a873c86fb108c6b6434785ce016a18fc23d11790c6648388ff071a240a16cc2d9128a13043f842d9897612e43ef42d7847a23aa169c97312fd0b3e120875c859b006c3b342cb82aa087a08dcba502350b261528a4885830b0439d84c10f01097612e87eb09722042160c4bb09721cc215cc1a30cf10ace4dc8c76853b12c44c342998e8e04f407b429792d6260c155891c8127024c14e428b88b6016416a416182c2116a143c99913060e344db427188d226da12ec4c10976258210ec00d1a95083627b830283df179c254414d8e8e0bfc1eb401b829a180400d41ed86460eaa0f2c5f915ae06640678c4083b725cc66b41af8ff6253a0d4c38b070e08220b1c055035227c20a7c3dd098621e20a3c26713e20a1a098caf703da129a082c2d70c7903f62b186e881cb329418240bd804e063205cc28b051a278452e82b914b5006e3e4801a816b185c65940b3888210fc53d402f805e02944e340b183b607fa00dc853003502be4948971146100a60148131019502a61c7897c814b12dc25e89608127024c4be829705362562049c2990536251a027c7dd096a24ea017c4b9096e256200dc67b11560a0404988710162006c41581470f2e114c1c8851b0a2a28ac006823f005e013c05280a9041234e41fa837f063e2fbc0b181e505a502a61658a9714020ae41678a9d041a02bc57240a5816a02cc09980fd04120b340e2404f89fe02d405e8415060d00be1c8823f001a01dc5158281016e041405480a50bea351c0278057082e0d1c0e1830514da128c01780b9086e039436584b70d89039635484b70d3502e627183b3073a0ea446888ff04e225ba017c28109fe15e40bd83b301ca236c29c80b914d5006e43080b110e20a0400d814f043e28ac2b3851b0a2a07bc524821d0d16031426e837f02f6131c1048aa880370054049802f082a024c2a18281016221c410e80b509fe00bc11f809308060b6419f800d029a183c28d81af02da2a5c52f8a4b1402006c15c8a55153a10f406d41af841202be20782c1060900be11f80b1059200bc0d78133020a319c00680fd15da053405741af816208fc01782c90126150c10e8495016a1134228800d029a02bc65384a904b902c64388093035e104c3cb814714560e442298093001a0a042088307056602f40588409097212f436140bd817a12dc25e88c704f623da159c23f07820a041be864f056506be43086e1002a06bc049841116ed06be049854305b102ce52580b3140102be11f8281032e063424a8c6908aa0acc27f87c10d4206ba049c0af1056083c33d845301260c641c88632815f22ac4388093078a19ec06280f3015e0a0409a817b09c7280405c8a5e843b18ec05480a50a2a08743c7804f08790f1643883c4887b015404c82d30c91097606280af8cb212d43644093826a024c41581470f2e083c33d8453087a28ac1c8800d038607140d081f5078a1a0405a8693026a02d427f82810a2a146c12e868b06fe02bc2bb863109c60d0a345c2b117de34e212ec25d01e60b2a340c281014a229c079823f0596193e32784fe85970b2c500464f84a205ea058c64f017202c44eb464f948e02cc4f14453828e1c642488904887b1bcc04940af85020acc05784fe855f0abc0f68af700b220f221bca551aa50efe2488a87084635542688a748127053404942cf8d8a090434042b5958e129a04cc055009e07fa049c135044a087c57c851b0a2a146414080931456001c524809903c208fc1e280f3056a02a457a80b509fe2a5c50082b915390ad60038437059e0b4c6538a868133024c5158a49044a001c57c8281026a114c05483bf0aee02d427f8a9714be292c21e863109c60d0c04c82b5154518c61fd86b11549114e0498a2b149208940038af9043e146428a851b08a6013c052863109c60b62229c45309c6292416c464983fe) (q (ReplayFast.packedGroup 6 0x46430081cd0232008c03480dd00a6147c123886f110a138417d41cd80a6091c2a182c08233014c06e82cd104101a603480dd0036014c08c40a38c362d92034c0dd00a601a414183b080d301a406e8053048e3342034c0dd00a6091c034888509c2210412c80a309821eda051c24700a60374127874f1042008c41f8d77131a22bc38e85c480d3091c02980dd049e1d3c41081cd0982028c03487b684b312e444941cd80a603741d841198c021d9a051c0a1077200a408683270772146c28c80a30232357206ec2d9039a12f406e82cf0046031e10582470dc6213c425811d018d073625e82cf039a19841db84eb070a2fc20e6c0dd1a3212f427582cf0046014c1238849109e20dc2588c05003a04dc16485fd070207dc2c38585105a06fc53782730332096206ec4bd0cc20e1c1dd81cd059e008c12388371096147c1cd853701ba17ec02f882d15b62bbc4264387839a12f41678023065b091c424883705aa212a0e6c10b097a0734123832d1091073625e82cf0cc20c9c01182471092213441b81cd18090bae2df8c0485b31804167410d814233e45c581e3027a032e01380ca81bb12c416c82c880d308446a58b8516b6312c034810d01ba20941f882eb0f090e06164848105810cb61d38836859f093c167431b878e2ba2167c2cf003612f4203431784de257a18ac4b709950bfe123824110350bee1f1850685b304c400e42c1826e0b0216ac29b070d0b2625f84bd0f590b0644984b910a1076e21381da809b2c84026423582aa10d210ec1550c8d080e1f68808837b004c0de4101930a2454485402d820200b20dcc0590c5906a6294820282c3148c239406980d206e209bc4bd0a9104c60d18455043a2eac5278519197a2e12064c3ad0bbd015e1e2839c80a7014c02b81310812014c02b840317ca13ac21284f3083e10e414983a902be0e9c6928c05014217f4302800b0b0a171c1b380770192030c1dc8117131a15a2098c41f1ae502c61528bb880d7338c247831502ca28d40c9806b0161015e201805319c6326416040538806014c01282c900a6015c16c870281e3091c334405780ae292420180f109e6159c09b40f180ae014c20480f1004a15145248235025a0b52078c0571492100c68f40578806015c0b0805700a6102420184a305fe346202bc2fb00a6100c02b84f3104e04dc201805700a60bec27988270a8a0bec210813100a617c4149840300ae13cc41383a90cda148429b85fd0b0a17ec56d8587002a102433b841301e206a202bc05700a6100c012813680af014c01285450812014c01282fb0be20a4c20183a900ae03cc29b85fd0bf6161c2c28adb03510bfe09683b9001635020b0c16109c90bee17d870300a50bee201854305150b6604283bb054a0dc211ac683008a08d216ac0451976070c0e28263089d03c62108a5901e20c6a0fdc4c3165106a616a85f1035212e40fd8b010d9d06a62fa86bd06c214340d442d585b210f421b42c98cc212e41f2417187360ecc123866480a705c42018053026d0a2e12385588417091c27f417180a6100c0b840538592014a0b8c1711a3d01f65dc8bab01120f0a029c40300fa04dc201807d00a605c6673878b096613aa09bc24708e904ce69784f280fb100c02981ff14920a4c1d4807d026603cc2518537026e180c2cd84a30416091c41c886710920cb4431413781e614dc2fe85fb15b61614580824703f621d2099c07d14920a4c02981ff0812100c1d4854502e2015c09984e50716147c29b854b026d01f6524829300a607fc210840908060ea46a884f3026201f4124c3fd1a5e3444690838916de07ba105c969097224fa0ffc455149107ee25c894918fa23d20d4c6b304e606641fa41339492108422a805702e20b5409983f3082e0c5c33541718c1a351c1ae8af70416036a09bc367188e1b942e5863681e3004421c4057884229240508533077219c429781a1026203c46ae82ff142d014e02b8053080604dc3304161874e197a09bc70d0966130417d40f38a4614843ec405780a61c2c201805301e6015c12484930ace002c0c98765080600541248493001615dc0b880c281e7014c2a1870a80af014c385805700a6100c2b3824880af014c38580f3002a102402b84930ffa15dc005865b03f6189c04f813680af03cc14984030752015c00580f3002a10243138d1100a205a2079c403002a0a4c20483a90a8618ec1dc851480fb128c6924053880605840298a4905260ea40d480f3180a17f42c2807d05b106a620181611aa213ca0b0c16100a62924149842116ba102420183a9026206a46a881ff01420a2c28d821117422c3c2eb8b9e8517028467c8c23030a0b5431285f8835310841fe8057014233e428d821117422c3c6908571173d0586029842114922d742048403075206a40b0422d849e198a0b0c293093205841088b8b03ff27b422041a980a62924149842108060ea46a883fd00ae3444204405793da3492029ca490526100c1d4805707020a2c22d8d510c92015c1c0828b08b63544204827d04222924210813105260ea42998c230a3a0b54005834d00a60fcc0ff844d045a06a2226cc050bfa1614226445b880613ca1c0c421161e150c2568381173d0a2e5248403002a0a4c5ae8409075218cc6a8863b0b160ee40c28d5680af10845248403075218f42798d5100ae) (ReplayFast.packedGroup 6 0xc9c011810b0326092c0398069167501ce1d38072849711ec1d38c0500d312dc2fe858500d1075e063854301e6031c01f802303ae1c1c212839b0a6e17f42c281f50556092c0af829b10e5092e1dd896283eb091c127875083af0ff4011807b094630142fe8585032601cc25b89b3185101ce25b86bc80870cfc02181f500e5064e25b81ca830b0f9c3a08cda8213009c0c940c7818e008c084856900aa2fc40af83a3084a0a6c60284b10bfa1e2c2e6858501ba29bc1b3850b0862050410c818504de053c1e9418583ae3442084c03f0a8a07dc12540d596f60edc307810900123502063c0c701aa008c2b48707072e03cc29b85fd0b0a057c4d9842481ab008c06385690e0e0e5c079853700aa17ec2d58adb0c120f8c06a40c7807e008c0638185050a09a419681f71826012c1f987bb03420a641de87a084d3031c1344285830a031c1f980f3004614dc09b804b096e104a0c2c18503ee00fc125c149004e065a0c2c0c707e603cc01185370bfa18142c285c7081204da063c0bd0046031c03dc149004e110201fc03f00f6109c2a1849a80f72eec01f84f3007e01ec0118427030a03d4125849704ff10942b4815f1a320a6c60284b10bfa1e2c2e685850846134461c80dd14de23ec285843104320f4a07ac0a1076e03d40448694830b00fc0118185084a1c1c12cc2d502bd092e01f8054830b00fc0c0c02300aa1c1c2b4820b0a4614dc1f185fb177a16ac06ac26f099e1112065c4b10f1501ee01f84270935015625e83fe807f00fc2a18427092a00fc02a801b15ce105a034c24704b100fe01f844f0a8900fe00d83f5003601ec68c806900aa008c1fe849103ee147c29b85fd0b0a06040e281bf007e12f406580d518420fdc5ee8bd91a21032e4ef80cb048e158a0c0c01b1a32008c29b85fd0b0a17340a084bd13be032c218850b08360d844a040cb85361b3a03dc06900aa006c59083f480d3015400d80690302062c1fa858b1a220a0c009843d0c4d015603d85430036015420b407b80f602f6413854480ab032c03d817100aa07dc19e4055884e032c03d817100961254298816500aa016c05e41718a8a07dc27e88ac80ab015413f809f053200e2065c01b0196124409b414d810a0bf2065c07b084e209c24a40bd80360cb203dc01b017a01ec248841680f7109c24a85430196006c05e866d083603cc561817108be008c09a83c301e214dc2fe86030c0a16142ec85c7030a0534272829b13661a8c03d8366830b05740c28449055618d44f582bf081905361e182b10cda2b0c0b8832d029a0b0418a414d84960fec55c844314fd032e00d83f5017b006c05e82850a6212440b280cb086e0534196805b86fa136c26c805a829b008c2518c050bfa161402a827f013e00e4018814d096e091c12c884480b7168c02d8401008601ca21bc01b04d1032e14280cb092210da065c0bd050a0ef40b2853106fa136c26c8149004e0634200827f013e032c01c4285884e1254142844f8092143a196c4b10e3d0a1600d80bd04d3008c25e832c817b02f424883fd03cf151409ec3bb04d1032e142813d013e032a02cc05903ce3252226c35b088b02241b744378036109c1238060817b10dc2138495017a06040c28440817b07dc0a480bc8883012404482a1003110f6028813c886f109c24a801b0a86008c063c4bd018d10d61428a16882f12dc1f24413848e222c43a854f10cd0d7e2c285810b9a10c4411821706be1552204c3f3096212dc123887511161bac00e886716020474149840d0fa60c94584888087fb006c09b43f5897a19821f9c2470bd504de1238136825f2a1c6aa83e717be0b9c5484047808e3312093cc371a260b9c1f88127025d0fc600a8bd6825f04bc20083ed8342304a020c303094e12b40208c6083db07b4253438d9722145c1c643e78102337a1c6c2e91872357c06b83d90ddd073606b808f10ca2eaa0e4c1c908fe07340e4848508ce11fc23c8427099618e454380e70346072423f82410f850c561748d62839309040e483151ade006c32283e707da12fc3f2838c87db0fb412787630aa62ef21f3c315078f006c2a183c6862b09040e486f9062a0a241f0851f05ea0eb440a42f585ea0d2a18ac4b70a86132a167c0d117ed07260e482cf0e7e207c32242cf80360b3c06281c905820f5a0e4c1c9062a006c1e3c4b715990c5618a81c9859e03141f881c90e7e19143f2838706fe1d8469f807702a608920e4c241018a0b3c1748d55003618e420d83f10a860a240b681ad084e07242ee80c505d2355431c8543070e2d8c07382ff04160f740b083c7177907261d18c050c0a181c2e38593048e18443a588130c42187c08e83e704e610345a181c905210fc612083d7003612fc1c643ed849e1d7a1ebc241097e1daa0a7cb43029e2ef21e3c57913de14e408e8a26878b2a7c2228a7c876705241ce40a383ca30e42c684c301450e760248d4a8713106c2a341138346257c5ad826b09f2044a1c3c2e906ba163c3058b7f021e0e1c181804300b6179c31f438789ee18fc3cc438588360b8a1c0c7af01ba1eca17dc7ab0f5e0a6c31842d980920712166c4b7097e1ef20fdcd5b03f63052160c2e91a62127c28b810084b3220406e8866839b006c37f41198482302a06ec29b07ad01a602980dd00d2046400d8c548233014c06e84fb00d3))) (q (ReplayFast.packedGroup 6 0x6400d801f13da018c04e829b108e24ac4928529085a10bc2148258813b00642a28063084e007c049827112ea24744b589ed077a0f8c294809d130611a415581210e2212c408e8299130d027600c801f0509018e00f80190a8a09e414e89ed03ee065400d825108360274446892b021226440eb834f0a520aac2cb85ad0baa2c4c16e82db06f2111c22483eb00c613340ba409d8a8a007c00c8279053a27b404e892503b62c0204ec01f0032151413c829d13da07dc0ca82510836006c23484b1097a07bc4a688771336075c2f185c302e21c54351874b0b4a169c1ee86430b9e2dfc1a6809c82e307dc4f683bd02e22ed400b8ab284a327b44db893713320b0c58086190b0a170c12841958922009c0ca429d92ea24744b589ed077a0f8c2948285130611a415584b1097a261c4a381210e22047414ccbcd04de348c14ac21116b50486025817102422aea142c0fb053909e62a28279003e33bc07d8285050f12fc401428584fe1bc425f81ef0ff109fe25f880a81f714c40b280fa84f30064138c01f04d312fc3f94265810228ca12cc35f0b86184c0c9425193320a1c0c9422d95b6064a0f9c34f0a5a30220f7c3a10a4e0aac1f18b1283b7167c2c28adb0b86064e1f18abf0c11063e2d285a70b9e027209dc0a1027633ec6ae8af703d904c617481e0813b10c410a85ec80f70f74610400382860854604835306aa000c04e404d87420d3c1f18b30803300642a1824b00f6007c05240198112013403d8018809b007c0ed80190a8a00c40c9804d003e063c5d5801b029204c425e894d12a6216448988f912b625441028384831f0044287403183ee05942488149031d0066044801f084e33fc125822d00320a841b785130a2e2a64018803d868200f4183403183de179c0d28347094d0066125822d004e0a841b785170032003c18384fd09ee07cc0d384a88033145c15a82e7003200f40188c69095213e42788196806333dc01889430bed043e5bf8c391a562e3c387810f18c1092e00f8427020908b6213801f0dbd064e1db851506d906364468877162220d209ec35b0705016643b8ce91105013605e804d010a109c00f86df164212fc3fc801b020a1efc40187dd027a0f8c158880b08360aac02c83fb0ffe28fc10b82e280b3005c5d5404d810a109c00f86df164212fc3fc801b00b201343ee87bf10060ac440587ff08360b8c1558215042e28e2084c27112550166590813d00b1013604282a1175500fe5bf82e903d9007e00f804d003600fc128824f097e1902060c54307c9015e1ac8c56809b007c01f824704a212fc328401f98d600fc026803f003e150c084401f80ae00fc00f82830182008c68c8247096212fc36a87b5023a147c602834b0c0a0f842e385bd06ba064a02bc01f018200fc141818d1a3212fc02b896683af17342c2836106ce142c6194057897e109c01f82830046091c6768c050bfa16141c08057029e09cc3d4418d877204b40c0c0271a81007e00f803f0302063425b84bf0036093c2a1873a831b147c59a801b007e008c11685370c0a171c25f824f0e661cd421986cc83032a2400f415d848e1ebc25d86bc803f007c01f8023094630142fe8585094612fc12382fa80af0e34132401f82ba150c0c0815d0a86063401f8023097e259c00f85bd048e1ee43da86bb0f61007e25f84b1031a03cc011820b0a6e18142e3801f00ae00fc1ad8193848e00743da86d50d122dfa0c6c15d007e109c2988165092227dc679415d807e042612382cc803f00fc00f804d848e093c25f872c803f015c084803f0046089c09e8543041603cc29b85fd0b9a0214123801f097e1ec44b387b50f72106c1558431061a0a4c5d585bc803f091c2a1820b01e614dc30285c70bf616ac30185d90b3617f4056804d097e10ac3d889670f6a1ee456582ab02c20cd4224801f05b90136123854304160214149804d17560d340ae84bf12cd05762da818d02ba0a5425f83df0f610576436815d110d0636435887d02bb1224598413d89221ddc62b4135848e093c3aa84bb0e5904260f3805680b30a8402c40fb892227da02bc03f0182006c02b40f193ce0072063c12d010a199c13c4057884e093c02b40c1807e091c164405982ca14c4042804d06e2145c28d8ae319ee1b9c060805901f6245c0c6403f977600fa039c37b00d30574606403f821201cc299806909e600fc0788165018d03c603484bd0cc213cc07884b707ca07dc085c149176903c6034865f0cda03c4279803f08be042c1f281f717a601a40a484f282170eb459d86050b8e0ccc08e840c818f031c20b407380e604262a18069082d01ce03484f3007e01cc2988165018e1512039c069007e008c078866d00e6197c1e184f305622aec15584b707ca209c09a863514d101ce1238a6480d300fc01180730212028403483b9084a042c0af83a705362acc09bc0150d2901a6084807300d2008c141805504fe01cc0118569021210941d6828302be301c14d83ad0b9a161425b8a6f06ce142c218821919690426084854300e601a401f87070a46008c2b4839707c614dc56e8bbd0bf6130c13785ab099e04dc0af844500a904de01185230a6e17ec2d58531069e2a040e882a9012e1d0a084c0730e0e008c2a28425026e04f412c40c793ee0cb2039c06902ca00fc0a4810880d3031c2a180c703ae) (q (ReplayFast.packedGroup 6 0x10e2026c52707c60b0c02686190b3214fc2e28abe80ab18642cc85c50325000e02a8a1b00aa31ac001401f8f2a1e3407487908007000c00f80cb097e0162065c4bf0e790166126865880ab016400f812100aa150c00f8003096e1aaa02cc54300ab04f40f980030a8a05c400f80f500aa084410c80cb170a2d6c06780d704de016202ac0030196000c07a817101f207cc02a854481f3007c09e8003106a09cc07a81f30ad205c425e8859009603e443b886901d20b845e840f58006007c09e854503e605c437680f50422063410cc0cb04222f0c697418d8ad221dc06581a316b633c4137861b0c1103d600180cb003e000c2b4813d031a20d437681f30a8a03d443481ef0496220a0f7c27307c20b3c068850881eb007c0018569027a063407a8170831b20d413986ed023a21dc0c68bd10c2621a42da84b1097a2a2c00e8859062a220a09ec13d0006032a09ec251000607cc2a28171003e04f41088bc3170a2d6c06780d704de29846748d2f1a4d04f6128800303e615140b8813d00ab01541c38264827b094400185690a8a05c400f8d270a52090c3b98219040a09cc3098587150a1acc0678199150e1e7c20d8555069e0d5c3c68793010a347409e40f98096021407c81ef18ad0946001854503e615a412880cb0422007c0018cbf02e22f0c6978b5b04de068c693860919e2186a128c0030196007c0018cbf03e615a42a28251097a0ffc12c8d27070e090c3b9878d0f26047403f83e10ac9096612187730f1a09cc6294251800605c42b484bd07fe0a0c00f8003197e349c12187730432184c2da8a8b062a1e4a125c38700a907ce00f81f3097e1efa10ccb110ee507ce00f8003097e090c39e41ef95c2137a0edc7f300fe1b720dfc531150e31a44fb4171800613ca08fcc371a260a4c16f880481d32f2414687e680d309bc03440e581ca0d0a06dc149014b01146a540638bc614fa02bc2e706721ba200cc5af0989000e00f800300ae006c2a1801880af007c00180a500ae018c108801b02e2006c074818f0aea12fc25e80ef0cc22e145ad82c1019e09bc35c869d16962fda031c01f0036000c0b8801f0006029402b80630036063c00d85270aea2b0c00c84bd0cc212fc077838701b61ae2031c01b031e03a42ba81d700c62b0a02bc0570a8a007c00d8003097a19840b8801b097e03bc0fb80490f75015e00f801b000605c42a280030036007c052818f158612f43308527037e15d402b86b9097e036e1f0801b0b3a09cc29f86130c32161c2d985c701a2117c06d811f075e2ec206dc01b0ce619642b081f71475015e1ac8b7f171e015c1fc80da837f007c00d8003014a15d40eb83e3031e2b0c1cc83c3097a0aac33082b109622ae408681bf07f5075e43b82450d6906fe1ad8c570629063e3638245113505d615082f2814b000c00d801f014a03ec0b8c4b1021b2e9c00e40ef8cb209143df40e990021aba052c01b0006007c00cc4b70fad000e00185430006109c07780e90032007c0528043021a050e10881a316b627c413e864b0b460b9c3478300821b109c15940ef8006150c0774109871e07ca077c01f155a0424077801f0006109c00d814307720acc09d851b0219050e14d8143069e14a458184b70b3e228448883891395050e25b899c81df006400f80ee8213000c2a1801f02122ab2090c4b71141042600f84270566007c00c800301de0a6c0b28ae70a620df426184b7122226741398b030a5216da077c4b7131103a600185430495019e45084bb0f7d018e14d81ee80671c2415d40038a8a018c03380190036007c21381090006211c49580330126209c382811d00fe12c449d8387124e0f842b288f304220ae2019c01f0a8a018c001892b0036211c08481f700ce03a44138705023a01fc258893b070e249c1a883e11822159401987bb11e503a600f84bd1225000e00f80190a8a018c084806700360a6c074841b08d212c4001888d1376149c25e8953104e0e1c38d8bf900fe063c1b240038a8a019c00f8063021212c414d801b074212f4001801d10b2209c376811d070e220c3468c46800703a400f854500c6019c08480190536106c23484b10742149c25e81f7013a000c41380ef0d46048439440ef8b4a173c07784308243311c3518827070e1c5a077c1f70282085410c8bb5037e07141b381990066167c2d4857d0ade1acc077872909021bea001c1d70c26170c0508373015a007c2138227054e18ac3148003086217442d38c4712a230841ee8abf0a7d000e0a08219000607140068a2e81d3019c14d801f0a8a018c084809d003626dc44d83a1104e1c9408e86a30b5216142b785c301d21d2c5d880cf07ba2efc4d441098a8a018c04e8067003e042414d86f08213007c378801f04fe0a1c234841b014214cc00d801f084e0e8425f8cff0f7e075c2938613021208445c5826f0d3a14fc03d87fe82131f44157820504e6302444b853e813b02840b284910809019e00c801f0a8a25d448e80630212019c134803113060274293853f0c32209c2e387110e960474163840a80cf007c00c854500c604244ba801b10d22474273816d04d206b40188983083611a429384b1130e209c388811d013a14fc309861b0c3217342c385930b8e10c4148840b028208540a1806709021acc47f410984de35e4691409d87ba0f84610896e80c7) (ReplayFast.packedGroup 6 0x18c00189d309761642034c5230736176c2fd85ab0c06176401182ab18e213241bc80690895026625c8660812b018c00f80c100c612ec1238d0880c7018c00f8d3b0a8612ec29a4079801e33d2035c6db07d21b62031c079003e025403180d5004f11ac1dc8027185a355a031c079012a01ac03380d501d2007c04a80b5133a24f44e589890a520aac1a7838f01de04b412e86570562026434c8b1306ea0a4c2d885f3149218640c581890172018a04cc2b101f213742638a63051e0a345468aa1013232345aa40ef933a26241c7834f13961cac1b1825d0cae167c06585ab0d3207f205ac0b50976202a05ac0b509761fe205ac4bb0fba1fcc1c782ab0202097426487dd08de0aac3f9838f01de04b415880f9016904062de857b0652168455b40b589920aac26e880f14c6131414680b481f310841748d2b03da06e463281a681df1fcc1a781db06c6195c2cf80cb0af6174a074c01f0a86007c04a80d5077603d412e40d58fae12ec0774095803e150c08240798a86007a02ac3c100f2082404a8054819710842284055898e1374522404f8f4a12ec39e401f809e007c177404f809e01540658121003e259c25a871e8197013c00f845303950156027801f00062392027c0cb00aa048400f804e8197007c3ee84bb1279015600f80031265007e02a85690006015400f8cc301f2116409080ca80f7091c65a405581aa01ec02a801f075a008c60285fd0b0a03a43c584b5049e300a074c003003e02c42798533084203a4108858b0ae62e2c28e81e302be2a0c1a6848d17da19ba074c42101d20abc12440e9891a06fa06ac07b026a007a03dc07b0a8a048400f80cb81d6347a04ec71f048e19f203dc055003e0eb401180f900060ec40508c050bf618146798adb0b8e274c04e807b019630841ee80c9177a30ec27d826f0986196c61c40cb80060ec404e88af00460eb460286050b8e17ec56d80cb030a08445c5826f0d3a0c22065c4fb035e0f84064407b80aa007c00183b101f2008c4e9809d075a30142fd8adb00e6032c1088b8b04de01ec59b40cb80aa000c00f8023075a01cc1ae8c050c0a171c67983b105060abc0408c4509f60f74064408185d23132039cc050c0a171c12384e1176221ea02ac01f075a008c2a2808100aa337428f85370c0617ec2ec8adb0b561c1c0fa860905560f8c13780730a0902c61278b4e8103151400f83ad00460154249851f0a6e17ec3028adb0d820eb4040871f096a248a040c5c70325015600f83ad0046000c28f85370c0a015440e82c31569015600f8023075a147c29b86050b8e000c02a84fb01920f8c26087f480ab000c00f8055089a0ec202ac01f00460eb428f80030ad60bd200fc01f01f226f42b48803000626d424984b50d8226ea00fc055003e05b407c80030202225445080d506ba02c402a801f020203e445080d50a661efc001889502da13cc05085e90982084442c80cb010103563df8003112a0094376816d10ee0e5429483e319ba226c23b807d023a1d2c3c58bcd0b8a10841378599099e043c26083fe80fb14a403e40b1891a338c0ad8bda80fb26ac30b82f680ab007c0b6807d0162009408088830dda0f8402a8869164a216406a84f301d207bc41a82111a5d03565f1888307c21bb43df816d07f60ef425a81eb023a1e2c5478a670842350c58a405580aa03542794055910621dc1ca805504c2226a080c243003d03a615180ec8163000c276801e806f01fc01b407d81f2007c0b68534806f2dd4167401f81f2000c00f88950eae228424987bf0d8212d400e401f806e03e4001807d0f4a1cf43cd80250162007c1ae84c10f0603a41088bdb026503a639e80cb096a1e8a065c4210261007e369878d00fe007a058c03700061e6c39e84c10f060a7c5db8081896a1e2a03ec037010201f41228081016201ac32b835d084200fc12e40b1810203e4122899d04ba262416186190576032c32b407d806e020403e80b1076e19d407c87d680fb00dc040807d0cea097203ec29f00f90206001808107160ebc0578baf01121b12040c00301f2271c10c897d192603a44cb8cff06ba02041088b8b02021b7a040c003013a33045e782af17460f745e6811d01021c8a074c0e9042e0d3c29482c30c3217b415d84190dbe1a7c67f42198006324c22686de806f03e401b87570f7e22844418003112a086433a8be28433000c44a80250dda04742498bb10b86161410c8869096a311c00e82930be508660018675112900de07c8003006e1e9439e879b0f26009436984f304320f843a584c10b861e0c2c282330f1a01fc5fe4233853e08cc076879100aa1e7a10cc3a1072a1e343c880d581aa338c5f84037843200dc2a28245892603ac541874c824305446a840fb8a4e2f3201bc003134e00dc1ca80af0506265a01bc00307c203e44e382450e4633fc07d89c1198201544cb8121010208445c5826f179a14fc08b80370c250206590800319822f3c5e68117004e020431340559a3616c402a424580060f843a58cff0b8a170407d859915b627046608d1b0a7e265c1378d79179d086607c87d70006324c07784c101d619820f9c71300a500de2c285b5006d06360a8871282e3091c4c0413d891e107c1564121912a1c8c4be824516421b12035c15100d503e6273854481eb05441b440cb8986108461c4059826e)))) (q (q (ReplayFast.packedGroup 6 0xc400586268067000400c854500ae15a4021805500a2013429880ed091a107c14983e30a5200cc42e8b12809b000402b82ef0086015401f8051009a15a202ac0190a8a007c672805480af1c1c2a04055803e0064000804305de13cc2b480550626055c01f864d00ad015600c8001003e00fc02182ef0ad2118c02a815700af0ffc029854107c6177c03e85c50f1616542af8a4880ab13cc0ab871280a3057c0be404385de15a410583950a8100fe0fa8d3c807301ec29a403180a202fc0b4817e805f0004279402982ae10ea013c157054a1a0a010c0b109dd006600080030162000400184ee800300842a180270032007c0108001029603ac02940018006008400c8023003e00041c98031115e330c1d283ad184e18142e380a1125e14cc0398689183d006600c80278042209c00f4019803e00840fb8775000626d4391889507260004499801912b20a0c02180af012601fc4ea819c8033000c010801f00020e4c01889c1136a047444a8bf1008602bc03f8019134e0e1c61089c507ba13a200cc019176100862a2801f00020084014814b00a6009c526809507c900a601080230002151400183b113a60ee457388af0506010c1d284c9074e31c43688adc804300042a28021004e1fbc04c801f004200042a28a4d004e015a010c0010a8a007c00183930772028457380290506060401782b30252050c09d8623086900665918bfc800300042a1801f000207dc3ba80190006018c01180550a460e5c29b86050b8e08b42fd40198002150c00f800103ee1dd40008003003e0e4c0fb81950002000c00f8997138224cc00189b507c614a41ca801905a6256419581a904de0a545e74019800626d405e8723023a1d2c5e685c104de2f3c56d811313562712000c01f0072052c5f280190002014c3898021094603cc01f871f095e30a201fc023180a17f42c2809503961af458081b3069e0a4c21c84190aaa085c07881611131008600f80390296000452680528003006400f854500722f940a58001114201a401089cb139a10744ce8989127a131c26e834f055614b402d843b0562118c01f405b85560a4c1588081021100860a58b5d08c6080c1498be50246267449e8989071e0d3c4e582ab0a5a02b40b6822716021a942d2859f149a166c2d5896105ba0de419782f90042025c00a8011046e030c6a58a1d025a040a01fc0810bc9000601f801900ea007c01c8be5029602b40b68227000212bc4cd400189ba131c2f18001087210ec20c82b108c6016c03585e105560d3c53b85e5042a1972000c4c70bc60a4c00084af0e41020610a8a768003016c000806b895e2722000c46f055617841a78b010d4e1a942d2859f07d60cdc2cd85d915b616ac16e8a0f19660de413b8000807f007c01c82030526108403a8be5029601ac4b58877133212e44a6803f0102240c63e82730c26161c2c2856106ca066403f84f50e2901ae00f80390296080c03a8be502da089c03584b9013a244c1c78946813b027c5ae84630526108401f80810139027e49b838f1305027624e81ad013a0e3c42388f318fa09cc30985870b0a15841b2819900fe13d437e409d8992178c14b886911fe348c63e86130c2a161c2d78561027e112a035c01f003200e40a5820300ea2f94056816d044e12e452688591226251c4ad834f00d6115447c40818582138a01fc34d007e2dca03ac0390a8a006400f806980c202e43a24061884235ca02dc4af127500e601c8003076a00bc25c84fa808720744be4039807200642a2812d07cd00e60018019003e151403183b5008602b40b6809d00d200e41598023125e207469f807f00c100e6001801f00c614a42988165074a01d4021814300b60df404f84c315c600e4040826f0a7a184c30a85850bfe176c44a872312fa2dcc03f836280d3000c1d2806300d201d622e80a880d3000c1da80750992018c1d282ab08ca125400f8069028613741588ac080d3000c11380a7103a0d3c03440a7912a25f4486834f00d502760f3801880eb22bc4e0406b85561324237852918fa09cc30986150b0e16642d7839f0ac20de403a8a0e80c72ad44cb4055998626d200cc01900a9015e3f784af0219015633084b90fdd00662a28057003e2f940a58ac300d61fbc00c82b10992071c10483c100aa137455e82ab012a075a02ac127040610541f8401980ae007c561801904122b0c5f2806b0fde11bc0318055012b12bc38f406397ca01ac3f784c90296108410183230526138c0318c0502e227a4272406388be075c2ce853b0d7100663f7801f17ca01ac0a5829f01ea0b145c6820308760e2c28c851100c609bc00c4063814e018a00cccb318e218540eb8019021901ae336818e80c708c40c181bc80af000c1c9401f8006007c031809500ae0ee4050806b01620166685846b00b101ae00f8543003e015c04a80270169015e00f854300c604d400f854300c60a2c05a813d00ae018c03580f90e3e12bc04e406b80c6007c04a80b500ae031c2518023180a17ec2d5813d048e01ac25d8c290396220468d889880d7259c2de87b11a361ee202bc063051602d404a80630046007c09e80b902ba128c60285fb0b56015c6148247013a226406588811a36072a02bcc050bfa16d425d84af0e3e108402b80cb075616f416f835105d60f2403583e9087d02e61dd80f4816b) (q (ReplayFast.packedGroup 6 0x16c423409d80c6027444a40d580b6290a068c6d3023a1e52065c65d013d0226159874500ba195a032c089023500b6032802c8183000430840bf8002046205ec00106fd02ee0008760816b00046a240b18002262a04ec00116f9009e0008026812700044e1408f800203fa043c0011961020e3dd81891a9502062c285b5013901e600082888017027c109801b00161e92026c1d104522ef201ec001009a00f43b7404d803620bc11c88a4807b08f44524039825a00ca015cb8d00a500560008406801f01ac3bd400b847a0022003c0391ade013400a821115fe001c1e8802a800f013401c80150422058c57f8543001600f46b78007011e0c0418284fd067613dc2808799000a01e4007864b08e22c340c88081010608bc07e408186ba0adc1e7809313da0514501404d8016150c174804d131e0f641ae80fc802b00e46b7808701d60142003c00b175600540058bab001a001c15e830709fa14040cb8050802b022c019400b80160044040400b802a00e407580b107b2002c00883030f3211c4043400b8162005401c8b0d002e002c0088a53060613f40c840b1802a006c01c80eb005602ec57f8211010d0206174808107b20c0c0d28798810f031467f4015802e00545d48050809b0ba443c83d90099020e5bf8d6681030ba462084ab01b2013626a85e70f3224c201cc04d05ca00e404081f70aae045451e805081030b640a4815300a100e601c804d80920f64181874901021e6201cc2c10056054c0248225038a00544184009800202bc34388290012239c043803902b21ab201cc001072200e43e74009800220a40578687097e1f3c004881f11510026000804d000202c400080830dee1f9446880090a86237a004c00103de002446c40838002020c59380b51466002600484b111dd02d600080b1897a2322057c0ad006502a600488d8814f2aac5a94033806600fa050c273029d007e1a8801e813f0004265409d86a20f3204cc1b70031025e02281c0812b00044658239047a217c00d8786810f021c110409388220ef2046c04b18360ba461c84ab0a2e06845c7808d1951024600085dd00360dfa047c38d05e1017602e815713f101760ab8a4d184a2ed40ea805d15b2293406b81aa811b344c2f783d480bb0234047805d189d023e041822280bb0004046812d004a0c940958125022e012c0ab89f9176a071c0ea805d0aba0394149805905121774658840d0b8616145818c4700be1d6407f408d804a00fc00d81550691011e280804680f7000431c807b00361e7a040c19f038101f64e7809080f7000416b407580021d9a039c77b00020c7a019c01b00650066107801880e3006c035c0010dfd01a600085dc80c70004410405f80020bfc487887680b3016402dc00111ad01660008c4880af000439f405582aa0146000895c808709cc3b9403380022c5a011c4270066118c242802308fe2a1c2a1804313ee059c00d8051094a015c0734051839a08fa021c42700661214289802308fe039c5e18c5709a500ce019800109a23554028805500860efc0fb85030622042c2a1801b068a053401f404380aa006c21180510086355416f84d10a8600fc5908af5180a115c0d885fd0a26094c2da8b790df22b4c17f4057825e00fa02ac4230662014624881b50e7d010e21184d11aaa2a1c1c580430922059c0ba805f15d21184289832080870e2c0ba808f06422ebc28984a480832b6c34e403f800204e2019c001018900be0008638801300bc47880090f9e277425f88e6801300bc47880090dee00fc46f82c1070e05ec46a811d17a20c54468400981c600bc4788025001200cc3e7403f807e00be273802f008500c6020838c805f00bc0184043808623c2026c4b711e1010e25b88e6806312ec3e740218846123419840098dee012c01880090e9213e42a182df05d2237c46c802107c2235456885b90c322c443048317115100263b6804b11ce2ed43dd8c13115a059c27e828102f622f4004804280631bdc025801b03ee20a43dd8c13115206640bd85610a8600842c688df11aa186c58840218096237c1c388d907c2008400d81f710522ed43dd8c13028222a40bd8199034200c410285890b1a009c0bb85830c36130c10d825b18b601dc12f402191ce1db401088ad009a011c4fc404d834605e40fc808d048620a2010c76d0096140427e833b00421eec60988bd001205ec14081670087120c0b94033897e00ca013c02713e501061748b911abe0f6428b840f008100fe2a188f0807313044644033804a239a017c4e700662574014802e8067006c019402f91de139c017403387de27ca018ca850ac203440cc8c130ded00be25788f080532f942108d2b18720ba419181a10aa2344a013c01b027100860e2850100e1007e2fe85fb0b6a2b6c0fd4019828e07645a3400380da0802000cbbb0032150c00080270072000c010841f003e12e451083fe804f000c00c802f0002008401383b901420162013c0270a860062013c001004e014401f82ef00ae000c010801f00721264014829308de0e3c0184027800600640008021003e150c013403189920d3c155852d16022c4c35285a50b3e0fac19b859b0bb22b6c2d582dd141e32cc0e7837880330064381801f003215146728001003213cc01980a10a6605bc00f8701000200cc2798283014234bc1088137002a) (ReplayFast.packedGroup 6 0xe8402d406787b6023a023c2e9011d00b606c808e804b00b4012809f00ce12e425b80d701f500960168025008e02bc25f84c1004603ec2a18079018201c40cd809280e3016c03c838b17c60e5433f80fe808f011c07d84bd0229011e2a1802d004a01e4060800101e22f143098587000e03cc0f280be805b007408c80ca804b02740168047004a0072023c02d09620422016c09f00ce12e425b80fb00ba008a012c09d004a008c25f84bd015e03ec2a18095008e012c016807901e6187404780c1021a03bc0388032821b012c0268351045604345488c74804b009404e4109804a008a05fc08f0212027c0798543017e01e208cc4b5096202bc08ac0110045042627384b90196042407d410d879616ec2dc858d0c32156a084c067013e12dc06bca4d004503061ee83e107c6023c68080fe817f228c049c00101e101fe03f87e6812308e4060408d803602fa035c4bf0013007c0574007800e0064086800901250066000801900a2023457c401982921202003c019000e01ac06b8009150501ae00c80070211006608a8018800f045400c8115000e008c2b68050800f016c003808f022a150c048801d150e01ec234841b00d601a41ce8141086217442d38ccf00f104260088108822f020405f411580e6008c0d1810e8227002411a8010821f12c400e410d80620072076c23901c1024600880318962008a00ec00101da020411c80910036007200fc01f006100d600f8034801f007c0074059803e0162085c01f1a59009e00f802681a3007c0684089803e0222005c01f001501ee00f807a8087007c021404f803e013a033c01f00cd042600f82d2820f007c18c4105803e05ea081c01f0565040600f890281ff007c43b40fd803e232207dc01f10b103e600f86d281eb007c36e40f3803e20d2078c01f105103be00f886881db007c47740e9803e1e52073c01f0fe5039600f880281c7007c3e840e1803e22a206ec01f11fd035600f87ce818f007c37d40c5803e1dca05fc01f0f0502e600f87f8816b007c3c840af803e1efa050c01f0e79027600f86ec8123007c3d14077803e027c03384bb006101d613181de80c70d6c047402d809600b202bc3dd00ab3404047401f8002007a029c4bd002900fe109802b804612dc015403180020c2a015c543013d00a65a881dc804701d400d809c803f00c402d80290a86007c1d68078803f008c02b801f006605440f9401f80ae008c0148ce700c600c40158247003a301412084210a8601e440c87a7003e130404789dd102d00ae24e80c4805303140188029013e12e405f40298056015c0118029017200ca014c02300c6015c018805b00520e9c04840298a3e14dc2fe85850052027c123824109761e9a014c029011e080c1498c47012100ae011806300ae00c402d80770056149411d803f00f20eb429b85fd0bf6161456d8053031a2cfc1f083e3011e2edc5cd8293069a0d741b0885a80a700c4015823b0046015c029814b0ab100ae03b80570046016c015838b075a015407a84b9118100ae02b802300560284029402b8056008c03b842100c600c402d807901220ccc602801f0b9217ec04783e315b62e6c1ae805e805701dc011842100ae02bc015814b016a063425d8652816b015c0118421005602860a5848a80ef00c404f406380460ea40a8805780ae00c601181590805008e0318031078e008a018c033018e016c03180d500ee11fc0e480c50122091c12083a7016a0bac04780310142204a06ac023039204b41eb8bd7016b12f405a40bf802a006c05f40c780c6008c0e480c70065018e031801b00e903261418032811f023c06a801b01910356000801b0102341a064c0810f25023600d8b590346023426b40198192000400c847c81932ea400681c281530a6c02d40a38342350c0e0404d87c20132023c1a3008d02560f883ec80e3021412f405b80022844038805a80e7002444f801080b7016c00d807280df002444f4055874e025201ac0a911dd005e00b86b6801f01442a1801b0eda09d43ce80250012003c068873d00aa1e4c6b782810ee612d43d18421014634cc01a857f145201bc50f405580361b4c13a879507c2228c02a87731a6a2c7416840c3820e2692049c21d0021015603d879501a203ea008c00101c1002624980550012030c24980508013014c00884930a86020402880930012009444e8c0f15f203440f48199090e1dca008c011092630c402840c38d5a0b2a059c0b3078902561d68094817b006c03440278186009a056c0f50a86124c18983c28133054c5f5408d85022cac04c4081847a090c127800880d70a6c03440598a861d12023cc13008e27e2026c081023e170c5b4402f829607fa016c08d05d20832011c023005e01a402c847f005a017c000802f00b20314011806900f20e8c25b809f097e12f460280b50bfa161406e808f029e0e1c00387c0805f008c00d80bd005e0e9c035402f800207240198d030282008c00d80bd00d611fc14d8c050bfa17342c28bad086100b623f82d4804700040e481b5000207240198b21015a01e402f8023072e0f8c6028bbd0c0a171c01680d50192315c05a402d872e301430285c70bf616ac2fe85b5101a0f8c5de81d30a3e0d341ad804d03a20dd4047830f16ae15340168bb0804700040e4846708f200bc011809e81af005425e809c80b7))) (q (ReplayFast.packedGroup 5 0x9c00780230962007403c8069010e005c05480910d4600dc629859f006a017c56d8bfb00a9007e00c8099006500660138007005a003c01184b1003a12fc073837701ca02a400c8d5500f6106c293801f0042224460480b9069a015403383dd019e000412a87c101aa00a412d4021840e00e200fc52706a20f846238c091916167c12b804080330b7c4028046800f00b42a1800f004612fc00c800701c500660008018802f013402580470e92005c1824019805a001406e803d00b6003c01180a90962007408280e100fa011c00c80c70096026c3a480168033001406e803d00b6038400780230152041403e84b1003a006402b819a80330014080852901ba00f4083810b023a2f3403f87e7020a3324012400f801e01cc016400f8002001c00c800f0076007425a801e801f001c0168281020a00640178543010200ac01082ed00f6003c24980bd0caa05ac05982df14f2184c2da896d016100861df80208057007425a8048803300b4012801b00020064015404981ce038c07281ef01e900ae012806f0036007425a802a80771084047402f80ba1c0c2a1802f042601da017c62f004900b6009800a804f004c2a1800a8033008403840138976004c00f84e7009e0092009c4b7004612bc00e84b90026009400d8a4d022d004e009821300e9004e25b8023095e293400e401181be019a006c0f3000203b2002c0110046043c00c8001005e068c26b8013005a030c4d28111001a00140134013805a00bc6a587bb018626940ec8111030e004c013402d805e068c24f895f04ce09ac250831d005a352c3dd80a30026061c575803b00da009c05580b70a8a0ee4066403b9a961eec4aa80a3010500b60d1895f093e0c74135803b011200b402488888113068c4af849f063a029c57584d6810708041d9851901461eec0d184ad014e0804016808306362742017c103002300445c380248023084c0088213005e00742578088800f000404b80d5000e130407e4007811a084c0008095012e0144075800701a9025e11c808c812b0254044808c812b023425d801e809f006c040804e811b35bc01240898426027a017c02f00a101d625c80148063023400a4003800e000c01880458036002201cc00101a900c6001802b81020282003c4bf0045000e00385430072034c015807500620074052808904fa011406d87bb000611b2044c9a5012d00c604480308057001c2a1808900562d6c081402b800e02240154039800e00e407b800701120254015c20f00550256044800704da06ec10f802a809b016c0264007800e1512044c5f10112044c466409380c60daa047c04703c101c6040800e80b7) (q (ReplayFast.packedGroup 3 0xe0018016800300140008025000706d40034001800e001401980850006000408280c90046084c01f805f001a01e430486130b0e12f45428015019e12fc4f28008800b005c011800b001a0014035400b800e032400b805f000209540828011001620cc048401184aa001c0318011002e008c0098052802f001c06480010a5600cc040801b163a022c05d80c50086005c03180930ee20e2c06889bf01d1005e00380c9016a20cc07c4013808e043a005c35701e6027407883e904f5001e00980070102003c0058073004612f4018400f8102003c2608030801f020402280a0800f007c012802d0032001c12a8001020a) (ReplayFast.packedGroup 1 0x70002000c0308001000e002402c8003000201cc2a2400380060012004c065006500160008007001e032403b80ad00a1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21757 : (runProg 6 (evenMask 217) (s21757,get4 s21757 0) p21757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h66 h94 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s21757 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z5292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1233 u96 96),Z6852,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R Z2452 u127 127),Z3861⟩,⟨⟨(R u66 Z477 66),Z5394,(R u66 Z477 66),(R u66 Z477 66)⟩,⟨(R (R Z1601 u96 96) u127 127),Z7639,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2681,Z4807⟩,⟨⟨(R u7 Z716 7),Z5556,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1971 u110 110) u118 118),(R u128 Z2924 128),(R Z4996 u100 100)⟩,⟨⟨Z1000,Z5780,Z1000,Z1000⟩,Z2237,Z3564,Z5145⟩⟩,⟨⟨⟨Z141,Z5321,Z141,Z141⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6943,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u121 Z2538 121),Z4255⟩,⟨⟨Z529,(R Z5415 u124 124),Z529,Z529⟩,⟨(R u66 Z1756 66),Z7781,(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2757,(R Z4857 u124 124)⟩,⟨⟨(R u32 Z778 32),(R Z5674 u100 100),(R u32 Z778 32),(R u32 Z778 32)⟩,(R u71 Z2022 71),(R u57 Z3020 57),Z5044⟩,⟨⟨Z1053,(R Z5821 u124 124),Z1053,Z1053⟩,Z2253,Z3708,Z5187⟩⟩,⟨⟨⟨Z288,(R Z5358 u100 100),Z288,Z288⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7163,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,Z2620,Z4751⟩,⟨⟨Z581,Z5457,Z581,Z581⟩,⟨Z1826,Z7832,Z1826,Z1826⟩,(R u62 (R u54 Z2792 54) 62),Z4889⟩,⟨⟨Z864,Z5712,Z864,Z864⟩,Z2072,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5074⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z5855 u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R Z2292 u100 100) u124 124),Z3758,Z5208⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5376,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1484,Z7471,Z1484,Z1484⟩,Z2665,Z4788⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z5494,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1879,(R Z2875 u127 127),(R Z4940 u100 100)⟩,⟨⟨Z948,(R Z5750 u124 124),Z948,Z948⟩,(R (R Z2157 u46 46) u58 58),Z3422,Z5093⟩,⟨⟨(R u71 Z1171 71),Z6782,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u63 Z2404 63),Z3808,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R Z5301 u124 124),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u57 Z1253 57),Z6859,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2477 u46 46) u64 64),Z3866⟩,⟨⟨(R u66 Z481 66),Z5399,(R u66 Z481 66),(R u66 Z481 66)⟩,⟨(R Z1605 u127 127),Z7704,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2685,(R Z4824 u124 124)⟩,⟨⟨(R u71 Z740 71),Z5572,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1977,(R u57 Z2941 57),Z5013⟩,⟨⟨Z1009,(R Z5786 u124 124),Z1009,Z1009⟩,Z2241,Z3593,Z5151⟩⟩,⟨⟨⟨Z184,(R Z5325 u124 124),Z184,Z184⟩,⟨(R u28 Z1347 28),Z7004,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u54 Z2566 54),(R Z4545 u124 124)⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R Z5429 u124 124),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1765,Z7793,Z1765,Z1765⟩,(R (R Z2767 u118 118) u125 125),Z4862⟩,⟨⟨Z791,(R Z5687 u100 100),Z791,Z791⟩,Z2036,(R u63 (R u57 Z3030 57) 63),(R Z5052 u124 124)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R Z5830 u124 124),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2257,Z3715,Z5194⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5363,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u28 Z1409 28),Z7198,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2637,Z4761⟩,⟨⟨(R Z596 u92 92),(R Z5462 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1830,Z7851,Z1830,Z1830⟩,(R u63 Z2830 63),(R Z4899 u124 124)⟩,⟨⟨(R u66 Z902 66),Z5720,(R u66 Z902 66),(R u66 Z902 66)⟩,(R Z2081 u100 100),Z3335,Z5079⟩,⟨⟨(R u7 Z1139 7),(R Z5864 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2316 u46 46) u61 61),Z3763,Z5216⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5380 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7484,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2669,Z4792⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5499,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1905,(R u54 Z2881 54),Z4948⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z5758,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R (R Z2183 u110 110) u122 122),Z3454,Z5098⟩,⟨⟨Z1182,Z6788,Z1182,Z1182⟩,(R u63 Z2413 63),Z3829,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R Z5310 u124 124),(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨(R u121 Z1274 121),Z6867,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u128 Z2497 128),Z3881⟩,⟨⟨Z485,Z5404,Z485,Z485⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7728,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2699,(R Z4842 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5584 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2007 71),(R u121 Z2955 121),(R Z5019 u124 124)⟩,⟨⟨Z1019,(R Z5800 u124 124),Z1019,Z1019⟩,Z2245,Z3614,(R Z5163 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5334,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1389 u92 92),Z7071,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2584 u58 58),(R Z4739 u100 100)⟩,⟨⟨(R u28 Z552 28),(R Z5446 u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z7810,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,(R u62 (R u54 Z2777 54) 62),Z4868⟩,⟨⟨Z802,(R Z5695 u100 100),Z802,Z802⟩,Z2044,(R u121 Z3059 121),Z5062⟩,⟨⟨Z1079,Z5839,Z1079,Z1079⟩,Z2261,Z3722,Z5199⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5367,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7273,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2645,Z4768⟩,⟨⟨Z609,(R Z5471 u124 124),Z609,Z609⟩,Z1834,Z2852,Z4917⟩,⟨⟨(R u66 Z906 66),(R Z5730 u124 124),(R u66 Z906 66),(R u66 Z906 66)⟩,(R u57 Z2089 57),Z3353,Z5083⟩,⟨⟨(R u7 Z1148 7),Z6719,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2336,Z3782,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5385,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1554 32),Z7508,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2673,Z4796⟩,⟨⟨Z680,(R Z5506 u124 124),Z680,Z680⟩,(R (R Z1922 u69 69) u97 97),(R u128 Z2909 128),(R Z4954 u100 100)⟩,⟨⟨(R u28 Z975 28),Z5768,(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2188 u110 110) u122 122),Z3471,Z5111⟩,⟨⟨Z1212,Z6795,Z1212,Z1212⟩,Z2429,Z3837,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5317,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R u28 Z1302 28),Z6879,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2507,Z3885⟩,⟨⟨Z503,Z5409,Z503,Z503⟩,⟨Z1724,Z7774,Z1724,Z1724⟩,(R (R Z2717 u100 100) u124 124),(R (R Z4847 u100 100) u124 124)⟩,⟨⟨(R u32 Z768 32),(R Z5666 u100 100),(R u32 Z768 32),(R u32 Z768 32)⟩,(R u71 Z2016 71),(R u121 Z2962 121),Z5036⟩,⟨⟨Z1023,(R Z5809 u124 124),Z1023,Z1023⟩,Z2249,Z3654,Z5180⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z5353 u100 100),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7088,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R Z2611 u118 118) u122 122),Z4745⟩,⟨⟨(R u28 Z563 28),(R Z5450 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1822,Z7827,Z1822,Z1822⟩,(R u62 (R u54 Z2786 54) 62),(R Z4881 u124 124)⟩,⟨⟨(R Z809 u96 96),(R Z5702 u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,Z2058,(R u63 Z3231 63),Z5069⟩,⟨⟨Z1105,Z5847,Z1105,Z1105⟩,Z2275,Z3739,Z5203⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5371 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7407,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2661,(R Z4782 u124 124)⟩,⟨⟨Z641,(R Z5486 u124 124),Z641,Z641⟩,Z1838,Z2863,Z4928⟩,⟨⟨(R u66 Z910 66),(R Z5741 u124 124),(R u66 Z910 66),(R u66 Z910 66)⟩,(R u121 Z2112 121),Z3382,Z5088⟩,⟨⟨(R u71 Z1163 71),Z6756,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2345 u110 110) u125 125),Z3789,(R Z5253 u100 100)⟩⟩,⟨⟨⟨Z452,Z5390,Z452,Z452⟩,⟨(R u63 (R u32 Z1563 32) 63),Z7586,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,Z2677,Z4802⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5540 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u54 Z1940 54),(R u128 Z2913 128),Z4973⟩,⟨⟨(R u28 Z987 28),Z5775,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2213,Z3505,(R Z5135 u100 100)⟩,⟨⟨Z1224,Z6837,Z1224,Z1224⟩,Z2440,Z3854,(R Z5283 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z5296 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1235,Z6854,Z1235,Z1235⟩,Z2454,Z3862⟩,⟨⟨Z478,(R Z5395 u124 124),Z478,Z478⟩,⟨(R (R Z1602 u96 96) u127 127),Z7656,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2682,Z4809⟩,⟨⟨(R u71 Z733 71),(R Z5557 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1974 u110 110) u118 118),(R Z2927 u118 118),(R Z4998 u100 100)⟩,⟨⟨Z1003,(R Z5781 u124 124),Z1003,Z1003⟩,Z2238,Z3566,(R Z5146 u124 124)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5322,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6955,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2544 121),Z4269⟩,⟨⟨Z538,(R Z5419 u100 100),Z538,Z538⟩,⟨(R u66 Z1757 66),Z7787,(R u66 Z1757 66),(R u66 Z1757 66)⟩,Z2761,Z4859⟩,⟨⟨Z780,(R Z5676 u100 100),Z780,Z780⟩,(R u71 Z2023 71),(R u57 Z3021 57),(R Z5045 u124 124)⟩,⟨⟨Z1058,Z5823,Z1058,Z1058⟩,Z2254,Z3710,(R Z5188 u124 124)⟩⟩,⟨⟨⟨Z289,(R Z5359 u100 100),Z289,Z289⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7167,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2623,Z4752⟩,⟨⟨(R Z593 u92 92),Z5458,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1827,Z7843,Z1827,Z1827⟩,Z2825,Z4891⟩,⟨⟨Z873,Z5713,Z873,Z873⟩,(R Z2077 u100 100),(R u128 (R u126 Z3304 126) 128),(R Z5076 u100 100)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),Z5857,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2293 u100 100) u124 124),Z3759,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5377,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,Z7473,Z1487,Z1487⟩,Z2666,Z4789⟩,⟨⟨Z652,Z5495,Z652,Z652⟩,Z1894,(R Z2876 u127 127),Z4941⟩,⟨⟨Z950,Z5754,Z950,Z950⟩,(R (R Z2159 u46 46) u58 58),Z3427,Z5094⟩,⟨⟨(R u71 Z1172 71),Z6784,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u63 Z2407 63),Z3809,Z5262⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z5305 u124 124),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u57 Z1254 57),Z6861,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2478 u46 46) u64 64),Z3868⟩,⟨⟨Z482,Z5400,Z482,Z482⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7708,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2686,(R Z4838 u100 100)⟩,⟨⟨(R u71 Z742 71),Z5573,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1986 7),(R u57 Z2945 57),Z5015⟩,⟨⟨Z1012,Z5790,Z1012,Z1012⟩,Z2242,Z3595,Z5153⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5328 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1349 28),Z7005,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u54 Z2567 54),(R Z4547 u124 124)⟩,⟨⟨(R (R Z545 u67 67) u73 73),(R Z5443 u100 100),(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,⟨Z1773,Z7798,Z1773,Z1773⟩,(R (R Z2769 u118 118) u125 125),Z4864⟩,⟨⟨Z795,(R (R Z5691 u100 100) u124 124),Z795,Z795⟩,Z2041,(R u63 (R u57 Z3031 57) 63),(R Z5054 u124 124)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z5833 u124 124),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2258,Z3716,(R Z5196 u100 100)⟩⟩,⟨⟨⟨Z293,Z5364,Z293,Z293⟩,⟨(R u28 Z1410 28),Z7261,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2638,Z4762⟩,⟨⟨(R Z597 u92 92),Z5466,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1831,(R u63 Z2836 63),(R Z4901 u124 124)⟩,⟨⟨Z903,Z5722,Z903,Z903⟩,(R Z2082 u100 100),Z3337,Z5080⟩,⟨⟨(R u7 Z1141 7),(R Z5866 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2318 u46 46) u61 61),Z3764,Z5218⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5382,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7485,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2670,Z4793⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5501 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1911,Z2888,Z4949⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R Z5759 u124 124),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R (R Z2185 u110 110) u122 122),Z3455,Z5099⟩,⟨⟨(R u32 Z1193 32),Z6789,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u63 Z2420 63),Z3830,(R Z5266 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5313,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1288,Z6874,Z1288,Z1288⟩,(R u128 Z2499 128),Z3882⟩,⟨⟨(R u66 Z486 66),Z5405,(R u66 Z486 66),(R u66 Z486 66)⟩,⟨Z1712,Z7769,Z1712,Z1712⟩,Z2705,(R Z4843 u100 100)⟩,⟨⟨(R u71 Z749 71),(R (R Z5661 u100 100) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2010 71),(R u121 Z2956 121),Z5025⟩,⟨⟨(R Z1020 u92 92),Z5802,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2246,Z3619,(R Z5170 u124 124)⟩⟩,⟨⟨⟨Z247,Z5336,Z247,Z247⟩,⟨(R Z1390 u92 92),Z7073,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R Z2607 u118 118) u122 122),Z4741⟩,⟨⟨(R u28 Z554 28),(R Z5447 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1816 u67 67) u100 100),Z7813,(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u62 (R u54 Z2780 54) 62),Z4869⟩,⟨⟨(R Z805 u96 96),(R (R Z5696 u100 100) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,Z2047,(R u121 Z3060 121),Z5064⟩,⟨⟨Z1082,Z5840,Z1082,Z1082⟩,Z2262,Z3733,Z5200⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5368,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1414 28),Z7304,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2646,Z4769⟩,⟨⟨Z628,Z5477,Z628,Z628⟩,Z1835,Z2854,(R Z4919 u124 124)⟩,⟨⟨(R u66 Z907 66),(R Z5736 u124 124),(R u66 Z907 66),(R u66 Z907 66)⟩,(R u57 Z2091 57),Z3357,Z5084⟩,⟨⟨(R u7 Z1149 7),Z6720,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2339,Z3784,(R Z5247 u100 100)⟩⟩,⟨⟨⟨Z386,Z5386,Z386,Z386⟩,⟨(R u63 (R u32 Z1557 32) 63),Z7518,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2674,(R Z4797 u124 124)⟩,⟨⟨Z683,(R (R Z5530 u100 100) u124 124),Z683,Z683⟩,(R (R Z1923 u69 69) u97 97),Z2910,Z4959⟩,⟨⟨Z976,Z5770,Z976,Z976⟩,Z2189,Z3498,(R Z5113 u124 124)⟩,⟨⟨Z1215,Z6807,Z1215,Z1215⟩,Z2432,Z3839,(R Z5275 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6880,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u57 Z2509 57),Z3886⟩,⟨⟨Z514,(R Z5410 u124 124),Z514,Z514⟩,⟨Z1726,Z7777,Z1726,Z1726⟩,(R (R Z2718 u100 100) u124 124),Z4849⟩,⟨⟨(R u32 Z770 32),(R Z5668 u100 100),(R u32 Z770 32),(R u32 Z770 32)⟩,(R u71 Z2018 71),(R u121 Z2963 121),(R Z5040 u124 124)⟩,⟨⟨Z1025,(R Z5812 u124 124),Z1025,Z1025⟩,Z2250,Z3656,(R Z5181 u124 124)⟩⟩,⟨⟨⟨(R u66 Z285 66),(R Z5354 u100 100),(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u28 Z1398 28),Z7093,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2612 u118 118) u122 122),Z4747⟩,⟨⟨(R u28 Z565 28),(R Z5451 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1823,Z7828,Z1823,Z1823⟩,(R u62 (R u54 Z2787 54) 62),Z4883⟩,⟨⟨(R Z810 u96 96),(R (R Z5703 u100 100) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,Z2059,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5070⟩,⟨⟨Z1108,(R Z5848 u124 124),Z1108,Z1108⟩,Z2281,Z3741,Z5204⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5373,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7436,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2662,Z4784⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z5488,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1839,Z2864,Z4929⟩,⟨⟨(R Z912 u81 81),(R Z5745 u124 124),(R Z912 u81 81),(R Z912 u81 81)⟩,(R u121 Z2115 121),Z3384,(R Z5090 u100 100)⟩,⟨⟨(R u71 Z1165 71),Z6757,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2346 u110 110) u125 125),Z3803,(R Z5254 u100 100)⟩⟩,⟨⟨⟨Z453,Z5391,Z453,Z453⟩,⟨(R u63 Z1566 63),Z7598,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2678,Z4803⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5547,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1951,Z2914,(R Z4977 u124 124)⟩,⟨⟨(R u28 Z988 28),Z5776,(R u28 Z988 28),(R u28 Z988 28)⟩,Z2214,Z3519,(R (R Z5136 u100 100) u124 124)⟩,⟨⟨Z1227,Z6848,Z1227,Z1227⟩,(R Z2448 u127 127),Z3858,Z5286⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5299,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u57 Z1242 57),Z6856,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2463,Z3863⟩,⟨⟨Z479,Z5397,Z479,Z479⟩,⟨(R (R Z1603 u96 96) u127 127),Z7701,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2683,Z4810⟩,⟨⟨(R u71 Z736 71),Z5568,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1975 u110 110) u118 118),(R u57 Z2939 57),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z1006,Z5783,Z1006,Z1006⟩,Z2239,Z3589,Z5148⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5323,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6978,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2556 u81 81) u97 97),Z4297⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z5424,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u66 Z1758 66),Z7791,(R u66 Z1758 66),(R u66 Z1758 66)⟩,Z2764,Z4860⟩,⟨⟨Z785,(R (R Z5678 u100 100) u124 124),Z785,Z785⟩,Z2030,(R u57 Z3022 57),(R Z5049 u124 124)⟩,⟨⟨Z1064,Z5824,Z1064,Z1064⟩,Z2255,Z3712,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z5360 u100 100),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7169,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2632,Z4753⟩,⟨⟨Z594,Z5460,Z594,Z594⟩,⟨Z1828,Z7844,Z1828,Z1828⟩,Z2826,(R Z4892 u124 124)⟩,⟨⟨Z879,Z5714,Z879,Z879⟩,(R Z2078 u100 100),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128),Z5077⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R Z5858 u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2294 u100 100) u124 124),Z3760,Z5211⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5378,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1490,Z7480,Z1490,Z1490⟩,Z2667,Z4790⟩,⟨⟨Z654,Z5496,Z654,Z654⟩,Z1899,(R Z2877 u127 127),Z4944⟩,⟨⟨Z952,Z5755,Z952,Z952⟩,(R (R Z2161 u46 46) u58 58),Z3451,Z5095⟩,⟨⟨(R u71 Z1174 71),Z6785,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u63 Z2409 63),Z3823,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5307,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u121 Z1265 121),Z6864,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2480 u46 46) u64 64),Z3875⟩,⟨⟨(R u66 Z483 66),(R Z5401 u124 124),(R u66 Z483 66),(R u66 Z483 66)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7717,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2693,(R Z4839 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5575 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1987 7),(R u57 Z2947 57),Z5017⟩,⟨⟨(R Z1017 u92 92),(R Z5794 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z2243,Z3596,(R Z5155 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5329,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1384,Z7031,Z1384,Z1384⟩,(R u54 Z2572 54),Z4735⟩,⟨⟨Z546,(R Z5444 u100 100),Z546,Z546⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z7799,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,(R (R Z2770 u118 118) u125 125),Z4865⟩,⟨⟨Z797,(R Z5693 u100 100),Z797,Z797⟩,Z2042,(R u57 Z3032 57),Z5057⟩,⟨⟨Z1076,(R Z5835 u124 124),Z1076,Z1076⟩,Z2259,Z3718,Z5197⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5365,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7265,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2642,Z4763⟩,⟨⟨(R Z598 u92 92),Z5467,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1832,(R u63 Z2843 63),Z4904⟩,⟨⟨(R u66 Z904 66),(R Z5723 u124 124),(R u66 Z904 66),(R u66 Z904 66)⟩,Z2083,Z3341,Z5081⟩,⟨⟨(R u7 Z1145 7),(R Z5869 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2320 u46 46) u61 61),Z3776,Z5219⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5383,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7486,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2671,Z4794⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5503,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R (R Z1919 u69 69) u97 97),(R u54 Z2890 54),(R Z4950 u124 124)⟩,⟨⟨Z970,Z5762,Z970,Z970⟩,(R Z2186 u122 122),Z3456,(R Z5100 u124 124)⟩,⟨⟨Z1205,Z6790,Z1205,Z1205⟩,Z2423,Z3833,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z5315 u100 100),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u28 Z1290 28),Z6876,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u128 Z2500 128),Z3883⟩,⟨⟨(R Z489 u73 73),(R Z5406 u124 124),(R Z489 u73 73),(R Z489 u73 73)⟩,⟨Z1714,Z7771,Z1714,Z1714⟩,(R (R Z2713 u100 100) u124 124),(R Z4844 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5663 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2012 71),(R u121 Z2957 121),(R Z5027 u124 124)⟩,⟨⟨(R Z1021 u92 92),Z5804,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2247,Z3620,(R Z5176 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5338 u124 124),Z267,Z267⟩,⟨(R Z1391 u92 92),Z7078,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2608 u118 118) u122 122),Z4742⟩,⟨⟨(R u28 Z556 28),(R Z5448 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1819,Z7823,Z1819,Z1819⟩,(R u62 (R u54 Z2781 54) 62),(R Z4874 u124 124)⟩,⟨⟨(R Z807 u96 96),(R Z5699 u100 100),(R Z807 u96 96),(R Z807 u96 96)⟩,Z2048,(R u28 Z3091 28),Z5066⟩,⟨⟨Z1088,(R Z5841 u124 124),Z1088,Z1088⟩,Z2269,Z3735,Z5201⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5369,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,Z7366,Z1447,Z1447⟩,Z2649,Z4778⟩,⟨⟨Z629,(R Z5479 u124 124),Z629,Z629⟩,Z1836,Z2855,Z4921⟩,⟨⟨Z908,Z5739,Z908,Z908⟩,(R u57 Z2093 57),Z3372,Z5085⟩,⟨⟨(R u71 Z1158 71),Z6749,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2342 u110 110) u125 125),Z3786,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5387,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z7535,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2675,Z4799⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5533,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1924,Z2911,Z4962⟩,⟨⟨(R u28 Z978 28),(R Z5772 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2210,Z3500,(R Z5132 u100 100)⟩,⟨⟨Z1220,Z6816,Z1220,Z1220⟩,Z2434,Z3840,Z5279⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1322,Z6925,Z1322,Z1322⟩,(R u57 Z2518 57),Z4189⟩,⟨⟨Z517,Z5412,Z517,Z517⟩,⟨Z1729,Z7778,Z1729,Z1729⟩,Z2719,Z4853⟩,⟨⟨(R u32 Z774 32),(R (R Z5670 u100 100) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,(R u71 Z2019 71),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5042⟩,⟨⟨Z1046,(R Z5814 u124 124),Z1046,Z1046⟩,Z2251,Z3663,Z5184⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z5356 u100 100),(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7141,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2613,Z4748⟩,⟨⟨(R u28 Z566 28),(R (R Z5452 u100 100) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1824,Z7829,Z1824,Z1824⟩,(R u62 (R u54 Z2789 54) 62),Z4885⟩,⟨⟨(R u1 Z814 1),(R (R Z5705 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2070,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5071 u124 124)⟩,⟨⟨(R Z1123 u94 94),(R Z5850 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2289 u100 100) u124 124),Z3756,Z5205⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5374,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7437,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2663,Z4785⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z5490,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1842,(R Z2872 u127 127),(R Z4935 u124 124)⟩,⟨⟨Z917,Z5747,Z917,Z917⟩,(R u121 Z2121 121),Z3386,Z5091⟩,⟨⟨(R u71 Z1167 71),Z6759,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2401,Z3805,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨Z456,Z5392,Z456,Z456⟩,⟨Z1590,Z7603,Z1590,Z1590⟩,Z2679,Z4804⟩,⟨⟨(R u7 Z710 7),Z5548,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1954,(R u128 Z2921 128),(R Z4992 u100 100)⟩,⟨⟨(R u28 Z990 28),(R Z5777 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,Z2224,Z3545,Z5142⟩,⟨⟨(R Z1229 u96 96),Z6849,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2450 u127 127),Z3859,Z5288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5300,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u57 Z1248 57),Z6858,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2475 u46 46) u64 64),Z3864⟩,⟨⟨(R u66 Z480 66),Z5398,(R u66 Z480 66),(R u66 Z480 66)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7703,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2684,(R Z4811 u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z5570 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1976 u110 110) u118 118),(R u57 Z2940 57),(R Z5010 u124 124)⟩,⟨⟨Z1008,(R Z5784 u124 124),Z1008,Z1008⟩,Z2240,Z3591,Z5150⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5324,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1341,Z6988,Z1341,Z1341⟩,Z2560,Z4299⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z5425,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨(R (R Z1759 u97 97) u100 100),Z7792,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R (R Z2766 u118 118) u125 125),Z4861⟩,⟨⟨Z788,(R (R Z5685 u100 100) u124 124),Z788,Z788⟩,Z2035,(R u63 (R u57 Z3029 57) 63),Z5051⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z5826 u124 124),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2256,Z3713,Z5193⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z5361 u100 100) u124 124),(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7193,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2634,(R Z4756 u100 100)⟩,⟨⟨(R Z595 u92 92),Z5461,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1829,Z7849,Z1829,Z1829⟩,(R u63 Z2827 63),(R Z4896 u124 124)⟩,⟨⟨Z901,(R Z5715 u124 124),Z901,Z901⟩,(R Z2079 u100 100),Z3323,Z5078⟩,⟨⟨(R u7 Z1132 7),(R Z5860 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2295,Z3762,Z5215⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5379,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7483,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2668,Z4791⟩,⟨⟨Z657,(R Z5497 u124 124),Z657,Z657⟩,Z1900,Z2878,Z4946⟩,⟨⟨(R (R Z964 u67 67) u81 81),Z5757,(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,(R (R Z2162 u46 46) u58 58),Z3452,Z5096⟩,⟨⟨(R u71 Z1175 71),Z6786,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u63 Z2411 63),Z3825,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z5308 u124 124),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u121 Z1268 121),Z6865,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u128 Z2488 128),Z3880⟩,⟨⟨(R u66 Z484 66),Z5403,(R u66 Z484 66),(R u66 Z484 66)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7727,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2696,(R Z4840 u100 100)⟩,⟨⟨(R u71 Z746 71),(R Z5582 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1996 7),(R (R (R u57 Z2948 57) u58 58) u61 61),Z5018⟩,⟨⟨(R Z1018 u92 92),Z5796,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2244,Z3613,Z5158⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5333,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1388 u92 92),Z7045,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u54 Z2579 54),Z4736⟩,⟨⟨Z551,(R Z5445 u100 100),Z551,Z551⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z7808,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,(R u62 (R u54 Z2774 54) 62),(R Z4866 u124 124)⟩,⟨⟨Z799,(R Z5694 u100 100),Z799,Z799⟩,Z2043,(R u121 Z3058 121),Z5058⟩,⟨⟨Z1077,Z5838,Z1077,Z1077⟩,Z2260,Z3719,Z5198⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5366,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7267,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2643,(R Z4766 u124 124)⟩,⟨⟨Z599,Z5469,Z599,Z599⟩,Z1833,Z2848,Z4905⟩,⟨⟨Z905,Z5726,Z905,Z905⟩,(R u57 Z2086 57),Z3351,Z5082⟩,⟨⟨(R u7 Z1146 7),Z6717,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2334,Z3780,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z5384,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1553,Z7487,Z1553,Z1553⟩,Z2672,Z4795⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5504 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,(R (R Z1920 u69 69) u97 97),(R Z2903 u64 64),Z4952⟩,⟨⟨Z973,(R Z5766 u124 124),Z973,Z973⟩,(R (R Z2187 u110 110) u122 122),Z3458,Z5108⟩,⟨⟨Z1209,Z6794,Z1209,Z1209⟩,Z2428,Z3835,Z5273⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5316,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u28 Z1291 28),Z6878,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R Z2502 u110 110),Z3884⟩,⟨⟨Z493,Z5408,Z493,Z493⟩,⟨Z1723,Z7772,Z1723,Z1723⟩,(R (R Z2716 u100 100) u124 124),(R Z4846 u100 100)⟩,⟨⟨Z758,(R Z5665 u100 100),Z758,Z758⟩,(R u71 Z2013 71),(R u121 Z2961 121),(R Z5034 u124 124)⟩,⟨⟨(R Z1022 u92 92),(R Z5805 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2248,Z3653,Z5178⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z5352 u100 100),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1392 u92 92),Z7081,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R Z2610 u122 122),Z4743⟩,⟨⟨(R u28 Z560 28),(R Z5449 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1820,Z7825,Z1820,Z1820⟩,(R u62 (R u54 Z2783 54) 62),Z4876⟩,⟨⟨(R Z808 u96 96),(R (R Z5700 u100 100) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,Z2049,(R (R Z3092 u58 58) u64 64),Z5067⟩,⟨⟨Z1103,(R Z5845 u124 124),Z1103,Z1103⟩,Z2272,Z3737,Z5202⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5370,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1459,Z7392,Z1459,Z1459⟩,Z2660,Z4780⟩,⟨⟨Z635,Z5482,Z635,Z635⟩,Z1837,Z2858,Z4926⟩,⟨⟨(R u66 Z909 66),Z5740,(R u66 Z909 66),(R u66 Z909 66)⟩,(R u57 Z2095 57),Z3375,(R Z5086 u124 124)⟩,⟨⟨(R u71 Z1161 71),Z6755,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2344 u110 110) u125 125),Z3787,(R Z5251 u100 100)⟩⟩,⟨⟨⟨Z440,(R Z5388 u124 124),Z440,Z440⟩,⟨(R u63 (R u32 Z1562 32) 63),Z7551,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,Z2676,(R Z4801 u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5539,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u54 Z1936 54),(R u128 Z2912 128),(R Z4964 u124 124)⟩,⟨⟨(R u28 Z979 28),Z5774,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2212,Z3503,(R Z5133 u100 100)⟩,⟨⟨Z1221,Z6818,Z1221,Z1221⟩,Z2438,Z3841,Z5282⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6937,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u121 Z2535 121),Z4253⟩,⟨⟨Z525,(R Z5413 u124 124),Z525,Z525⟩,⟨Z1755,Z7780,Z1755,Z1755⟩,(R Z2745 u61 61),Z4856⟩,⟨⟨(R u32 Z777 32),(R Z5673 u100 100),(R u32 Z777 32),(R u32 Z777 32)⟩,(R u71 Z2021 71),(R u63 (R u57 Z3019 57) 63),Z5043⟩,⟨⟨Z1051,Z5817,Z1051,Z1051⟩,Z2252,Z3707,(R Z5185 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z5357 u100 100),Z287,Z287⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7155,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2619,(R Z4749 u124 124)⟩,⟨⟨Z579,Z5454,Z579,Z579⟩,⟨Z1825,Z7831,Z1825,Z1825⟩,(R u62 (R u54 Z2790 54) 62),(R Z4887 u124 124)⟩,⟨⟨(R u1 Z823 1),Z5708,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2071,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5073⟩,⟨⟨(R (R Z1124 u94 94) u118 118),Z5854,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R Z2290 u100 100),Z3757,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5375,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7457,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2664,(R Z4787 u100 100)⟩,⟨⟨(R (R Z650 u69 69) u73 73),(R Z5492 u124 124),(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,Z1871,(R Z2873 u127 127),Z4937⟩,⟨⟨Z938,(R Z5748 u124 124),Z938,Z938⟩,Z2145,Z3390,Z5092⟩,⟨⟨(R u71 Z1169 71),Z6760,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2402,Z3806,Z5258⟩⟩,⟨⟨⟨Z459,Z5393,Z459,Z459⟩,⟨Z1591,Z7627,Z1591,Z1591⟩,Z2680,Z4806⟩,⟨⟨(R u7 Z713 7),(R Z5549 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1957,(R u128 Z2922 128),(R Z4993 u100 100)⟩,⟨⟨Z997,Z5779,Z997,Z997⟩,Z2236,Z3546,Z5144⟩,⟨⟨(R Z1232 u96 96),Z6851,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2451 u127 127),Z3860,(R Z5290 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21757 ok21757)
