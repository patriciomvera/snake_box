import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s41190 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293515) (lf 7453178234893030866952) (lf 90117)) (node (lf 10847144912192639614982) (lf 7527136358968959959068) (lf 8781623070961850581072) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 918833285130944564) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 8265096220299510841420) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 94568470126724) (lf 3187075) (lf 8781325796003048243212) (lf 94568470126724)) (node (lf 97318390292645) (lf 7822230227550390878248) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 7527136373262611120182) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 1080989262411497562) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84023517546408279781031942) (lf 954863182198259723) (lf 8560145016600784257046) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 954855488435683368) (lf 1482805) (lf 1482805)) (node (lf 9076770979996205891734) (lf 7822284280641524072506) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2015448) (lf 1130514567077117972) (lf 2015448) (lf 2015448))) (node (node (lf 1318945) (lf 1035951066443415563) (lf 7305793449980110340134) (lf 1318945)) (node (lf 1581121) (lf 963864884029227052) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 8855392024062220468288) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309861) (lf 1130534359494672422) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3473755) (lf 7674593206973476683784) (lf 1335443)) (node (lf 7046766631) (lf 8265060165114212745244) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874249) (lf 7896161325630509187124) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 8855446073854818779212) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473613) (lf 85767946993675) (lf 7305676342096147333132) (lf 3288473613)) (node (lf 1958065) (lf 8264961092519480180776) (lf 1958065) (lf 1958065)) (node (lf 101553901283135817486237712) (lf 1035927976699035702) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 1053965466563592288) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87970997764232) (lf 918839882200645643) (lf 7969849208440028119066) (lf 87970997764232)) (node (lf 34638307581975) (lf 8855446054063609479208) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 918836584605384762) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 1130525562327777302) (lf 3219847) (lf 3219847))) (node (node (lf 2885984291) (lf 6715371533333206204444) (lf 7969849217236121141290) (lf 2885984291)) (node (lf 5033746499) (lf 8855392013067104190508) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 8486511185782886891584) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 1130522265537675312) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 7305793433487435923464) (lf 11074084997)) (node (lf 128104447402121) (lf 1035913683048022044) (lf 128104447402121) (lf 128104447402121)) (node (lf 13691871426) (lf 1026919677798596660) (lf 13691871426) (lf 13691871426)) (node (lf 58830516477995) (lf 8855446078252865290324) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 92367432777739) (lf 7969903243938975268876) (lf 10403111059)) (node (lf 62126769446929) (lf 7527136365566029725736) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 8855392018564662329398) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 1130500272620437512) (lf 974947) (lf 974947))) (node (node (lf 85232590957989897410068490) (lf 6040387595) (lf 7010510435711887654948) (lf 85232590957989897410068490)) (node (lf 171527438237736) (lf 7896017206044386557996) (lf 171527438237736) (lf 171527438237736)) (node (lf 696397) (lf 102263037837370) (lf 696397) (lf 696397)) (node (lf 3326217) (lf 1130534358689366042) (lf 3326217) (lf 3326217))) (node (node (lf 55528894308389) (lf 774704906270769180) (lf 7969930285327948841008) (lf 55528894308389)) (node (lf 55531042054213) (lf 1008900882987483180) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 963886874261880904) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227961) (lf 1130525565414785092) (lf 3227961) (lf 3227961)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 5682263784414951669772) (lf 79791760605864921497911300)) (node (lf 10994736881380117200906) (lf 6641602578033813061672) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323595) (lf 8855491096656953032756) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726117) (lf 8412724221582542372950) (lf 15906726117) (lf 15906726117))) (node (node (lf 117110136283283) (lf 98960878764039) (lf 8191327227616722354196) (lf 117110136283283)) (node (lf 1080969475564863656) (lf 1035920280117641256) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 52232775721031) (lf 8486511180285328752694) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 1130496974353940492) (lf 2023543) (lf 2023543))) (node (node (lf 88521223348365) (lf 1053958868151468043) (lf 7969885242734605287460) (lf 88521223348365)) (node (lf 35738356244535) (lf 7084387488397454164012) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 1008911876090298432) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 1130500274499485732) (lf 3227927) (lf 3227927))) (node (node (lf 99517413499013) (lf 819740900128636956) (lf 8560181070686570725444) (lf 99517413499013)) (node (lf 56630151028807) (lf 819754096684089396) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118569510) (lf 128649974726728) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3547567) (lf 1130534362850115672) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286727) (lf 3211601) (lf 6125057697579801018376) (lf 286727)) (node (lf 15503515811) (lf 8486367050803601473564) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453641) (lf 1008905279020531764) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 954875279644983372) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828892453707908) (lf 3383707) (lf 8781343810401557757964) (lf 918828892453707908)) (node (lf 130303739125925) (lf 8412526037910170271784) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 8265006136212335362102) (lf 7449731147) (lf 7449731147)) (node (lf 13503584177088541573198) (lf 126452293746778) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 118209782145171) (lf 1080963973643681803) (lf 7969885235038023893014) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 8634040089182418419752) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 8412580091001303466042) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 1130488178931875862) (lf 2056379) (lf 2056379))) (node (node (lf 10625756950164884652048) (lf 1035953265466703883) (lf 7969885243834116915238) (lf 10625756950164884652048)) (node (lf 4362477601) (lf 1080958476085690412) (lf 4362477601) (lf 4362477601)) (node (lf 123709958062288) (lf 8412679173491640680512) (lf 123709958062288) (lf 123709958062288)) (node (lf 3260711) (lf 1130512369530224682) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3318163) (lf 7305676339897124077576) (lf 1089541)) (node (lf 57727649128485) (lf 918820094346887196) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 8486457135990288580660) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404901) (lf 8486466160781729382484) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5435957257) (lf 1080949679992307723) (lf 8781415867995595816972) (lf 5435957257)) (node (lf 1564839) (lf 8855256902879259574312) (lf 1564839) (lf 1564839)) (node (lf 15034097868) (lf 7822338321638029361206) (lf 15034097868) (lf 15034097868)) (node (lf 1657386792259289136) (lf 8855491124144743727206) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 118757994446984) (lf 105559156588555) (lf 7969741125347505913888) (lf 118757994446984)) (node (lf 100617327796375) (lf 1026913082473742376) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087579) (lf 8265096210403906191418) (lf 6376087579) (lf 6376087579)) (node (lf 3293443) (lf 1130493676758532122) (lf 3293443) (lf 3293443))) (node (node (lf 12013838499) (lf 756690505345335324) (lf 7969876238833885413418) (lf 12013838499)) (node (lf 14161584323) (lf 8486466138791496826924) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 1026926276613275712) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 1130511271360757822) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 8781532959386884407304) (lf 13221601413)) (node (lf 128104984289417) (lf 8412724189696705167388) (lf 128104984289417) (lf 128104984289417)) (node (lf 15705137346) (lf 98964502954036) (lf 15705137346) (lf 15705137346)) (node (lf 1630361895557480490) (lf 1026937271729553492) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14161240211) (lf 837764092583575563) (lf 8781650055176219508748) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 8265006128515753967656) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704818709) (lf 8412679167994082541622) (lf 5704818709) (lf 5704818709)) (node (lf 1666396739890462770) (lf 1130514566271811592) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12483526811) (lf 954875276826345483) (lf 7969741127546529169444) (lf 12483526811)) (node (lf 34638576050203) (lf 810742499382820908) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1008908579568877626) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293453) (lf 1130500274231050272) (lf 3293453) (lf 3293453))) (node (node (lf 88255274378863047984037892) (lf 810733700873879580) (lf 7674728344649111994430) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 8855473077860397006892) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062975421309026468) (lf 1035944469373550664) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440955) (lf 1130522267014070342) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 3408241) (lf 6272559594774731063308) (lf 106507)) (node (lf 129205167022243) (lf 7822194198753371848744) (lf 129205167022243) (lf 129205167022243)) (node (lf 130305886871693) (lf 837769591081353270) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177933) (lf 8855464093750886432854) (lf 16175177933) (lf 16175177933))) (node (node (lf 12147925125) (lf 98962086723595) (lf 7010501420816051503126) (lf 12147925125)) (node (lf 3557187619) (lf 7822338313941447966760) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038939215151174) (lf 8486529194683838267446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 1130514566540247052) (lf 7986798679) (lf 7986798679))) (node (node (lf 87971467526284) (lf 1026938369496236043) (lf 8560289139485441769508) (lf 87971467526284)) (node (lf 69823350956063) (lf 837764094731173932) (lf 69823350956063) (lf 69823350956063)) (node (lf 15034212566) (lf 105561572573248) (lf 15034212566) (lf 15034212566)) (node (lf 3195163) (lf 1130525563267301412) (lf 3195163) (lf 3195163))) (node (node (lf 6641602578041397330052) (lf 8633895967397272535068) (lf 8191327254005001420868) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 8264979113515059462196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 1053965465221333064) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293509) (lf 5460866824533992112136) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 7969732104954111623176) (lf 548875)) (node (lf 26940786663461) (lf 954848888547246108) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852101) (lf 1080962874132201524) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498665) (lf 1026932871938129996) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 647185) (lf 3506559) (lf 6272640659568023879692) (lf 647185)) (node (lf 792728653582860428) (lf 810740300359565352) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 8855301946572114755638) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 8486529217773582450784) (lf 16175194347) (lf 16175194347))) (node (node (lf 14563860629) (lf 102259413696523) (lf 7010528444612839030810) (lf 14563860629)) (node (lf 99517749035156) (lf 1026913080728829992) (lf 99517749035156) (lf 99517749035156)) (node (lf 1549291054346977352) (lf 864793391492759610) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 69826438225983) (lf 1130496975025029142) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10625756967207516209168) (lf 1053968763756265483) (lf 8560262118987189125158) (lf 10625756967207516209168)) (node (lf 12953567408) (lf 8265060173910305767468) (lf 12953567408) (lf 12953567408)) (node (lf 123709555343520) (lf 963875881829974080) (lf 123709555343520) (lf 123709555343520)) (node (lf 3195179) (lf 1130525563669954602) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 7969786148149640167432) (lf 4630585349)) (node (lf 7046832169) (lf 8486457122796149047324) (lf 7046832169) (lf 7046832169)) (node (lf 58829979639883) (lf 963869282344288308) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257833) (lf 1026937269984641108) (lf 15638257833) (lf 15638257833))) (node (node (lf 1204243) (lf 864783491727163403) (lf 7453340366678639755276) (lf 1204243)) (node (lf 1450033) (lf 7822257249148155150376) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 8855355989767643299894) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 1130480481410842632) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 32437539397651) (lf 1053947873035026439) (lf 8781415878990712094752) (lf 32437539397651)) (node (lf 1107989974220161174) (lf 8855491090059883266088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765570287405265141786) (lf 954865384040333370) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3482023) (lf 1130507970409906202) (lf 3482023) (lf 3482023))) (node (node (lf 15235080355) (lf 756690507761254428) (lf 7453340386469849055280) (lf 15235080355)) (node (lf 15235342531) (lf 1026915279752085548) (lf 15235342531) (lf 15235342531)) (node (lf 1603338648727339044) (lf 8855491103254022799424) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3375413) (lf 1130522266477199422) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3359083) (lf 8781541966586139164680) (lf 73735)) (node (lf 1044931881915957384) (lf 1008892086894460956) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388921869) (lf 8855446060660679245876) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 8855491114249139077204) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10182836931262867980292) (lf 94564040146951) (lf 7969741118750436147220) (lf 10182836931262867980292)) (node (lf 16174686381) (lf 8855301938875533361192) (lf 16174686381) (lf 16174686381)) (node (lf 118761551708356) (lf 963870384271835190) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023603) (lf 1130531058946473992) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 1026932871938015243) (lf 7674638258362913259556) (lf 18143888236565)) (node (lf 1414164371814563866) (lf 7896026213243641315372) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701903) (lf 1035930177333149754) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260687) (lf 1130514567882424352) (lf 3260687) (lf 3260687))) (node (node (lf 99517413499043) (lf 8855247889082935050268) (lf 7969885257028256448574) (lf 99517413499043)) (node (lf 117111747289221) (lf 1080958477025542188) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 117653784674376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211583) (lf 1130517869235929162) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1155085) (lf 3506545) (lf 7305577262904345001996) (lf 1155085)) (node (lf 26941055131661) (lf 8486276985408123666472) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 837769592289312822) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 1080981566769725526) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136348821) (lf 1053941275965161483) (lf 8560036930209727168534) (lf 117110136348821)) (node (lf 12282405043) (lf 8633995053186144632872) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 8634112154473037873206) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023639) (lf 1130534357749841932) (lf 2023639) (lf 2023639))) (node (node (lf 6375612447) (lf 123151745499147) (lf 7969786164642314584102) (lf 6375612447)) (node (lf 69823216672799) (lf 864785691287486508) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843297) (lf 8265060184905422045248) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 1130507971215212582) (lf 3522847) (lf 3522847))) (node (node (lf 8412526040113556504708) (lf 837755297430192156) (lf 8560226107782356140102) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 7896071253637961613364) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805324288167) (lf 125352782102600) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 7305577260705321746440) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 6494001586253917896712) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1035913683047874588) (lf 3288670247) (lf 3288670247)) (node (lf 48933166948361) (lf 918833286070501428) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454227529) (lf 112158642487372) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 647199) (lf 819740897712504843) (lf 8191102043237306908684) (lf 647199)) (node (lf 1062946280693858444) (lf 7527091329569755938856) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 963870381587365942) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 8634112177562782056544) (lf 1974385) (lf 1974385))) (node (node (lf 10805747849) (lf 102260621656075) (lf 7969759136447480545306) (lf 10805747849)) (node (lf 4228309031) (lf 92367433187368) (lf 4228309031) (lf 4228309031)) (node (lf 15101272279) (lf 1008908577555415098) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884026638398) (lf 1130512368188047382) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15101075617) (lf 1080992560946429963) (lf 7231979454286396899370) (lf 15101075617)) (node (lf 1597507) (lf 954857685043019820) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 1053947873035239488) (lf 15504023779) (lf 15504023779)) (node (lf 3326251) (lf 1130511270421233712) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 7674701293364533772296) (lf 2483200005)) (node (lf 92919941079177) (lf 8634040082585348653084) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291233317385855918090) (lf 8634040095779488186420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175145129) (lf 116556688998484) (lf 16175145129) (lf 16175145129))) (node (node (lf 3422773267) (lf 1053934678895296519) (lf 7453376395475658784780) (lf 3422773267)) (node (lf 62126769446957) (lf 8633913988392851816488) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 8265096208204882935862) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 1130491476527284232) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85231410240267290920763402) (lf 112155286896651) (lf 7969849211738563002400) (lf 85231410240267290920763402)) (node (lf 3691421737) (lf 6862999537914772619308) (lf 3691421737) (lf 3691421737)) (node (lf 745501) (lf 1008908577555562554) (lf 745501) (lf 745501)) (node (lf 3211529) (lf 1130517866014703642) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 8264916049926136627228) (lf 7969876242132420296752) (lf 1351717)) (node (lf 1613893) (lf 94566456442924) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 963882476215304264) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522869) (lf 1130512371275055172) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3539307) (lf 8560262102494514708488) (lf 1122313)) (node (lf 58827831861283) (lf 1035913684658733084) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436448837) (lf 1026919679543509044) (lf 5436448837) (lf 5436448837)) (node (lf 9224444023324234301610) (lf 1026938369496268886) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925139) (lf 94566456066055) (lf 7305793440084505690132) (lf 12147925139)) (node (lf 106114751766697) (lf 963862685005971496) (lf 106114751766697) (lf 106114751766697)) (node (lf 118761551593620) (lf 1053942375477100598) (lf 118761551593620) (lf 118761551593620)) (node (lf 1859795) (lf 1130488178260787212) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 112158642372619) (lf 7969849213937586257956) (lf 18143888187405)) (node (lf 1126004372998078618) (lf 8486322023603420708908) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451407) (lf 918839882200711232) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 1130531060557086752) (lf 3195157) (lf 3195157))) (node (node (lf 125905692598437) (lf 819740898920677404) (lf 8781623061066245931070) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 8264961099116549947444) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 1053959967663112264) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326271) (lf 1130534361910591562) (lf 3326271) (lf 3326271)))) (node (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 8191020978444014092300) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 6715425583125804515368) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062962225558880396) (lf 8633913996089433210934) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 69826572574827) (lf 1080987063388209242) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10256632915856606773254) (lf 837769590141796363) (lf 8560081966206000955414) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 8265096200508301541416) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 1053942376819408950) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 1130494775867523092) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228112407) (lf 128649974726667) (lf 7969849215037097885734) (lf 4228112407)) (node (lf 11732696719070832541726) (lf 8486367059599694495788) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 53332689952801) (lf 8265096213702441074752) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 1130517866820010022) (lf 3277089) (lf 3277089))) (node (node (lf 10846928731713944436742) (lf 8633913981795782049820) (lf 8781623065464292442182) (lf 10846928731713944436742)) (node (lf 15436792007) (lf 8486367063997741006900) (lf 15436792007) (lf 15436792007)) (node (lf 135805726941383) (lf 1080992560946430024) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 7674521149379438624776) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 7969687068957837836296) (lf 155653)) (node (lf 12282306727) (lf 7822284264148849655836) (lf 8781650092559614853200) (lf 12282306727)) (node (lf 40136939708425) (lf 954862082686779444) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 8412670172889455689804) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112160656171140) (lf 3219847) (lf 6272586616372495335436) (lf 112160656171140)) (node (lf 97318390292621) (lf 7896017203845363302440) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 7822284278442500816950) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 125352782102618) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12282159251) (lf 100061598367755) (lf 8781505945485701529622) (lf 12282159251)) (node (lf 3557187621) (lf 8265105207707556298792) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061472918) (lf 7896071256936496496698) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16510681304) (lf 1130517865612050452) (lf 16510681304) (lf 16510681304))) (node (node (lf 53328528793629) (lf 1053965465221333003) (lf 7674728331454972461094) (lf 53328528793629)) (node (lf 4362592305) (lf 94564040376364) (lf 4362592305) (lf 4362592305)) (node (lf 123710025179297) (lf 954868682575216704) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162407) (lf 1130500274902138922) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3539291) (lf 7969741112153366380552) (lf 1597587)) (node (lf 57727112241161) (lf 8412634117704157593628) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745161) (lf 954862083089530932) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 1008918475173527628) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435957261) (lf 1008892084880637963) (lf 7453250294686092181516) (lf 5435957261)) (node (lf 1400999) (lf 8412535045109425029160) (lf 1400999) (lf 1400999)) (node (lf 101553901350691461298454544) (lf 1053942375476953142) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662138960) (lf 1080987064327864416) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 972865490509791368) (lf 954868679756480523) (lf 7453367395972985421850) (lf 972865490509791368)) (node (lf 65425170161703) (lf 1008898683964227624) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777877) (lf 8633995063081749282874) (lf 1777877) (lf 1777877)) (node (lf 3252619) (lf 1130531059885998102) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 7084306414808068325404) (lf 8191210146121038413866) (lf 2886000675)) (node (lf 6644359235) (lf 954857687458938924) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 8855446067257749012544) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 1130525564072607792) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 7674728314962298044424) (lf 13221568645)) (node (lf 97318121808009) (lf 1053928081825939484) (lf 97318121808009) (lf 97318121808009)) (node (lf 128656552321218) (lf 1035926877187555380) (lf 128656552321218) (lf 128656552321218)) (node (lf 1630363545429098570) (lf 1008922873220038740) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013723795) (lf 810742494416699403) (lf 8191264172823892541452) (lf 12013723795)) (node (lf 11215908654132547092496) (lf 7822284270745919422504) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 954863185017077814) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 1130507969201946632) (lf 974931) (lf 974931))) (node (node (lf 102814874558611) (lf 123151745351687) (lf 7231871364596804927524) (lf 102814874558611)) (node (lf 171528109342760) (lf 810742496966901804) (lf 171528109342760) (lf 171528109342760)) (node (lf 696349) (lf 8412724206189379584058) (lf 696349) (lf 696349)) (node (lf 3178765) (lf 1130493677161185312) (lf 3178765) (lf 3178765))) (node (node (lf 55528894341157) (lf 6715425576528734748700) (lf 8781623053369664536624) (lf 55528894341157)) (node (lf 55531042086981) (lf 8634103141776224976940) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040516) (lf 116554273030216) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3277113) (lf 1130534361507938372) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740205152082650513412) (lf 3309935) (lf 5903624713299868942348) (lf 9740205152082650513412)) (node (lf 129204227498147) (lf 6715389554328785485864) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082829) (lf 1053941277307781172) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726093) (lf 8634085150467459645526) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537312389) (lf 98960878764043) (lf 8781695095570539806740) (lf 10537312389)) (node (lf 1466419) (lf 1053934678895558696) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 8634085132875273601078) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800679) (lf 1130500272888872972) (lf 8523800679) (lf 8523800679))) (node (node (lf 87971467575444) (lf 1080980466318344203) (lf 8191246171619522560036) (lf 87971467575444)) (node (lf 35738356244511) (lf 837764093523214380) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658228184424395685918) (lf 1026926274868215872) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277079) (lf 1130507971080994852) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 8264961085922410414108) (lf 8781541999571487998020) (lf 125906229502117)) (node (lf 56630687899719) (lf 7084387492795500675124) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563297027211302) (lf 8456454216) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 1130531064717836382) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548871) (lf 3244369) (lf 6493992579054663139336) (lf 548871)) (node (lf 15503646887) (lf 8633941003393546321948) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745223) (lf 1026919677798449204) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 963882476483821644) (lf 1908841) (lf 1908841))) (node (node (lf 139275) (lf 3408255) (lf 7453205258689818394636) (lf 139275)) (node (lf 130303739125901) (lf 8486313014205142695976) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 8412580088802280210486) (lf 6375989319) (lf 6375989319)) (node (lf 13503584177088541540430) (lf 1080992560946430042) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 117659959222418) (lf 100064014286859) (lf 7969930271034297679894) (lf 117659959222418)) (node (lf 99517816152213) (lf 8855401018067335692328) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 8486367067296275890234) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056429) (lf 1130491477466808342) (lf 2056429) (lf 2056429))) (node (node (lf 10625756967207516225564) (lf 1080989262411497483) (lf 8560181054193896308774) (lf 10625756967207516225564)) (node (lf 1441187619047604256) (lf 94566456295468) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709958062240) (lf 8486466149786613104704) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309863) (lf 1130514568553513002) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3342687) (lf 7969759126551875895304) (lf 872488965)) (node (lf 2751766537) (lf 954848888949997596) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 8634031088580233429044) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 8855401042256591503444) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288604689) (lf 85770362912779) (lf 7453277316283856453644) (lf 3288604689)) (node (lf 1958055) (lf 819747499614322728) (lf 1958055) (lf 1958055)) (node (lf 16107839692) (lf 918834385582129206) (lf 16107839692) (lf 16107839692)) (node (lf 132507192074449) (lf 1053968765098475622) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118757994430600) (lf 1008911876090232839) (lf 8560036935707285307424) (lf 118757994430600)) (node (lf 105015642742935) (lf 8634112146776456478760) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107521051) (lf 8412670162993851039802) (lf 6107521051) (lf 6107521051)) (node (lf 3318163) (lf 1130494776270176282) (lf 3318163) (lf 3318163))) (node (node (lf 15235063971) (lf 8264898035527627112476) (lf 7969885246033140170794) (lf 15235063971)) (node (lf 15235326147) (lf 8855401020266358947884) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 8634112159970596012096) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 1130512370872401982) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 7674737322161552801800) (lf 11074183301)) (node (lf 792726454291169416) (lf 8486511165991677591580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1679437) (lf 8412724202890844700724) (lf 1679437) (lf 1679437)) (node (lf 13355938164155175485482) (lf 8634112170965712289876) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7748434236364146507923) (lf 864785690750451719) (lf 7969669061156398088212) (lf 7748434236364146507923)) (node (lf 11216124835161333628944) (lf 8412580081105698816040) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 12544182333624451366932) (lf 8486466144289054965814) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056439) (lf 1130517864806744072) (lf 2056439) (lf 2056439))) (node (node (lf 102265051635858) (lf 963882476215304203) (lf 8191102056431446442020) (lf 102265051635858)) (node (lf 32439015923739) (lf 6863008545114027376684) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 1026922978078392378) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 1130507970812559392) (lf 3162383) (lf 3162383))) (node (node (lf 88255274414891845003001860) (lf 8264952078723155656732) (lf 7969876249829001691198) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 1035922480751755308) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070777794724) (lf 1053958868151468104) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3473723) (lf 1130525565549002822) (lf 3473723) (lf 3473723)))) (node (node (node (lf 221195) (lf 3441009) (lf 6493920523659648335884) (lf 221195)) (node (lf 1053944578930204834) (lf 774711500924616744) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323589) (lf 7527109351664846848054) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175177901) (lf 1026938371241181270) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295408773) (lf 1008905279020367883) (lf 6494001593950499291158) (lf 14295408773)) (node (lf 3959873587) (lf 918826689000734760) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 8634103147273783115830) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 1130517865075179532) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846491) (lf 1035945568885194763) (lf 7010555472807673069606) (lf 2214846491)) (node (lf 34638576148511) (lf 8486340038001930223660) (lf 34638576148511) (lf 34638576148511)) (node (lf 1835231) (lf 7822338327135587500096) (lf 1835231) (lf 1835231)) (node (lf 3244315) (lf 1130534359360454692) (lf 3244315) (lf 3244315))) (node (node (lf 8412526040113757855906) (lf 8855256896282189807644) (lf 8560262135479863541828) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 8633913994989921583156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726957799) (lf 1080987063388209224) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162439) (lf 6272523563778688778248) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286739) (lf 3408215) (lf 8191093033839028895752) (lf 286739)) (node (lf 2751782949) (lf 85767947354140) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874309) (lf 98964502806580) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 1035940071327088716) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 253963) (lf 3539327) (lf 7010510422517748121612) (lf 253963)) (node (lf 1062946280693907620) (lf 6863008542915004121128) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 864791192469504054) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 8634103170363527299168) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805764233) (lf 918836583665713163) (lf 7231889373497756303386) (lf 10805764233)) (node (lf 12148048020) (lf 1035920280117788712) (lf 12148048020) (lf 12148048020)) (node (lf 123709622509781) (lf 954865381221662778) (lf 123709622509781) (lf 123709622509781)) (node (lf 1720444884563640414) (lf 1130500273559961622) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12953329821) (lf 1080990361923141643) (lf 8781623047872106397734) (lf 12953329821)) (node (lf 12953567392) (lf 8633995055385167888428) (lf 12953567392) (lf 12953567392)) (node (lf 6913040483) (lf 1008911876090445888) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 1130531061228175402) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 8560081958509419560968) (lf 1409392645)) (node (lf 57727649128457) (lf 8855392004271011168284) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829979607107) (lf 8265105214304626065460) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175145189) (lf 1035944469373599828) (lf 16175145189) (lf 16175145189))) (node (node (lf 1543675923) (lf 92363808899079) (lf 7969849200743446724620) (lf 1543675923)) (node (lf 35737416605737) (lf 837761895707918376) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704933395) (lf 918834387998048310) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 1130484879457419272) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50029725442067) (lf 1080969471201902599) (lf 7305703374689027883040) (lf 50029725442067)) (node (lf 1107986125593821334) (lf 1053934680238014504) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794715) (lf 963872580879171642) (lf 794715) (lf 794715)) (node (lf 3547567) (lf 1130511268944838682) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 6862963500321660567580) (lf 7674701315354766327856) (lf 12013887651)) (node (lf 14161633475) (lf 1035922479141044268) (lf 14161633475) (lf 14161633475)) (node (lf 13134550210374361710628) (lf 1053947874377547840) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391797) (lf 1130525565012131902) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3391851) (lf 7969930263337716285448) (lf 188423)) (node (lf 1044931881915941000) (lf 1026906485403975708) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5167996997) (lf 1008905281033994292) (lf 5167996997) (lf 5167996997)) (node (lf 129207851638955) (lf 1053958869493825620) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10182981046450943836164) (lf 94564040146955) (lf 8560036929110215540756) (lf 10182981046450943836164)) (node (lf 12953460905) (lf 864783495888109608) (lf 12953460905) (lf 12953460905)) (node (lf 118761551708308) (lf 1008906378532306998) (lf 118761551708308) (lf 118761551708308)) (node (lf 2056419) (lf 1130534357481406472) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 1035940071326973963) (lf 7969786163542802956324) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 819749696221659180) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701855) (lf 8855491099955487916090) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293455) (lf 1130517866417356832) (lf 3293455) (lf 3293455))) (node (node (lf 125905692565667) (lf 810733703289798684) (lf 8781541996272953114686) (lf 125905692565667)) (node (lf 125907840311429) (lf 819754093060210740) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 1008923970718318664) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 1130522267282505802) (lf 3244351) (lf 3244351)))) (node (node (node (lf 24740152582149) (lf 3539313) (lf 7453151215494289850380) (lf 24740152582149)) (node (lf 24741897609229) (lf 8633850937998068514856) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062963875027697860) (lf 8264979114614571089974) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8855504637150434525356) (lf 1026943867054456922) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283269) (lf 1080962874132037643) (lf 8781397859094644441110) (lf 117110136283269)) (node (lf 12550840499) (lf 8855355982071061905448) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 8855473083357955145782) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023607) (lf 1130485979774369812) (lf 2023607) (lf 2023607))) (node (node (lf 2080595991) (lf 125351037190155) (lf 8191147093527231856678) (lf 2080595991)) (node (lf 11732417495893935570974) (lf 7822284272944942678060) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510338129) (lf 918839885556187200) (lf 6510338129) (lf 6510338129)) (node (lf 3178785) (lf 1130511269750145062) (lf 3178785) (lf 3178785))) (node (node (lf 8412526040113757855876) (lf 7527109337371195686940) (lf 8781587036667273412678) (lf 8412526040113757855876)) (node (lf 14362927298) (lf 864790090541957172) (lf 14362927298) (lf 14362927298)) (node (lf 128108608413863) (lf 1053968763756265544) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 6124994647185017716744) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 7010510420318724866056) (lf 1204357)) (node (lf 26940786663433) (lf 1080949679992668188) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 8265060178308352278580) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227497) (lf 8412724216084984234060) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9961593097067841011718) (lf 864776894657298443) (lf 8560036924712169029644) (lf 9961593097067841011718)) (node (lf 1450155) (lf 7822239234749645635624) (lf 1450155) (lf 1450155)) (node (lf 62128917192777) (lf 100061598515254) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 8855473106447699329120) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563942549) (lf 1080966172666970123) (lf 8191120065332397817882) (lf 14563942549)) (node (lf 4228309015) (lf 8412724196293774934056) (lf 4228309015) (lf 4228309015)) (node (lf 15101272279) (lf 1035930175722291258) (lf 15101272279) (lf 15101272279)) (node (lf 3162371) (lf 1130514567211335702) (lf 3162371) (lf 3162371))) (node (node (lf 123158188531868) (lf 128651317035019) (lf 7305766430581369323562) (lf 123158188531868)) (node (lf 4765294659) (lf 8265096202707324796972) (lf 4765294659) (lf 4765294659)) (node (lf 15772459235) (lf 1080969471202115648) (lf 15772459235) (lf 15772459235)) (node (lf 3375405) (lf 1130512369932877872) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 7969849198544423469064) (lf 4630814725)) (node (lf 128104447402149) (lf 963856090620674076) (lf 128104447402149) (lf 128104447402149)) (node (lf 99740291233317385788735498) (lf 8855401024664405458996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 8412724220483030745172) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5570256915) (lf 1080956277062172679) (lf 8191246158425383026700) (lf 5570256915)) (node (lf 62125695672337) (lf 8855274917277769089064) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 8412670160794827784246) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919390896) (lf 1130493675550572552) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590831888008332066826) (lf 116553870278667) (lf 7969885240535582031904) (lf 85232590831888008332066826)) (node (lf 4362526761) (lf 7084360466799689891884) (lf 4362526761) (lf 4362526761)) (node (lf 794709) (lf 1035930175722438714) (lf 794709) (lf 794709)) (node (lf 3227913) (lf 1130522264061280282) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 8486276978811053899804) (lf 7969885249331675054128) (lf 55528894275619)) (node (lf 55531042021443) (lf 8412724198492798189612) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307766132933) (lf 112156226453576) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 1130514570298343492) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 3162479) (lf 8781623031379431981064) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 8855491083462813499420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388872717) (lf 8634112153373526245428) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 1053959967663145046) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14295408787) (lf 94566456066059) (lf 7969876226739257507860) (lf 14295408787)) (node (lf 132503030833321) (lf 92365017120808) (lf 132503030833321) (lf 132503030833321)) (node (lf 1761367) (lf 1080963973643976758) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 1130491476795719692) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 116554273030155) (lf 7305793448880598712356) (lf 88521223397525)) (node (lf 1126002723126591642) (lf 8633895976193365557292) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451359) (lf 954868679756546112) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227925) (lf 1130534359092019232) (lf 3227925) (lf 3227925))) (node (node (lf 99517145063557) (lf 7527091322972686172188) (lf 8781650082664010203198) (lf 99517145063557)) (node (lf 1026937276495052932) (lf 8412535051706494795828) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118798918) (lf 1080981565829988424) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3350935) (lf 1130525566220091472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 8559955859918876213260) (lf 81000834017446539126980612)) (node (lf 1351106279510458380) (lf 7084360464600666636328) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062963875027648652) (lf 8855274924974350483510) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856929871) (lf 123153758814298) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10256777031044682629126) (lf 864791188308672523) (lf 8781442895090918227990) (lf 10256777031044682629126)) (node (lf 12282388643) (lf 8412670153098246389800) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 1080963974583681078) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798361) (lf 1130496974890811412) (lf 16577798361) (lf 16577798361))) (node (node (lf 6375596055) (lf 131948912263179) (lf 8191210143922015158310) (lf 6375596055)) (node (lf 106115691405495) (lf 8633941012189639344172) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510223393) (lf 8412670166292385923136) (lf 6510223393) (lf 6510223393)) (node (lf 3293473) (lf 1130522264866586662) (lf 3293473) (lf 3293473))) (node (node (lf 10847144904496058220550) (lf 8855274910680699322396) (lf 8781695123058330501190) (lf 10847144904496058220550)) (node (lf 126458200121538) (lf 8633941016587685855284) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407143297191) (lf 128651317035080) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 7969669054559328321544) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3375437) (lf 7305631303900850290696) (lf 286725)) (node (lf 15503532199) (lf 864776896402423836) (lf 15503532199) (lf 15503532199)) (node (lf 48933703852103) (lf 963869282075738164) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076843046387410583718) (lf 8486457149184428113996) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112161729912964) (lf 3416479) (lf 7010456379322219577356) (lf 112161729912964)) (node (lf 130304007577771) (lf 810740297943646248) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 7896071254737473241142) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 1053968763756265562) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14429642899) (lf 1008906378532012043) (lf 7305793441184017317910) (lf 14429642899)) (node (lf 3557187605) (lf 8412679160297501147176) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 864793389076840506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1900760) (lf 1130525562193559572) (lf 1900760) (lf 1900760))) (node (node (lf 53330676293661) (lf 1080987063388209163) (lf 7969876236634862157862) (lf 53330676293661)) (node (lf 4362592289) (lf 1008900880974020652) (lf 4362592289) (lf 4362592289)) (node (lf 123710025113761) (lf 963875879414054976) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 1130507971483648042) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3162463) (lf 8191102041038283653128) (lf 1597603)) (node (lf 3288670245) (lf 8486421093999130017820) (lf 3288670245) (lf 3288670245)) (node (lf 99135754527527676485877828) (lf 8265096207105371308084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960348811304) (lf 963886874530332756) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2214731785) (lf 1026906483658555403) (lf 7969759128750899150860) (lf 2214731785)) (node (lf 1564843) (lf 8486322021404397453352) (lf 1564843) (lf 1564843)) (node (lf 132506252353741) (lf 1080963973643829302) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138928) (lf 1053967665586847844) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 118757994446996) (lf 963875879145439239) (lf 7969903251635556663322) (lf 118757994446996)) (node (lf 93696104730988573316399126) (lf 8486529186987256873000) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1843417) (lf 918836587021303866) (lf 1843417) (lf 1843417)) (node (lf 3260675) (lf 1130534358420930582) (lf 3260675) (lf 3260675))) (node (node (lf 11208532131) (lf 756690504137375772) (lf 8781505956480817807402) (lf 11208532131)) (node (lf 13356277955) (lf 963864884297777196) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1008911878103760960) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 1130531061630828592) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000375941) (lf 3506535) (lf 7969876220142187741192) (lf 10000375941)) (node (lf 128104984289445) (lf 1080949679992815644) (lf 128104984289445) (lf 128104984289445)) (node (lf 15705145547) (lf 1053941275965472820) (lf 15705145547) (lf 15705145547)) (node (lf 1630363545429098538) (lf 8634103163766457532500) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161207443) (lf 819749693805658123) (lf 8560199054298754662412) (lf 14161207443)) (node (lf 11216124835161333661736) (lf 7896071247040891846696) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5704933445) (lf 963870381855916086) (lf 5704933445) (lf 5704933445)) (node (lf 974899) (lf 1130511267736879112) (lf 974899) (lf 974899))) (node (node (lf 102265051635858) (lf 123151745351691) (lf 7305658340891777351716) (lf 102265051635858)) (node (lf 171528109326376) (lf 8264952087519248678956) (lf 171528109326376) (lf 171528109326376)) (node (lf 630813) (lf 8486511182484352008250) (lf 630813) (lf 630813)) (node (lf 3195149) (lf 1130494776672829472) (lf 3195149) (lf 3195149))) (node (node (lf 55528894275589) (lf 810733699665920028) (lf 8560289146082511536176) (lf 55528894275589)) (node (lf 97926090784102505085681668) (lf 1026915281496997932) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070778040484) (lf 1008922871206674504) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359035) (lf 1130514570432561222) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205152083120300038) (lf 3342703) (lf 6051198665889813790732) (lf 9740205152083120300038)) (node (lf 129205167038635) (lf 7084324435803647606824) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 1080962875072053300) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 8855446079352376918102) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147990677) (lf 918833285130780683) (lf 7010483406417541988374) (lf 12147990677)) (node (lf 3691421747) (lf 1080956277062434856) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 8855446061760190873654) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800663) (lf 1130507969470382092) (lf 8523800663) (lf 8523800663))) (node (node (lf 87971467575436) (lf 117653784674315) (lf 7969930278730879074340) (lf 87971467575436)) (node (lf 69823350956091) (lf 7527109346167288709164) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658223678075989245982) (lf 1035933474257174592) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 1130512369127571492) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565637) (lf 8412535038512355262492) (lf 7969930296323065118788) (lf 125905692565637)) (node (lf 56630687883331) (lf 7896044232040197341236) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 1026943867054456904) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195205) (lf 1130534363252768862) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3293521) (lf 7305649318299359805448) (lf 155659)) (node (lf 1035927981128999074) (lf 8855301932278463594524) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 48933166964745) (lf 1035926877187407924) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243941) (lf 8265105227498765598796) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 139271) (lf 3441023) (lf 7453223273088327909388) (lf 139271)) (node (lf 97318390243469) (lf 8633886966795087544360) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 8486367065097252634678) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538450182222) (lf 128651317035098) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10805764245) (lf 864793387331960839) (lf 7969741122048971030554) (lf 10805764245)) (node (lf 12148162724) (lf 963862687690440744) (lf 12148162724) (lf 12148162724)) (node (lf 53332287348809) (lf 8633941019886220738618) (lf 53332287348809) (lf 53332287348809)) (node (lf 2048236) (lf 1130493676490096662) (lf 2048236) (lf 2048236))) (node (node (lf 87046201075363972919820304) (lf 125352782102539) (lf 7969930279830390702118) (lf 87046201075363972919820304)) (node (lf 106115691323553) (lf 7822338316140471222316) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709957996704) (lf 8634040102376557953088) (lf 123709957996704) (lf 123709957996704)) (node (lf 3326247) (lf 1130517867088445482) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 7231916385199915925512) (lf 1409359877)) (node (lf 7046766629) (lf 8265096193911231774748) (lf 7046766629) (lf 7046766629)) (node (lf 50033081294923) (lf 8855392017465150701620) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145191) (lf 963886876946251860) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436088337) (lf 774711497837576203) (lf 7969786150348663422988) (lf 5436088337)) (node (lf 1958079) (lf 7084387486198430908456) (lf 1958079) (lf 1958079)) (node (lf 16107962577) (lf 8265060179407863906358) (lf 16107962577) (lf 16107962577)) (node (lf 132507192074417) (lf 1080990362862747750) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 1008911876090232843) (lf 8781397864592202580000) (lf 1269787)) (node (lf 135802505322647) (lf 8855473075661373751336) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 8486457139288823463994) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 1130496975293464602) (lf 3350935) (lf 3350935))) (node (node (lf 11476983971) (lf 8633832917002489233436) (lf 7969930282029413957674) (lf 11476983971)) (node (lf 13624729795) (lf 963864886713696300) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 8855473088855513284672) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 1130514569895690302) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 7969885227341442498568) (lf 13221666949)) (node (lf 1044931881915957412) (lf 8634085118581622439964) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 44535388921925) (lf 8486511179185817124916) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407546245323) (lf 8855473099850629562452) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1220629) (lf 918828887084204043) (lf 7453178241490100633620) (lf 1220629)) (node (lf 91882494649641645356941328) (lf 8486367057400671240232) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311307530437) (lf 8634040096878999814198) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 1130522262853320712) (lf 2023651) (lf 2023651))) (node (node (lf 12483518610) (lf 112156226453515) (lf 8560036937906308562980) (lf 12483518610)) (node (lf 1414164371814629418) (lf 7084369473998944649260) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701911) (lf 8634112156672061128762) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 1130511269347491872) (lf 3211535) (lf 3211535))) (node (node (lf 99517145063587) (lf 8486313007608072929308) (lf 8781532989073698357310) (lf 99517145063587)) (node (lf 125908377182403) (lf 8855491092258906521644) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1080980466318344264) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 1130531063107223622) (lf 3522875) (lf 3522875)))) (node (node (node (lf 352267) (lf 3457393) (lf 7010429357724455305228) (lf 352267)) (node (lf 1417261) (lf 8264916056523206393896) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 7822257256844736544822) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1035945570495938646) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295670933) (lf 1026919677798285323) (lf 7969741119849947774998) (lf 14295670933)) (node (lf 3959840803) (lf 8265060171711282511912) (lf 3959840803) (lf 3959840803)) (node (lf 122610110881991) (lf 8855464076158700388406) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 1130525561656688652) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846487) (lf 1080981565829988363) (lf 7231916401692590342182) (lf 2214846487)) (node (lf 69823216705591) (lf 8633913990591875072044) (lf 69823216705591) (lf 69823216705591)) (node (lf 15034212566) (lf 7896125303430559924288) (lf 15034212566) (lf 15034212566)) (node (lf 3277083) (lf 1130496976098770982) (lf 3277083) (lf 3277083))) (node (node (lf 8412490009117514285188) (lf 819740902544556060) (lf 8781623064364780814404) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 864790089333997620) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777095) (lf 123153758814280) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211591) (lf 7453115184498247565320) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548883) (lf 3424599) (lf 8560027915313891016712) (lf 548883)) (node (lf 22542605918217) (lf 1008892084880998428) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 7822338320538517733428) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243881) (lf 1053954470105006156) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647179) (lf 756690501989793803) (lf 7453232280287582666764) (lf 647179)) (node (lf 1062946280693907596) (lf 7084369471799921393704) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 918834384642572342) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943847) (lf 8855464099248444571744) (lf 16040943847) (lf 16040943847))) (node (node (lf 14563942551) (lf 954865381221548043) (lf 7453250302382673575962) (lf 14563942551)) (node (lf 1499191) (lf 1053934678895706152) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 963872580610621498) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884563640382) (lf 1130507970141470742) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15100813469) (lf 126452293746699) (lf 8560289140584953397286) (lf 15100813469)) (node (lf 106115624206496) (lf 918828890439909420) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 1026926274868363328) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 1130534359763107882) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 7231979435594699227144) (lf 2483134469)) (node (lf 7046766601) (lf 954848891365916700) (lf 7046766601) (lf 7046766601)) (node (lf 99739700883462732043010058) (lf 8412679166894570913844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789388457) (lf 1053958868151517268) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1812111379) (lf 92365016858635) (lf 8191210129628363997196) (lf 1812111379)) (node (lf 26941055115281) (lf 8264979106917989695528) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107619411) (lf 7896161326730020814902) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 1130485978969063432) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 105561572507659) (lf 7969786161343779700768) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 1080956278002286632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745557) (lf 8265105217603160948794) (lf 745557) (lf 745557)) (node (lf 3383707) (lf 1130512368456482842) (lf 3383707) (lf 3383707))) (node (node (lf 15235113123) (lf 774704902646890524) (lf 7969849220534656024624) (lf 15235113123)) (node (lf 15235375299) (lf 1053936877918961708) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 1080969472141819968) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424565) (lf 1130531062570352702) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3441003) (lf 8560226073697495678984) (lf 319495)) (node (lf 1400875) (lf 8634112140179386712092) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8486529193584326639668) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498250) (lf 1080980467258097748) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10182981059645083369476) (lf 1008900880973791243) (lf 7969849205141493235732) (lf 10182981059645083369476)) (node (lf 16174686377) (lf 918826688061177896) (lf 16174686377) (lf 16174686377)) (node (lf 972894631594852500) (lf 1026920777310224438) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056403) (lf 1130484879725854732) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 1053954470104891403) (lf 8191147092427720228900) (lf 15944730714125)) (node (lf 105015911276699) (lf 8264961094718503436332) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938767) (lf 1053944575842664506) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 1130522264463933472) (lf 3326223) (lf 3326223))) (node (node (lf 125906229436579) (lf 6863008536317934354460) (lf 7969930293024530235454) (lf 125906229436579)) (node (lf 125908377182341) (lf 7896026217641687826484) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365607) (lf 1026938369496236104) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277119) (lf 1130525565817438282) (lf 3277119) (lf 3277119)))) (node (node (node (lf 42334217805837) (lf 3359091) (lf 7674512144379207122956) (lf 42334217805837)) (node (lf 26941055082509) (lf 8855211866882985787432) (lf 26941055082509) (lf 26941055082509)) (node (lf 936861435992506508) (lf 8412553067204515938358) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1957999) (lf 1035951066443415642) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 98964502642699) (lf 7305703369191469744150) (lf 7822230220957683957892)) (node (lf 12148170915) (lf 7896161319033439420456) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 1035927978309894198) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1130488178797658132) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 126450683035659) (lf 8560081975002093977638) (lf 4228112411)) (node (lf 11732696719620923932702) (lf 864785692495446060) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 53332690018385) (lf 7896161332227578953792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 1130512369261789222) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 837755298638151708) (lf 8191327255104513048646) (lf 1368103)) (node (lf 15436669122) (lf 8265006135112823734324) (lf 15436669122) (lf 15436669122)) (node (lf 131407143526599) (lf 1080990361923141704) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 6493929528659879837704) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 7231871349203642138632) (lf 1335429)) (node (lf 57727649128487) (lf 85770363273244) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333810761) (lf 8486421107193269551156) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731139051561) (lf 8486511192379956658252) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1140957193) (lf 954848888546885643) (lf 7010528436916257636364) (lf 1140957193)) (node (lf 1450151) (lf 7896026211044618059816) (lf 1450151) (lf 1450151)) (node (lf 62128917192721) (lf 1008906378532159542) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 1035951068054077536) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14563844233) (lf 102263037575179) (lf 8781415875692177211418) (lf 14563844233)) (node (lf 3691307031) (lf 8486511172588747358248) (lf 3691307031) (lf 3691307031)) (node (lf 1777879) (lf 1080966172667084858) (lf 1777879) (lf 1777879)) (node (lf 3187075) (lf 1130517865746268182) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 131949851967499) (lf 7453340383171314171946) (lf 1335331)) (node (lf 5033730115) (lf 8412670155297269645356) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 105561572720704) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 1130514568956166192) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 8560145008904202862600) (lf 9463472261)) (node (lf 97318121824393) (lf 1008892084881145884) (lf 97318121824393) (lf 97318121824393)) (node (lf 129206375243971) (lf 963869284760207412) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 8486511196778003169364) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 1080956277062172683) (lf 8781541968785162420236) (lf 10134659219)) (node (lf 62126769446953) (lf 837761898123837480) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 8486457137089800208438) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367650955440) (lf 1130494775062216712) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85232590957989897477251082) (lf 117653516124167) (lf 8560226086891635212320) (lf 85232590957989897477251082)) (node (lf 4362510377) (lf 810742495758942252) (lf 4362510377) (lf 4362510377)) (node (lf 794701) (lf 1053944574500356154) (lf 794701) (lf 794701)) (node (lf 3260681) (lf 1130525562596212762) (lf 3260681) (lf 3260681))) (node (node (lf 29140078370853) (lf 8633850931400998748188) (lf 8191246178216592326704) (lf 29140078370853)) (node (lf 46734412161093) (lf 8486511174787770613804) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307766132901) (lf 1008918473160097864) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522871) (lf 1130517868833275972) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061023700435124228) (lf 3244399) (lf 8560289124092278980616) (lf 9740061023700435124228)) (node (lf 10994736873683535806474) (lf 1053928083168247836) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12248998395249496195084) (lf 8855473082258443518004) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444022773874507946) (lf 1080981565830021206) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 99516339626131) (lf 819754091852234763) (lf 7969885233938512265236) (lf 99516339626131)) (node (lf 132504104607917) (lf 1008898681950765096) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775721043) (lf 100064014581814) (lf 52232775721043) (lf 52232775721043)) (node (lf 1728691) (lf 1130493675819008012) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 1026937269984591883) (lf 7969876235535350530084) (lf 88521223397517)) (node (lf 9224227823600260169882) (lf 8855256905078282829868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418591) (lf 963875879145504832) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162391) (lf 1130494776941264932) (lf 3162391) (lf 3162391))) (node (node (lf 125906229469349) (lf 7822239228152575868956) (lf 7674737355146901635140) (lf 125906229469349)) (node (lf 1026937276964839556) (lf 8486322028001467220020) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 108203214782563847118798886) (lf 117656200593480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 1130531063778312272) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112710479093893) (lf 3252619) (lf 8781316788803793485836) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 810740296735686696) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5436465227) (lf 837769594705231926) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574823) (lf 1035953265466703962) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256777044238822162438) (lf 100060390408199) (lf 7969849206241004863510) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 8486457129393218813992) (lf 12550824099) (lf 12550824099)) (node (lf 8191327264458147414166) (lf 864793387868880954) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16510681304) (lf 1130500273425743892) (lf 16510681304) (lf 16510681304))) (node (node (lf 6375858207) (lf 8456454155) (lf 8560145025396877279270) (lf 6375858207)) (node (lf 12953575607) (lf 864785694911365164) (lf 12953575607) (lf 12953575607)) (node (lf 53332287299617) (lf 8486457142587358347328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178789) (lf 1130525563401519142) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 837755301054070812) (lf 8191327260602071187536) (lf 88859811120682653817520134)) (node (lf 44535120453701) (lf 8855301945472603127860) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 131949851967560) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244363) (lf 8781325793804024987656) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 7969714090555602108424) (lf 548869)) (node (lf 127005875314855) (lf 8265006121918684200988) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 98962086887476) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 8855392030659290234956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112161730035853) (lf 3359103) (lf 8191048000041778364428) (lf 112161730035853)) (node (lf 95119232770189) (lf 8264952085320225423400) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 864791190053584950) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666995278) (lf 1080990361923141722) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14429905047) (lf 1035927976698888199) (lf 7674737329858134196246) (lf 14429905047)) (node (lf 3557072917) (lf 8486466136592473571368) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 8265006138411358617658) (lf 1777753) (lf 1777753)) (node (lf 2056427) (lf 1130534358286712852) (lf 2056427) (lf 2056427))) (node (node (lf 10625612834976808796176) (lf 123153758814219) (lf 7674737338654227218470) (lf 10625612834976808796176)) (node (lf 35738356162593) (lf 1035922479140896812) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 8265105220901695832128) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227943) (lf 1130511270018580522) (lf 3227943) (lf 3227943)))) (node (node (node (lf 106663500726404) (lf 3277151) (lf 8560036922513145774088) (lf 106663500726404)) (node (lf 26940786647049) (lf 8855355975473992138780) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 8412670159695316156468) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960214593576) (lf 8265105231896812109908) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3288473609) (lf 1053928081825431563) (lf 8191120057635816423436) (lf 3288473609)) (node (lf 1958059) (lf 8633895973994342301736) (lf 1958059) (lf 1958059)) (node (lf 131956429430988) (lf 100064014434358) (lf 131956429430988) (lf 131956429430988)) (node (lf 1657386792661942320) (lf 1080989263351119972) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 118757323341960) (lf 963875879145439243) (lf 7010510433512864399392) (lf 118757323341960)) (node (lf 105015642841239) (lf 8634103139577201721384) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376087627) (lf 954865381624414266) (lf 6376087627) (lf 6376087627)) (node (lf 3285391) (lf 1130491477735243802) (lf 3285391) (lf 3285391))) (node (node (lf 11476967587) (lf 7822176177757792567324) (lf 7305793452179133595690) (lf 11476967587)) (node (lf 13624713411) (lf 8265105209906579554348) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 8486529200181396406336) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 1130534360165761072) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074117765) (lf 3539303) (lf 8560172030501967134728) (lf 11074117765)) (node (lf 128104447385737) (lf 85770363420700) (lf 128104447385737) (lf 128104447385737)) (node (lf 128656552321218) (lf 1080962874132348980) (lf 128656552321218) (lf 128656552321218)) (node (lf 1630363545428901930) (lf 8855464092651374805076) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 12013756563) (lf 837764092583575559) (lf 8781559983183671934988) (lf 12013756563)) (node (lf 11216124826914660876304) (lf 864783493472190504) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972254741) (lf 8265105215404137693238) (lf 48933972254741) (lf 48933972254741)) (node (lf 811059) (lf 1130512367248523272) (lf 811059) (lf 811059))) (node (node (lf 10470252690) (lf 126450682888203) (lf 7674593222366639472676) (lf 10470252690)) (node (lf 1531963) (lf 8633886968994110799916) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8855446063959214129210) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1130496975696117792) (lf 3244301) (lf 3244301))) (node (node (lf 88253503491431971867082756) (lf 7527082315773431414812) (lf 7305793463174249873470) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 8634112148975479734316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1044961022799544484) (lf 1026937269984591944) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391803) (lf 1130517868967493702) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11275411588) (lf 3375473) (lf 6124985642184786214924) (lf 11275411588)) (node (lf 12550758563) (lf 774711499716657192) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 7084387493895012302902) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177957) (lf 1008923972731666518) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295474325) (lf 954862082686615563) (lf 6125057705276382412822) (lf 14295474325)) (node (lf 3959857203) (lf 92367433039912) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1008906380545622070) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800631) (lf 1130512367516958732) (lf 8523800631) (lf 8523800631))) (node (node (lf 86321998758028) (lf 1008923970718318603) (lf 8191327236412815376420) (lf 86321998758028)) (node (lf 69823350956087) (lf 7896044227642150830124) (lf 69823350956087) (lf 69823350956087)) (node (lf 15034212566) (lf 1080969471201968192) (lf 15034212566) (lf 15034212566)) (node (lf 3326231) (lf 1130514568150859812) (lf 3326231) (lf 3326231))) (node (node (lf 125906229436549) (lf 8486322014807327686684) (lf 8560226106682844512324) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 837768492777685044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 1035951066443415624) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 1130534363923857512) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7674584199774221926408) (lf 286731)) (node (lf 1384489) (lf 864776898818342940) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 1053941275965325364) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 1008918473160212556) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 253969) (lf 3473791) (lf 7969732107153134878732) (lf 253969)) (node (lf 130304007577765) (lf 8855247895680004816936) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 8633941017687197483062) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 131949851967578) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659209) (lf 864793387331960843) (lf 8560036932408750424090) (lf 10134659209)) (node (lf 12148162708) (lf 1008898681950912552) (lf 12148162708) (lf 12148162708)) (node (lf 53332287332425) (lf 8855301948771138011194) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975227999) (lf 1130494776001740822) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10625756967207516225552) (lf 1053968763756265479) (lf 8560226090190170095654) (lf 10625756967207516225552)) (node (lf 106115624206496) (lf 918828888023990316) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976446263456) (lf 8855401031261475225664) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162411) (lf 1130522265135022122) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7305703361494888349704) (lf 2483101701)) (node (lf 3288670217) (lf 8412670146501176623132) (lf 3288670217) (lf 3288670217)) (node (lf 58829979623499) (lf 954862085505450036) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404841) (lf 1008922871206723668) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5436219409) (lf 810740295393411083) (lf 7305766414088694906892) (lf 5436219409)) (node (lf 1071961176731369638) (lf 837761894499958824) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1728595) (lf 8486421108292781178934) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 1080992561886003306) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 32437673631771) (lf 1026926274868150283) (lf 7010528447911373914144) (lf 32437673631771)) (node (lf 1107989974220161190) (lf 1035920281728499752) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 50033349713947) (lf 8855392020763685584954) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 1130500273828397082) (lf 3449251) (lf 3449251))) (node (node (lf 12013854883) (lf 8855193845887406506012) (lf 7231979457584931782704) (lf 12013854883)) (node (lf 14161600707) (lf 1008900880974168108) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339076) (lf 1035933475868033088) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3326257) (lf 1130517868430622782) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 8560181037701221892104) (lf 13221798021)) (node (lf 1044928033423917192) (lf 8855446047466539712540) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436448843) (lf 8634085131775761973300) (lf 5436448843) (lf 5436448843)) (node (lf 130307900137643) (lf 1035944470984310868) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 46732801187861) (lf 954857684640038923) (lf 7010510426915794632724) (lf 46732801187861)) (node (lf 11879686313) (lf 8633941009990616088616) (lf 11879686313) (lf 11879686313)) (node (lf 119311307415701) (lf 8855401025763917086774) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 1130525561388253192) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 1008918473160097803) (lf 7969759141945038684196) (lf 1286173)) (node (lf 1414164371814629402) (lf 819749695013699628) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690001951) (lf 8855473085556978401338) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244303) (lf 1130512368859136032) (lf 3244303) (lf 3244303))) (node (node (lf 125905424130211) (lf 8633886960198017777692) (lf 7674737351848366751806) (lf 125905424130211)) (node (lf 125908377247941) (lf 1053936879261270060) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 116556688949320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162431) (lf 1130534361642156102) (lf 3162431) (lf 3162431)))) (node (node (node (lf 614411) (lf 3482023) (lf 7231790286609372577804) (lf 614411)) (node (lf 26941055131685) (lf 8412490009113151242280) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 7896044233139708969014) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 1053959969005453398) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339626117) (lf 1035926877187244043) (lf 8191102048734865047574) (lf 99516339626117)) (node (lf 3959840787) (lf 8412634124301227360296) (lf 3959840787) (lf 3959840787)) (node (lf 122610110881943) (lf 1026920779055136822) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023655) (lf 1130531059214909452) (lf 2023655) (lf 2023655))) (node (node (lf 4228128799) (lf 117656200593419) (lf 7305703377987562766374) (lf 4228128799)) (node (lf 69823216705567) (lf 837764097147093036) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827030) (lf 918839883140268096) (lf 1827030) (lf 1827030)) (node (lf 3293467) (lf 1130500274633703462) (lf 3293467) (lf 3293467))) (node (node (lf 8412526037914533249156) (lf 7084387479601361141788) (lf 7969930297422576746566) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 7822284277342989189172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288199) (lf 1080989262411497544) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 7969624018563054534664) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548899) (lf 3473751) (lf 8781388844198808289288) (lf 548899)) (node (lf 57727112241189) (lf 1026906483658915868) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 7896125296833490157620) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273269289) (lf 1080976068271882316) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 253959) (lf 810733698323546123) (lf 7969741114352389636108) (lf 253959)) (node (lf 1062944631225090188) (lf 819747495990444072) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 954863182198407222) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957436268774) (lf 1026943868799320160) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14563860617) (lf 963872580610506763) (lf 7674611231267590848538) (lf 14563860617)) (node (lf 3691405351) (lf 1080956277062582312) (lf 3691405351) (lf 3691405351)) (node (lf 14564384981) (lf 102260621770810) (lf 14564384981) (lf 14564384981)) (node (lf 1720444884563509310) (lf 1130511268676403222) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 123708011454621) (lf 1080992560946429959) (lf 7969786166841337839658) (lf 123708011454621)) (node (lf 12953452704) (lf 7896161321232462676012) (lf 12953452704) (lf 12953452704)) (node (lf 7181492323) (lf 1035933474257322048) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 1130507971886301232) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 7305766411889671651336) (lf 4630618117)) (node (lf 97318121824421) (lf 8265105201110486532124) (lf 97318121824421) (lf 97318121824421)) (node (lf 99740291179273090748661770) (lf 8486466143189543338036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241449) (lf 1080980466318393428) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812127763) (lf 1035920280117379083) (lf 8781532961585907662860) (lf 1812127763)) (node (lf 62125695672361) (lf 8486340035802906968104) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151123) (lf 954863182601158710) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587536) (lf 1130488177992351752) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 50031738740763) (lf 112155286896647) (lf 7453340377673756033056) (lf 50031738740763)) (node (lf 4362526773) (lf 6715425585324827770924) (lf 4362526773) (lf 4362526773)) (node (lf 745549) (lf 963872583295090746) (lf 745549) (lf 745549)) (node (lf 3178761) (lf 1130514567479771162) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 774704903854850076) (lf 7305793455477668479024) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1080958476085837868) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603338648727093284) (lf 954875276826345544) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473717) (lf 1130534361105285182) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3457387) (lf 8191327221019652587528) (lf 581639)) (node (lf 58827831877675) (lf 8855473069064303984668) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167996941) (lf 8634103146174271488052) (lf 5167996941) (lf 5167996941)) (node (lf 9224444023324234498218) (lf 1008923970718351446) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10537312403) (lf 1035922479140667403) (lf 8781505944386189901844) (lf 10537312403)) (node (lf 16174817457) (lf 954855485617012776) (lf 16174817457) (lf 16174817457)) (node (lf 117112082825364) (lf 1035927976699183158) (lf 117112082825364) (lf 117112082825364)) (node (lf 2056371) (lf 1130485979237498892) (lf 2056371) (lf 2056371))) (node (node (lf 1946378253) (lf 1080976068271767563) (lf 8560081973902582349860) (lf 1946378253)) (node (lf 1126004372998078634) (lf 8412535047308448284716) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451415) (lf 1080966173606936634) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 1130525562998865952) (lf 3178773) (lf 3178773))) (node (node (lf 99517413531813) (lf 7084369465202851627036) (lf 8781587032269226901566) (lf 99517413531813)) (node (lf 1026937276964839618) (lf 819754094268170292) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 65428391780391) (lf 1035945568885194824) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309887) (lf 1130531063375659082) (lf 3309887) (lf 3309887)))) (node (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 7969660049559096819724) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 774711503340535848) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062963875027697804) (lf 8486340043499488362550) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 62129856929895) (lf 1053965465221333082) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1237015) (lf 837769590141796359) (lf 8191147084731138834454) (lf 1237015)) (node (lf 12148170899) (lf 954855486019764264) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 8855491097756464660534) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 1130491477332590612) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 128649974726663) (lf 8781442903887011250214) (lf 6375596059)) (node (lf 11732696719620923899934) (lf 8265006130714777223212) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 53332690018337) (lf 954868680159297600) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 1130514568285077542) (lf 3244321) (lf 3244321))) (node (node (lf 56628540153895) (lf 8264979100320919928860) (lf 8560262136579375169606) (lf 56628540153895)) (node (lf 126458200121538) (lf 8412580087702768582708) (lf 126458200121538) (lf 126458200121538)) (node (lf 127008828350631) (lf 126452293746760) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490121) (lf 7305586267904576503816) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 7305658325498614562824) (lf 1597573)) (node (lf 2751782921) (lf 918820091930968092) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852041) (lf 8633995059783214399540) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129453998121) (lf 8634085144969901506636) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2214731789) (lf 963856087935844363) (lf 7231889365801174908940) (lf 2214731789)) (node (lf 1564849) (lf 819747497198403624) (lf 1564849) (lf 1564849)) (node (lf 101553310987325458780586000) (lf 1026920777310076982) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856716849) (lf 8855491120846208843872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563942537) (lf 105557948629003) (lf 7453340374375221149722) (lf 14563942537)) (node (lf 34638307680295) (lf 8634085125178692206632) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 102263037689914) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 1130522263792844822) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 6641584557038233780252) (lf 7674701312056231444522) (lf 2617548835)) (node (lf 5570601027) (lf 8486457131592242069548) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 8412724209487914467392) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 1130517867491098672) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000343173) (lf 3408231) (lf 8781505937789120135176) (lf 10000343173)) (node (lf 128104984289447) (lf 1026906483659063324) (lf 128104984289447) (lf 128104984289447)) (node (lf 128656552321218) (lf 1008905279020679220) (lf 128656552321218) (lf 128656552321218)) (node (lf 61030076604459) (lf 8634085149367948017748) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403094675) (lf 92367432777735) (lf 7674755338759085572108) (lf 10403094675)) (node (lf 62125695639569) (lf 864783492264230952) (lf 62125695639569) (lf 62125695639569)) (node (lf 14430134467) (lf 8634031089679745056822) (lf 14430134467) (lf 14430134467)) (node (lf 1085497268139327664) (lf 1130496974085505032) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85232590957988797898440714) (lf 117653516124171) (lf 6494001601647080685604) (lf 85232590957988797898440714)) (node (lf 1405158271735988264) (lf 7822230229749414133804) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 794653) (lf 1080966172667232314) (lf 794653) (lf 794653)) (node (lf 3293449) (lf 1130531060154433562) (lf 3293449) (lf 3293449))) (node (node (lf 55528357437477) (lf 8855211860285916020764) (lf 8781541988576371720240) (lf 55528357437477)) (node (lf 55530505183301) (lf 8855446056262632734764) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474179749) (lf 1080976068271767624) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178809) (lf 1130522266879852612) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205138888510980100) (lf 3260783) (lf 5534689831825006821388) (lf 9740205138888510980100)) (node (lf 10994736881380184383498) (lf 1080949680932519964) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912724082885) (lf 1035926878798266420) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177963) (lf 117656200626262) (lf 16175177963) (lf 16175177963))) (node (node (lf 117108525670547) (lf 864790088797028363) (lf 7674755343157132083220) (lf 117108525670547)) (node (lf 132504104607913) (lf 1026913080728682536) (lf 132504104607913) (lf 132504104607913)) (node (lf 48934106587159) (lf 8412724203990356328502) (lf 48934106587159) (lf 48934106587159)) (node (lf 1126035161941164210) (lf 1130494775330652172) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 86322065875085) (lf 1035944469373550603) (lf 7674737337554715590692) (lf 86322065875085)) (node (lf 1564735) (lf 819749698637578284) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 105559156654144) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 1130496975964553252) (lf 3211543) (lf 3211543))) (node (node (lf 125905424130181) (lf 7896026204447548293148) (lf 7969885260326791331908) (lf 125905424130181)) (node (lf 1630279) (lf 8633895980591412068404) (lf 1630279) (lf 1630279)) (node (lf 108203214755541699262988326) (lf 123151745499208) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522881) (lf 1130534362313244752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 7010438364923710062604) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 7527082322370501181480) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5436465223) (lf 864791188845625398) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574799) (lf 1053967664244621402) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10256777044239291965446) (lf 100060390408203) (lf 8191210135125922136086) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 8855392010868080934952) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571222) (lf 7527136375461634375738) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2015464) (lf 1130507970007253012) (lf 2015464) (lf 2015464))) (node (node (lf 86441664369572614550798358) (lf 1026943867054456843) (lf 8781505954281794551846) (lf 86441664369572614550798358)) (node (lf 105565935583414) (lf 954857684640268332) (lf 105565935583414) (lf 105565935583414)) (node (lf 12986944728738332016672) (lf 8634031095177303195712) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195173) (lf 1130531060959739942) (lf 3195173) (lf 3195173))) (node (node (lf 10847144912192706764806) (lf 864776895194464284) (lf 8560262142076933308496) (lf 10847144912192706764806)) (node (lf 48933166964805) (lf 864790092957876276) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266394310) (lf 954875277229064268) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260747) (lf 6272586614173472079880) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p41190 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49fc94480f90ebe1c843b481390276095c2968fd9248e3f3c28284e7147239bc0ca854b1cc54a2618e9288a58f0e7409d84350eda21843ff52c39eb64b0c1528f95257e4b1c1958f8103460c547ad929d25961cd4969c05504320e240fc81870f0622043b952d1830e4b3e04d92cda5261dca965d2c71eb6027c0528ef11da600f459c80812593043c0b152c7a4f64afa962c03d00cd4b0e0a792c1251a3d02960c70902914afe38492a506fd4af638e873700b94aee07c92b983f24a3e3b188610f11236607c805d0eba234644087368eeb061c06887750e5f220c3ac4097812e0aa414f8f8104323e9a04bc097054a3e5403687090e0e1cbc4688bb516d2096446c837f16ea0c54154829f1f023e9c0fc87870e461d3c94783891eb64ae40838ba4a573234426d856f1fca4a1c959809aa51f4ae446cc381054a3e5439788d1012e01b446c829f1f4e4a449478fdf1eb648547f2928725664a5a953c44b08692366792872f05520df47c0831d16a51cbe04b82a51f2a01b439788d925760e04154829f06fa3e047d38b5f25224a3c7ef8f5b242a3f94953831d1e494aee1528f950e5e1c241bf8b7d053e3e9c95c83891eb64aec0838baca5771c245b78b391e8204d44e084db0ade3f942a4819517814ae638482a924b20dfa957c88910e91cbe3978381012e01b49578fe505520a7c7c08fa700aa4ae2957c06d0e5e0e049578097254d4ace05381131da54a9e943870705520a7c59c8f811f4e3d0402a92970a5a4a4405092b31fb11ef623184448e5f4abc04b872f0f7a1c24383835f06fe0c54195829f054a3e0459c8fa71f2a01540d181f91e8201b43c187850f0e1c7439087230f4a1e443a7825d0b2a4a9c7f292870a5a026c7ec80af01424ace2228fdf08c63bc2953cf8100aa1b4c36585470ade13dc7e7860925660e249538f5b013648540578fdea56701545bc9291058a1b8c2e99250a55f025c79292af1fca4aec152856f1f2a136c959927f816202dc93f52bba55e3f947928053012e0e0414f82a51f4e3e5403692b9a51e4a447ad92b7a42a3f7a95ac05301f14abe7928053012e1c249438557255e01bc2968f41029a0a940588f9525660e043848149012e0a7c7d3928f252e3d6c050815d1de14ace029870906fe0c5415481011f021d940d181f925631cac3c552af8e121c1c7ec85291e824ab60a692ab80461122954c2a906654a9e94384310e32190c4458853910a214a952c29f072d4a8e3c5809b0e561d4a59cc70925351d6e0ca856a83e748547f24097812e4a747ad875b1e8205cc792872f0f7a043410786d716720c3c0f5c1eb003a07ca59cc7090dae3dac18881c1168604dc59c475ba53a3d6c049808f0e5e1ef43848149029a056c0a7815d003600840588f071de200cc03b87470e461d6c04b820f03da3dac0e080d0a53b1c240b5816d25394a860d181f8936f4a7c2b58fe4812f025c38482a9053e0a9494f8f811f4e3e547f281a30ade15ac26d89b706fe0c540fc87890e4e1d8c9508f41029a02c406080fd1e494a860b981071e4926de049808f07024a841618f410f4a05ac38e8f5b0f1e065c12d8137025e26da950c709029205340cb80c11eb605b4792529f8e1205ec0bb929d9e4a3d0494dc0c102994a660c98080a52f0b0c94ac09b0f4a4a4e440874aa5231c1c05782c30f4a1c743a5809b08fa11fc927528f8e1202ac16187a50f561c74393874b0ef2026c9438fe50ad615c40c6814f251a05247a0528d829e05440a98f071de24a2e0228080a50f1c1c2458487249f3f3c9238fd8910f493c38a472f910e1cbc94348878d9618dc37f472f8d961bfc383835f0c1618cc315888714ea299c53b8a710e5e29ca944c2a91f0121b644786a50e631cc44364887845e1cd614f8fa68e5f165c3718715110e223439a872f10ce210435184090bb54a1e769928580ce1c2c369804100861722941c01f004a07a2940c04300cd49fe7a0927d8e12053293dc2a924b31b5c36583328f7b49645d892790a3e1ef293cc6cb0e0149de0cc83968f7b14d45ce47338e661ef293ac5150e0149ce0d781b10dbd49c629187008f6722143d9526f81ca49aa936c6e907c613a2935c2f1061d49a63798700a4cf1bc4932c51d0e01498e3738716a4c3039492fc2f3061d497625c851724b7039c2695259977614cc5d8487990f21b2292bc62d24ab1bbc37f481d9112207237ec62d0df91ed643f87b4a4a70f1400c87e311021c6a928c713249f1a8c926c8871112219a925c359054a0d6a065c4f709e6032a924c3ad0881491e1d68448a48b491482984072099491691d90550816412a921c2c724831e0c91fc8810f490d6e384835aa47b13dc2b347cf91021f3a91dc41d080a413a91cc3f50dea0fca91bc8610ec548d61fa85ef8bce17bc36f41ab85e60c320d4c1a903561b7a919c707089148c63788568a45f1adc15086bea45b1bbc381522ba42a4862412c881104948a62c284aca44f1c1c3848d54a44b18ec911c6ef0e0148861218066a43f091c033521d87ce127c90dc7eb0a07220440344fd8a061b3c27e52199d9214b47675213874e484a90bc3a507e948562c2856aa427117c22041d583ce07540134833910a20ca908c6710e19483e4448886a41b12ec25e8026a4170ae4354520985d60d841a65207857209da902c3e30849) (ReplayFast.packedGroup 6 0x14b421d839907e94c3659c8f2f262e01543c3878b0e461cac3a787f301364c740bb8f491f4648549868f9ea64b01b498853239e264c5c02a820f01361d3c3918787063a4c8602a92a126230a947c1530fa63a4b5492cd2d71e912e4e005931705523dbc02a820f0e123b8c15280691f0649641bf8b932622026c98e8f49261e3c4c96a817b25823e8c98fc1970ad54c3e0d1805516724c6c7978f9b02ee17647d181fb242a4c3c7cf531d82d605b47978b391e254c6e59c8f2f02ee4c667d1931389ee15ba988c1a300d2015410787070e961d343a7871d0e421c8c39b87910f0e07ec2e885d91f4a3e6c9238f9d0c7e09741398f61048e3b04015805c97274964384837f011a0a947c18ee305523dbc00586cb013e028c04e8f491f3e3b049888b93048e1bfa5c9cee31ec209cc5c98f9b0bb22d6418e81131e252e4e771870b0e0e491c90b8f9d1f3211e431f845517254c4636986cb0c0218bc0cc84aca4b30aa400593111f3e3dbc1528f830346083c02a831503f21e1c391874f1dc601a498b86d70d96496404d809f1e924c4c19953178e0e122424693159f3a491c7cd53139dc601a490a8fa3091e026c04e81131d81496692c8b391e5e05dc0b58fa3242a3d22988cf6f054a3e0c0d1820f00aa0c540fc87870e461d3c77180690146120c04d925916723cbc0bb816b1f463d24987c78b0e561fcc986c48300aa15ac2b7858309b613dc7d08f9b080a17641f64bd18e0e2f245e6868117a14c2e029802b013a4a4a004c06d04e202840045309a48e3f2a974c05325d14c1e05880b724fa3cb2982cf35248e3cda981c053014e08bc04d874b0e9e1c7439187370ec24c0602e800301f1487e020921ea5cb4b9404d52ff8082019a97ec07705864bee3a292f991061e9a97bc19325814bd6976809aa5d34ba404d52f390fa1d826d8c7071b6a36c43408daca5e302ac1c49296a5df0e247a752ed8ec24bae43e874ea5d31d44973d23701f14b963a982c90f5b1cac3d652e3845e3ada970d2e11e7a05ec78452e182e605dc79052df800e0fa2004c70705864a5c3d2800900a6015c38e8f111e321e3c923825d0c7e3c6a96ec06b00da3cb296cc0af014e3b2a96acf2f02e63c4a963cf2d02e63c42961c16125154aee0298307067f0cfc07c929d0f7d4ade3fd8436a53b22043ae529380ba4a4604d92930e6d1db6430876ca4ff064c1cb523d8e12095c55e8681156d1cd63838a7314ee1a0453841f3a4820b0a005c73503e6002c38582b1136f0a94149475f80aa1c2404d92970e9e0e04391837f0f0e0c540fc41f3855249fc7698f8103e63d6c91e92be83e71d7c005828d1f4e49fc76980a7050e3e547c081a300aa4adc036826d0e124a441bf8381033226dc0f952919f02015436b86cb062a0ccc0fc92c711a323443c141f3a5224a5c7ef928703e549fe3af800b050e3e547c081a3256e4a740a792c11e824b0c02a81131e4a49fc18e817325754b0e94e814f25823d0436b86cb1eb64afc0a88333021e3c1a95bc75f00160a347d392b704323e0295bc75f00160a347d3822f256e3b4a94ec75f00160a347d392c31da608bc3af929d1eb64b5c7a092d5062a4b0c769805100160a1c7ca92d90e3a1d743c192a11f020cac792927f25b705cc07c52d9a5aa1d7c005828d1f4e4b0c76980a7253a3d6c36b86cb0e6e4b1c95452d782ba4b0296ac75f00160a347d392c31da6029c028929d1eb60a1c7ca826d0e120dfc1c082a91f0208bc0d182c30f4a1ea438e87230f061cec0fc831d258e3c92965c02d00b94b1e028810d00ba00b478352c3a53a3d6c38486d50d964adc7c092c306fe044c0c9811f03323c947f0856b063a3f9427f84e313bd4b0e94e8f5b256e1b5c365811306654ade3af92b3808e4a7e11c8066a53b1d7c005828d1f4e0a1c7ca929d01560aa47c081a3253e0c54969529f83024afa91ec75f00160a347d3821b050e3e540d18055015609b491e528987120b0a91ec389062a0b0c92081f8a43b22043c1475f8016025e14f808d8e160a9414a400b854a3e54961829f1f4e025c1388ef104de3dac023808102ba3d040a78097054a3e54961829f1f4e09c4778826f1ed6011c04081611e0e021403680b5011a002c792805302e64a2407c875f0ec21c8439187690e9e04ec04d8e63250e3f647f2847d256d002e0468097054a3e54961829f1f4e09c4778826f1ed6011c0408085089601b40058e631fb214b47f292151fbe15bc26d84ef1fc2487427b8fcea43b11f41d0840500ae0f9c3f5871d0e6e201c25082b70d4201947f3921f1da5398e2258707248e119c2318fcf1f863f7c02b847f07360ff43ff8fe50ad615bc2b884db243928e644087ea8fff11fc02b817701361d2c3a7871d0e46201c3f7849f0a920f9a005cfa704e23bc40b08f07016a01b4383800b1fb2491c2318fcf1fbe015c23f875b1fca05dc09d872781361da409fc8830e99002e7d382711de2058478380b5089601b4385870714723f7c35d847d00164a7c7f28e630ffe1c9c3b6813f04ae3a2c0c982b91b31398e036843507423f3c0ca923c801704ec3b4876d0e421c9c3a687ff0136002c21a4a39889648542368fe51f864a1c0bb92c6811b4b0c14f8fa7015e3f7c90a8fe5011a3c949598fa6811b151c047808d2586025c1528f9500da1c1c36a86cb01ee)) (q (ReplayFast.packedGroup 6 0x2ac0538f5102263b2212cc06d26261c1c9238b39041e09b4137827104b21a6434f82b90576133c79b8f771faa05dc02a92e7091e4a8a2a9d2eb0f0d133e1078707091218fc4c7855300aa133c4bb4553841e122431f898f00da1c1c52085530e461e1c9738f791e563d742968047095a36640408a57832e0e5a2a9c7070e9e217404d868d02ee154c0b8855b1e5239dc7938d99008e065c040498f80da3bb47b48f7d1fb6011c02a808525ce112c23687851f821c841ce92b684b34c4c59c820f04b2122431f868710ba1c8c3c3898f1efa265e02a92e6931f083c3858707132e1ae4317898f14ae3a124cbc707132e3a2c52bd2e7099f14b4795425984e209bc136806d26261c1c9238ee91eee3d9c7ea805525ce011c24787850f0e1c8439187690e9e217434382570e0e491c59c8f3701024c4c0a78fd5091e05dc04d8139015602d47a892c31e01060e59c800b1726083c154870b0e121b4c3658609099e060c12c826d04de2f4452b86b90d764c8c755863f04ae3f147b38d1b008e091c0428ec908da100c7dd4eaba67a4c843838e850d0e2174391878725ce3cac2958f7697a309bc136806d2642083c383869f26860ae415d82571b563aac7428bd10cfe4c8c7ee809b026e156c79e9215072d3f7603693210e9a1d3c39087230ff61e1c9738f751eee3d741d08437008e4c925e8c06d26423de47e38f3925ce123499d878694af1c24383931b1d5109660c184cf00da0aa499086cb0da6182459c800b1726083c38582591e56068c97387830f0a1c7439087a50f22097431f8f3726461aec79c80af0d3e4c9a12cc70b099e095412c8293030601b415493210d961b4c304800b1726083c99f86bb17a24d2c52b869f0d3a4d0c7bc8fc71fba068c973848d048e1e1496c87210ebe1e4409b825d269b19e47444a578e0e295c03f8444a69701b43848fd1267a3ddc057869f03461d7c7439345826e353a99fc70b099e095412c8293030601b415493210d961b4c3048b3900162e4c1079323267a4cfc5e88f7703464b9c3c287210f22097412d934514ae4b244dd5345841e1a7433c8fd71d12091c09b8ec9014e1d7a5e8c70717a14cfe38582550526083c38386990d72091c4dd8bd18c7e14ac74249bb9eee3b2497380a7248509660c184cf00da0aa436586d30c122ce45c9820f00161c2c384870717662dac5e38bcb17a2096431f86850d764c8c7bb8f37026e04d43af89bb0156029c964922b1ea1060e267806d05524c8436586d30c122ce40058b93041e1c2c3848707011a4cdc0b2933f269609c40508bb316d62f1c5e889bb04b21aec09a93451e563c9c5de81830ebd4d2e0368edf1db23b6c97380ab02d64a8a9a2c7090e0e2ecc5b58bc717a226ec31f84a5026a111479b533f8e0e120c247848d267a3b9c7e38fcb088a09c42b584a517a31c1c5e38bcb0cf22f4299bc6cb022a1c02520c06d1dbe3b64776933725cd133e15493210d961b4c3048b3900162e4c1079345054a3db47c48ebf091a029c2678ee100564cfc204840d08063e347c78f8724263e2c08a8ee11e5a4b7438381651e8e054c9a58a55085e29029a5c16b02a64d2604d807926671d2c4408742899f133c9a282a51d7e3e24999840908063e347c3846d00920212267d345054a3afc7c48b390e16023414981d92666011c204840d08063e347c78f8708da0f7404184cf0952161c0b15345854a0aa499086cb0da6182459c800b1726083c38592dd1eda3cb47c4848d25924d1452b86b9048e0a4c7af819f03f61e0c38e87a5268e3b840508275058d4d1e01e8080a68b083c38587070d3a3e4c12382931ebe067c0fd87870e461d3c9a1934514aa19e452c5345825e04d404d82bb17654d0e38487071aa219e46a64a578e123a1c6a7813514ad4b2608992c8a68300f401f8166a67f00ac96f806103f61cdc00b871d0fd60fa299ec489091a3f1299dc723026e4cd299cc7f501361cb43aa52df8f061e2c38e872b0e6e1fcc96f533385520a9499086cb0da6182459c800b1726083c7b68f891d7e1234053933326463e2c1d083e90fd61fcc38e872b0e6e1e2c030800503f54cde3c381770e464cd63a7809aa6671c2c35d92d90e124b747968f891f1a3afc246869f1d0e353c09b933181361d2c3a7871d0e461cdc3f792dfa5be0182997c39b265b026c1f4874f265721f43f753298f1620a43f953278e121c1c7548d4f04ae0b1a990c05500ae3dd2986c4db0add4b9e0d181fa9727083c154800b1ede2e4c986808b25ce0a947c1932926423e7c05681131e914c8601e81a316723cbc99087850f161c8439593270fe63e8c98b805526463e742b7931309b63e6c2ec83a107dd4c86990831502264afa994cf6f054a3e0c0d18b391e5e022c02a820f0e0e3b0405280a91e923e7c90a824b1f46011c99387210f0a07ec2e685d91f36491c90b8f9d07f23e6431f852d09e2378420c8fa0a64f4c5c3c887fb26463e7431f852d04ba10e4136932588960212991c7070f794b9e1548f6f17260a947c181a31e264c340478055041e4c3c18e92d703f23cbc3c480b725cd4c6e12b8d4ea61f1c2436b86cb06660e5c1bf530d97260aa47b7800b264a0a947c1930d261e4c8a986c1a3262e0154107870716723cbc98681fb0b9a17647cd924726363e7404d863f0e9a1c843fd93131f46) (q (ReplayFast.packedGroup 6 0x4c8c90a92e11d524c2c9838fcb091e0022985c7071ddf1764678c31d19e13aa612a8f191dae12340044bd1841e1c1c7778f190bb23aa47558bd104e23b5a777c6cb0dae0ccc18e931e8baf1b2c36b83330e161ae498f8eef063a175a983c707248e111477384631f8d3bbe3838f771efe491c34e8f750b9e3aa26d8c0ab014e3ae26d5c70b0e0e1b4c36586b90c0236ac15c8ea90ba23bbc96b8f3e9b571c1c6d58db10cfa36ca791c79112ef4be416345d78e161c1c36986cb0d721804791869d0ba23aa22ead30b001612240c18b93041e0aa438486d70d960ccc987837f07020a942eb8f1112ee002476b92d71e121754136826f1e1a4a6602392988bab18fc037820f0baa3aaa4bbc00b03060aa498782a50bae3c4431f87090d961b5c199837f17261c1c4bb92c125ae065c0468ed70ad609c47908bcf0ab62ed24bbc08f0016060c154930f054a175c788863f261612240378b93041e1c2c78492e1242a1aec4bb8f1c8baf0aa40c1930f054a1c2436586d706660dfc9858b9300161c2c38385d702e60c7497b92c725c218fc90a86bb1e721a7c67b49778d3e25da2ebc2a903064c3c15287090d961b5c199837f07020604985805500161224215806f1726083c383831d26064d2c9838ebf0c7e00249508cd91d621e1c96b87231d6e1d3c2eb92d901354c1e98782a50e121b2c36b833306fe0e04244820f0e161c1c1238293269e0464983863f00122d6c76ec26f1db94c1e9838f5f25763bea9a7c193268d4d2e38586d30d961ae4300931f0c7e3e4c99fc69d0ba233ca98fc70719f233dc33e8cf0a617002c244806f03062e4c10782a90e161c2438386d70d963c3c1528f6d0c7e0ccc987837f0702133c39692b700123af476f824725ae1ae47bf8f2b0d3a14ac74552b780a6029c04d929726161d2c1368edf0e3a4b0c39b92cb1df11cb60b9817b1e563df498f92c0899f3db438587070dae0a4c7ae824b061a09bc5a3830702323be20c1c2a5030509667bb85d91f89060e0c18b3900162e4c10782a90e161c1c96e82590e5a200c2678f77248e4c847ba848d26764adc33b8681267e1aec99192131dbe11147b98271006e112c16392fba5f601ea99fc7091d1e355c12b8137264f4a5416352b785522e4c99d800b0e0e491c7ba85cf1efe4adc993533b815e02847bc93231dbd4c9e00582a90e0e491c7ba848d26422e4c107870b264e0b1c3d2871d26762ed4745808d26461aea993c707248e3dd4385826f04e23d7476f824726463af435d8f79081237e295bc7070d3e19f47bc9323011a3b7c1388bce899f002c1548b3903061cb4401825925ba2e4c10787090e0e01542e892b7248e4c4c2678fd71faa09b41378271091e05dc7b38ee9048e011c76480a701361d3c391878725420c541bf9299257d4ade00585d9034601545c9820f0e123f1495b932704ba1e3c3c8871d0e421e943c292a1062a0dfc1c082c505861a7c0508fc726463b9a993c00b0bb22e4c10787090d0619dc340933f264602347738bb916de0284993533f9726083c38587090d763f1c7478d57015e4c9e09b875ea56f002c2ec85d11f9a2e4c107870b0e1209bc1388f651dce091c99186bb1f8e4b64241869f12ee1a0412b8d5692ef068c02a87090e0e3a2c6a99327026e1c7404d87a50e9e0b2c39183810f0e0dfc18a92a090071c1c7958f370bb2491c79a472d84b22ce496e81830b9a2e4c10782a90016122431f92b71e5601542e885d91e7e3cd44bb826d04de09c47948ed9048e011c75b80a7242e0fd41fc80851e660e64278844b00623cec21b841910060184396874092ef2ce42e88f3f0346015410787090e0e09743c787910e3a1c843d2878525420c541bf8381058a0b0c33e80a7179e25dc75b533b8e961e3c12e825f034204dc7ae809b048e029c75e52b78016096431f81830a564ada993c74b0f1e026c09b8260a56f1c2c38392b6a64b483c418522b9f8e4c4c7ed45d7a4563ae22eac5d10baa175c0d180550c7e083c38587090e0e09743c787910e3a1c843d2878525420c541bf8381058a19f45e78e8d244e0a4c0ec852f069606e4752931b8b624abe36492af10614ade746867d1d1618e435c425996724b740c1800b1726083c15487090e0e3db479680550bb23e249239313256e3e2c7c8848902ee14b404d874b0e9a1d3c38e87210e461e943b487fb0f0e096498d81f9062a0dfc1c082cb0cfa19dc746531b84da1c1c2ec8f89248e3e2c2448013002e067c09d84351ebe053c03a8ee125d7011c040425980aa122404d874d0e421fec3a5871d0f4a1d7c16380170cee10ea0c1cb3900162e4c10782a90e0e060c923931304b20a947b68f911e5a3e2c2478fdd80de4adc02a93131f221c240bb8fdd01364a5c3a783810e460dfc3c3831503fd4ade05580a71e8e044c75f4fdda6263e44296817700de015459c826d136e026c05380a11d7e3b847ddd2c9268d26de136806f00aa1d343a787210e461da43fd878703f6004c00b813b086a053c2258075010e3b824bbc70b048e26da12cc18326262ce40058b93041e0aa412c84cf0c7e3aac79589771ef93aae036805503464b9c520c25d0f0a263e441879092ef002c154820f1726060c12c84cf0c7e1c1c36986cb0a5a3a143188600899f01b49898707248e2ce479b8f771faa05dc0d1848f0ebe) (ReplayFast.packedGroup 6 0x26b6578835f0dae1b2c383870926d20d947528b3913593a9613687070e123a929b4caf106be09b4383870910462ce4752cf2d1d4a1d5e0ce826a85db1d5c1af8af106a60bb417582e71d4a2ce436b86cb0e0e1c241988bdf26cf0c3c757c0bf02993a96136870b0e0e1c24796826b003a00940d381ad05360a9c2248f291e563cbc7a08f3704ea01540fc806f09123b643c580851052112c3a98801086e0e74799846d1e721aec057869f01360dbc7574af186be2bc49b38ea506ca4da29b8c41b006201829b4d3690d964dc412286fea6e34da436b86cb0e0e0e44647832f26df08ec37f536984da1b5c3658f2904de09cc7978ed9061a4da49b6c32f26d708fc37f53698e0e323c5ef8393060e4b0c77a4ea586be1c1c67c93691e5209bc79786d70da61b2c3858707065e0c3411f8c630b8a070c752536986be1b5c3658707065e08dc7978391070636ca9b3caf10e0e0db41b08db326ce0d7c1c8823706323caa9b3c6d70da61c2c3838f29061a318c0e18ea50c6e1712578c35f0e0e2bc41b683611b664d9638493618726064c0a44af196720d7c411836516721b5c36587070e1226b61988cd9191e0e4c0a481970a66338a411c6d70d961c1c1988cf88eaf0d3c1a882ef05d60b9c3ab47598d8a3cc23abc7590d8a09b47988ec3117e3b9459c8f15268e05747a5816d0e1e3bfc02980f90eba1d8c44088610eae1e2441192a100723dc411c8f62917f09cc1388f6304863e5a3acc6c51e6222fc7a592d71dca02743ac48bf814a1d663e2805100ba1cdc39c888111061e0c3ac92a11ee2208c772827304e23d8c11b8f9690471c243878eff01a2053c0a4470f8e121c3a3e2c709005600b47728eff0e1f02fc0af814a8d8b0ab414f80088d870bac1b6834e8ab71cd4152835f0e0e1c24156800b0552156c46088bf1666095c9b18f6d1d7e3e2c1a8927d26aa0524053842f08661f140588efb029e2224016879b17261cdc39c888111061c6c3a2801900f2067c13e455b8ab60ab4005835f0e0e1b0c36286e50dce1c3c1a787cd0fc2208c298853300de12244d68b1f16122a9c28c9268935b1cd4152825726c63afc7c8927d1672029c90a80b11e224d3c0c1455b855a002c39a87070ab60ae433c8acf05621c1c2998539163e295c4d6455b8e6a0a941af87070ab64d84173834f0f9a1f8444987170a964d945988b1f094a14dc578536584ae149c7c5455b855a002c15286d7061e4d5496e8f3709121cd415286d70e0e002c154830d061e012c9aa93631e563cb475b8b3104e2029c76c871d0ab60214252856aa6c31cd415287070e122a3412b82a91eda3afc79680a724fa4d540a480b11df6053c01680d117264d6e3ac88830e711cd69ad82ad00160aa49b08734a6c73cb431f8f36a6c30aa49ad8219044a08bc7ae92ff1d794d7e10c8f76a6bb08647955219a4323ada5d6c2191ef9156e09b855b1e792e563838bcf17722eb45ca84e7085e3f129adc2b1055a00229acc48b090e133a9abc2271eb94d5605f927ca6a74d4c9aa8ed502a23b629aac15902a63bd29a9cef71e4e055476d53519ea205b478d534f9e8e05ac0b68f2d16723c429a5c25d267f026c09f8790a56f22043c74edda56e3b74770475f891a12242419307258a3ba2391c7071f16491c7c4471d80aa026c3a787230f0e1d2c38e87a50e121c1c0d192e725421d7c2e68315247a0dfc59983810cfa0b2a99dc707088a4c1c225802b00f14c2e0d185d904014b8602a92a103fe17647c452cb90fa1e1a53ac0a701423ac239ac7070da61b2c53b873514e61804316867914e94ade13a82711ebd3f5e3bb873b90fa1cea78bc7071d92491c7634b9380aa086c965472d8c7e3dda2eac70709121234267cf77248e3dd20c1c05301364bb408040098552002c1078b930306175426780091eed1cae26d84e70ade3df2004c707248e3dd42468f0f00a64cec38486d70d960ccc987837f07020a943968f6d001201b476f809b26461d2c7bc871d0d3e175e3d282ca899f133c0c1800b1726083c15487090e0e1b5c36986cb00aa0ccc987837f054a175c92384490c12008c1cc83a724fa3f5c78c8f171e2212342ec92e70f161cac3f983e908060ffc75a811f1e3d4a66057809a9faf1c1c9238381041e1c2418e8fd71f123cb42ec8cd718ee04d40c989e69faf015438492a10f061c743d28fd7015e028498385d919ea31dc33c82570589175e1548183261e0a9438486cb0dae0ccc1bf838100aa133c2ea800b1726083c3858f1b0bae0c740d181f90f061c743d28fcd1fae029c0508ec91dd2091c149934e9faf1c2416182cb04ae19e463e4fcd8e161b4c36586b90c024cfc7eb4eef91121f12754c5d10bb23f325e8c3a708f51c8605380a125b24c8c75844cf83060aa438486d70d96133c199837e899f060c2678721054a3c42390c4cf0baa060c154800b0e0e1b4c36585d7248e182439082a51ed91c8638392470dae1b2c19982a51dde3e222ebc2a51f15133e2ea81831726083c154806d261e133c78d8f7700a6068c18e92a10f0a1c843c8825d04da09bc1388f6725323ba2267c2a903064c3c365825500da0e042ea800b1726083c38386d3248e1124304802324fa175c5e88f0f099e3dd43968247091a4adc75e4bd18d961b4c38392470c121b5c1998255041e1c2c5e886bb0922)))) (q (q (ReplayFast.packedGroup 6 0x1c1c6228c630d961c0428e8525187215a42ab8f3c903f1b5c187472990521ca2176cf210e223c920a4c149103e0bb41b68a41046e1b5c383830f0672318a0a4c2ed178e26b4383870919f23364584819303320524671854b0ad63cf2584cb0905d9052e00d803d02d2052a520c2ed0e12290405f814b02b62c225add2cf03192d1e430875096132f1c4d6835f072529061768bc7135a0d7c1c882ed06be2f1c4d68a411d6e08dc10f829d1e55290608c8392903f0bb45e389ad06be207c5848f0914822c7e086839296134d54520c7090e0e1b5c520830f17d52906383870918f20ce411b481f8e0e1c2463c831b05db1c1c38482ed103e31e2176c2ed0e0e207c11b86d714822f7c187935505524d74567c29f1e5d290640f82e7069e1f343f088930e0e33e436587010a3a1494666875919c50bb6383881f05da323c38493611e61207e52082370dae1c245678f3126ce207a567c20f257e0a7c1548acf26ba3cba567c29f0dae4d5493e92d7061e008400d808d03d1290636b830d103f08dc3658707067231143808525103314cc627455b910a207a176c2ed046d0bbe979879285db1c241c0837f0d961c1c19d8cf919b21c0428e8525199a15a42ab8fb2846f1b5c383870904060bb45678237029a02fc1778aa7066e0c3c54642ef85de03dc36b86cb16120cc211bc70704062ccc3848ab905da2b3c1b28237162a1c2c798829f06fe3cbc18a82a505520ab47968f2b0016290413682b904de09c46d58b311e523b6435d921f2646156a176c2ef04061c1c17688191e622c7c553831d05523caa58fc2ed10323cc4584c6cb0dae0bbc07b92a8903308dc3838203162a1c240a481970a662c7a176c2ef01ee1c1c384820315722ccc36b86cb06be0db417642ef8e0e080c1778a8d0dae0c3c0668819046d25de3a9809a9033043440c48b99e622ce478a42ef860208dc383870904062ae459982ef1e124b5c0a681490042006c05f8ef3060e3c340f48193159e0d9404b8f1485df4cdc11bc7070e12080c55c8b33046e0d7c1b28b46846f1c1c384820315721b5c11b8f2726aa2d6c187888b151a221417387c7069d08de11b870704060bbc3848ab90dae2d6c95f888b110a1f1c45c80cd061e25dc54648b98e0e080c58a8b3310322ce40838b090aae22462b78f3c90333c249aa8ef2867f2064417889085df08dc38482ef07020dfc07b927a85df05b41018b5b111622143e387070e12080c55c8b3311721b0c1a782ef05ce0cfa5adc70716661b2c380851d0a4a2c243ac8b1e968f0e4c567497785ce0d3a11bcf3116721c1c384820315722ccc36b86cb046e1b0c176c331154d08de3838b33162a1b5c36587cd0fc2224c1988aa724c6155c9328b0884070bb411b86c504062ce45e18f15168e3d2c0b680531f2e1c240a68149004602fc0b48b7b1f2e3e1403680ab0e0e11247d68b5b05563dc475581a30b9a097434b87910d3225da5adcf971f0a01b45ad8fb696f72ce478a816d00a61c1c9b9807f054e11147db8fad00de2d6e24492f0968f2f0c5e78b391e2a014c7cb87070e1205340a492d7004602fc0a78ee51dfe01a4050803300ee1d14441874d0f4e2d1c1538449058e3edc7d6869f09123ebc04d921502f63eca5a3c6d70d961c2c383829516f60cc41878b5b066e2d1a5e7cf970e120e041ca814d02924b5c05f814f1dca3bfc03480a100664bf25e1cb39179e2f0c36b86cb06612f3e36b86cb06622f1e1c087070e122f3a101c6c50e0e1c247988203178e0e045e7ccbf26ca489a5e3c6c51e62080c11b8bc3872226b23c7c78f247e0b0a4d6c7070e1226b2101c6c50dae1b2c101832e95e31a7c6a94a4180aa3cb496e81a314824a824d6ccbf1a1908de17686c5059e2bc479889ad0dae1b4c365870b0e0e2f3c1b2836d16f62d6c16f8bcd065e08dc11f82071e7e17145e3860d178532fe3838cbf06c20db46d94cbf8e0e33e41b28c8e95e32ce438493610dae1b2c19889ad0e0e32fc6478db306da2bc478a4cbf8dae1b2c19889ad0e0e32fc1b2836119f132fe36b86cb06623c5467587070d961c042918525197e14ec6714ceb8d962bc618e936b1ee126b63838709059e2db2176c6c5135a0bb45788ceaa6cb0d9c63c4ceb9e621c1c3848ceb05a63432675d2270dae1b2c383870906ce4db463c4af1a44e1b5c36587070e122ce41988c7926ca34341b38f15066e0c745f58f7126de0c324d6c2ed0d8a26b413693731672489c36b86cb0e0e1c241c883311a1a31e41b38f971f0a0e241388af11e9526b617686c50e0e1c247988f2f07220e0c686482385961a6434b42ed8d8a0bb23acc6e50a9a1c5a176c9ad1e6249f44d687591e622ce478a805304da4dcc7c28ceb1ee24a843c588290eca208c17687cd0fc2224c05880f901fa05ec372871699d709b49b98f8516721b5c3658707066233ac7cb839104e2323c772838925ae3d2a675c6d70da61c2c3838237047e3d8c18685c517be070c6754759935a1d649ba86c516720c7478a53779f5a12247db53738e0e1c249b953758d8a1b2c7b8937526de3d8a9bad27d0d8a09b436587070e1200841358f8504de4dac7cb4ea585a60e42578d2d71dc91d663ac89ad8e0e0d7c57889ad06da0d846d98ea51e5a0a6c1c84ea58e0e09b43848b391d4a4dce1359369804249f2752c31b1e21) (q (ReplayFast.packedGroup 6 0x3da412d8fc1034a16fc027826d03d95066383924728263f947e5848d00a2026c3a588810e6e1d3c43e87ef053a4f467f28fcb091a01447be85d927a20fa2a0bc7ff0a523f9438393f9248e3f2c246806b1f220a8c7be85d928320a947d98175282d50662948f91014e0a6c7d1541785463df4a098707248e3f2c14d9331282b086c7d154138e0e491c7e5840308123f049098fdaa8233df47f286d30d961c1c3848fcb281f1824a06c5d91a99502e1b6867d03fd500e1389402a81319dc6fd5403a776500aa03c7070cf219f49a1813514a93ede0058fb6a80b01447c08fcf1f4e3f0c10d803108060182a01c02b00f550062b88562a7d7029c9f553fd9fb21b4c365870927f94ffe10d871ca7fb182412c8d50a7f70c647bb47ff80d6014438387ff0a524fe492382a708923f2c7c883a71f8200c420193fb1fb64c8c776809d05420aac7d18f7d04e2068c10d825b00c21cec3c953fb80d60144054847f05420aac1568fa31efa3ecc10d817527c14fe6294852b1fa94fd623e805107424fd29fbc05127eb10241f453f3814e027477153f1814e122c2e993a8a7c34f8404d53ef900e12829f6c21b25454fae14f8f9ca7d33ba414a93e784e22d829d1c69905954d2613787348fff1ffc9a482ad1f654d261a482a71f211ffe9f387ff055a4f023ffd3e70a5a04d409b806b00a21c1c24587ff09220ab49d193491f591ffe29693e70e161c1c9f484450892112c1cc83a708f601c415687ff27454fa61568faca7cf0d249f382a7277d4f9e1a4852d026a04dc03580510e0e122c9f38491054e3e2c9eb9349888a0274015844b26914f9e296870727c61114224844b07321ffc9f2c2a71f191ffe03580a908121ffa9f1c2a71f154f863a7873b00c14f7e26d80faa7bb3f942738f24a7b73bb49918fdaa7b33bc49918fdea7473ecc7d78ee50a5a4e8a9ebcf911dc23e3429693231f154f567928fb7016e0d240a053d39f9e3d3c99e848302a64c1a9e8c00700bd4f3e78a8f1b279b4eac21d53b98ea22184413874d11061fec7c287231e8e3e447ca84350e22112c2b085710af212a47c64ef98e223be2946cf5b1f6e4a341a4826d0282004c12d4b1f9f0a3d1c9dc8f911f2a1c442b08185163e36729e5c75501354f26790852d1e354f1e7f2852d249d4f1679284891e354f0e39184891f29493e383924ea7831c1c7d58fb3248e14b47d653bf8e4614b47c853bd89ce03ea176d2dd0e124ef46a08141016e0bb29ded27b06923c447c8871109ce15929ddc44b08894ee67a381511df54ede02880faa76b025c9b1d3631e8110ee31f843aa7673ccc018840300bd4ec626d93af816e03ea913c579244d27c60a989f0a75b18fc2958d3ca7570d2400a8017028210cc13053a98466103c998c05126614e9e9238fd49b671c1c33d867f1b654cf699e8fcf090a3f629d2c74b01354e8e9918fac96c30e1c1a48b60a743026c993874b11021e949b68f8504de3d8a9cfc09b0e9622043d2838905954e7696e8f2d03464a8a982c707090e122c982539b9f4a17b47cd5399869234e29cbc707090e122c7d69395a48e3eaa984d3091fa94e4e7c683f9095a1ad430053918e121c441a485291a814e3e31f8d3ca5474a8c0fd53658e0e12242469364a6c34d8404d538d910a21de43b86c8a717029c46c474980ee1d243c5538986ca2a4a9b3c70926ce0d841b38d40a70f1c246438d9d06da34129c2c051042a00bc02e538386920dca9c0c73b0f514a469488064a6ff16042b4537d874a0fca9bdc4db26f315c42b45375814a086c46c536f9f2a36347b54ef98c7e3f52387c02b005a3b7c3878ef8a6b31c1c9ac536d870e0b2a9b5c31b1f594da62bc84a291b3014498088290f1607e4009800511b14c06028873f0eca4c02943c48f250d154e2a981fea6cf1c2466e836518e14d967a892471e9d4d863a8933790c21f52966c09b259a063a999c48701354bf67cb83211e254b8e5e38d0c827f006404d813f0e3d4b3e3a9825b0f2f20a43cb527ba4f63d026c6c1a71b1949ee1a48f948fcf21f43f3526585363db23fac7db0fe9498e999809aa47f1d3404d52278136128c281874a81a34d6c0684dab9f060d247cb4d8d8e0e1c24140826a9aff014404e807700be1d1e39d874699d702dc07c4c8f8692096a11bc06d04b5025e0a48a41046e025c6474b47968e026a04bcb390dae1b2c96b80970661338e93e80bf02d108de6758ce314822ce40a482370dae1b2c198829f045e3d82675ca41046e083c36b870919d64da49b381e899d71c2400d814c99c708ac11b4ccd8e160a6414d8296991f290402c8b3926aa04825e1c88b0f8f22143e34b7b80a202940b6818701f24bcc3bb4a4197863cbc5208ef5046e2dec08c92e296f72f0c7978a411dea052411b87071e4e323c6668eb7023a043c9ae83971e1208c41c48f3f16f63632666c237178608bc7974c8f820e3cbc36b86cb26ba0aa41984c4f807e019a5e7c6d70d960cba5e1c29f02921b5c365829d065d1d26414874896f73cec26d84e51e6a2c262f983f8948303340a482370e0e290419e92791612058c5bd83971416148c0678d7e96f7033411b8149148249e45848163060e3ca4383851d0a4a15a479e828d26a62974521854b14990a3614692ea96131b5c365811f022a3adc198822f159d290606686d7061e) (ReplayFast.packedGroup 6 0x14a438587070e122dec12a834904be10ac9238133085a1f9414e8f9b13664c1c155942900e209c49278685052a2dba4d9c4830556493a3f2c7070a5211241d392471f7215ac1cc844508960954096870b0e123dd45d682a11f361f949838fc700e209c490a82951e9e05940a989b28fcb086c0188051082a018439c88830fca14d41e24bad8e0e1114923842b025a1b4c3658709249e182424193071f8e01c490a84a527a605944fd940713f910b6099852904be2dec1a4848d08fe10b415589f18e0e11241d3856b088a0d2412a835f0e161c241508bad264648542c084a5052a0e544f88bc71a3a2d8c15c8cfc978f10342018fbe93e304b40b287091f323b8c7a4840313e12eb60288f791f3e3ef410d80310806018439b88810f064ce2216c7070a5211241d3844500d604b43848fc31cc64f647ef8403242a3d6c0b289f0826714a412f856b0ae215bc26d870708920e9c1cc84450896491c5bd817500d6014404d874b0e9e220443e8743100e1fbc3b0842d1f7200c40999423053a3e6c5d6930704e201ea5d6c415093d04ce12f87070a5211241d392470ad6111422583990ade136c5bd806b02ea014404d874b1102201c3a7887d0fde10b47dc80310e9a220c38f87430ae2068c3ff80191e3204cc277933b1f92107c24f442d80a22eb41f3840d08063efc2c08fbc84bf2dec1a481750a5201ac02893b10ade15ac26d85711fae097c7e293131e3602dc07d875d0ec6220443087730f2a10b41558fd909063f4490a8f51031e0e1c14e8f9c885b3c6c1af86d70d961c247bb833503460c841308c7d11b21a1410d8fd905423e7212fc52916f64ec47eb856b0ae20d240ba806b0e0e1c24244847d085a10c46918bc70556509c7ef875d0ec64854252888110c23d6c6a987730f2a0a740c7825f05723e9a5e3c7070e1215ac1af86d70d962f1c150933d28323e049898321066a31e25e3c35f0dae1b2c383870928524c4c19a8bc71a1a06641ca542986be1c1c3848fc71f3648547a78395282b0e1c6864fd78ad615c40ba805107be121423f933d1fa63f4490a8f5105420aac7ce8f7704360e1c0328fd7031d4ec60ba852900d6014404d874f10fa1d84a0a852b1f8a4c4c9d88f1aa84f15bc26d8051275e5062a12d22b1e39507602885cd2546086c111939aa8333f3c9898f248fff05d403587fea82b2dec035817500a2026c3a7887d0fde1d3444183490a5214ac2b7856b09b63f4ca0a83e69fa710342048fd30b023f42a0ac76900d6005429c8138a6f715c4251533986324a8297dc40d1fc12eb6028840907ce4dec24f4b7b82ea14a403587070e122dec2159247088a11242258025074e2eb47b982a3054e09ac14d826d2672493c7ba8f9b1f72120c10d8031260e4beca0e53398e0e491c246847f1f864f64a0280310e8e01ea7b9c70708920e9c215835f025a1c8c7c3848d08fe100c7ca8f8d26464854770816505423d1c1ca81531f060e1c4ff4bad8ade136c3838449074e0e649238051175a0a8c153829b01361d2c3a7888110fa1cdc3f794051ee6507c7ba4f7380a20f9c1f784030bb23dca5d6c70708920e6421580510e464ce45d64b7b82ea14a47f18b7b282a123499e848309124f0c9898fd105464f1490a85d506423d449ba829b1f3950560ba852900d6014404d874f10fa1fbc3b0941505463e2ca0c8f8926264ec4788541985460e845d6c0510ade15ac26d83e7081a10245d6541596f601ac0ba805101361d3c43e87610a52506c14d9415284614ac7e2931328323c6aa11c0511eea4c4c78793b1a76215baa10c05125fa03fc789541f8e9622043d287370e0e1c247cd821b283a09b413581a7270a3d92a0ec2c3058e0e1c34f8f4f242a3f1aa0ac06b02ea014404d874f10fa1e1c3a588810e6e0f7ca0a8f7704b23e7410d81fb000a0172a0ac06b00a2026c3a7887d0fde0e84a0a856f0ad6136c1f3840d08123dee7bd85811ef150561d0805101361d3c43e87ef2829506e035817500a2026c3a7887d0fde3e2c7b6941b1f124c4ca0c8f10a83701441d094158bb24c3698683ee96f714a47f1835f0dae1b2c38387091f2a3f641518f81282a4cf423e843126263f7c19a8f25242a2f1c05b83211eb631e409a8b7aa82b3e541518f8102ea01ac028809b0e9e21f43f794151f9e4c4c79294198ade02dc19084db030550561d09415081a10247f08fdf282f16042b5541580a24c341f3536f8e96220439b8f9505463e049c2936e9fc70aac0ba82a11fc64f6c98982a71eda3e0c788941384364fe619088d8a7b74cc49e8c48527c53f8e0ba806b00a2026c3a7887d0fde3f8c99893a98ade136c0ba806b26260a9c7b687ff1e214cc61538f889fc715bc26d856b00a24f8c1d083e7081a10241538bad9f1a16047c747ff816e0c840c145298da61b2c38387090ffe14a47f293f9248e3f2ca0b8fe31ed23ecc9988137053e3e8c1548009175a3df430485d9156d4cc67f2933105523df2998c48d00d601440d1829f0bb250549514f699fc601ac0ba83491ed13f8e04e80a927b53da67f294130e0e491c7e5848d00a2026c3a5874f110221f43a187370fde4f44a0c8fa31ed23f047ed932328063bb27e0c70b0e0e1c24248869f0d76355c3408d529ed3014404d874f10fa1fbc3a688830f224cc41f493a9041e089c00b839b1fc6))) (q (ReplayFast.packedGroup 6 0xfd42e683190401486e3a688830ed21d2c440873702ea04cc035805125220d240a0800324354cee21d933aa52304cc9b79291257d50663848fcb1f9e1c446a08349281f0a6c7c4540780a2026c3a588810e6e018400292a2a7b310ec38e53998e0e491c7d6813300d601443858399000e00541ce806102763ea41118215029e3ed47b185bf009e0a3423b83d8a6771c447ea530fa57e1c442b08495086a0a6c39152bf85363e42948c7111bc515963888564a437087c030452982ea01ac0288007275601847c482151b1a3d92176c13300d6014436986cb0e0e0f7c23f8409054218241768fb31ee23edc0bb85d901363a24742874b0e9e19e4440887d100e1fbc251854d13690bb6150840908fe04cc035812d00a21b5c365870702ea026c3a6874f0ea2220c43e88610ed21fbc41389b509b6486c2248023053614a4176521b8e9e21f43f7874d11061fec36583df0da6182423f813300d6486c9fb929104b2176421d9264a52304cc204870926de0d2468b521b87420f947ea8fd90e223a22691c4910b1a04cc3848fe51eb64dbc2bc9398936b0f7c1f383ed07320e8491982591fb11c7614d8f848a530cbc085443f82ea04cc0358015074205041a493e2826714a4099843f014a029c0548755053e2dea21fc71d05521c7421f81330e0e3eac92382ab26ee348a38ec9b5087e14a42b5856f0a8e486c948933b0e3a48542c092bf26264c3a9d8c773031d4dee05b93b6a57f1b2c36a8501020e4afa38ec675001201ac3838f791f3e3f1ca12821b248e05cc7e884890e3a0a947c6533b853e4a4690d8675087e04cc3838fab1a46491c9bb521b82663edc1568529026615bc2b589b5087e15c426d806b0e0e3dc47d58755248e4c4c153816b1f5a3c547c28d23086202dc0d193b70eba1d8c44088610ee61e540c4813504c126d609989b505563edc24182a91a453ef628d8500936b124421f85290ad615c42b784db02661c2c38489b51f6e120c691829f0d7600246a7931309da0a947de869f243605cc09b8f0f04362aea90dc69f090601ac028809b0e961d3c440887d100e1d842519423083e086c38e8f8e9f7b01ac0968f6f25aa3c4c05b831d0305353e248870b0d761b4c36587071eea3e6c304821b0d3e2cb2691c43f0a5215bc26d813300d601445d6cfab26263c5405b8173156f026c97680fa936b04cc150843f0e0e0ab47d589b5248e11f47d649b5887e14a42b7813300d601447b88fab1f2e086c98984ed1e2a3ec40b9841f252110fe294856f09b615ac099806b00a210fc4da82ab1f6e0aa42468d230eaa10340b5809b0e961d3c440887d0e6e1fbc02f800707cd26d621f8d4f07be04cc294806b00a21b4c3658709136a3edc304848d1aa61fbc43e874f013605ac09b8b7b0eaa00245d692151e8a176410d8ab6975b1b2c1ef86d30c121c2c7bc86bb0bb2097a4dac43f0a5215ac0998fbd1a9e10fc5d684850a5204cc096870b055a0a9c7d78f971f5a3e1499192151dca0a540b28f4b02a609c44da4bad887e14a42b58133175a3ef620682ad1a473ebc2c08fb0975b10fc6a785290ade136c0358051175a026c3a5874f110221f439b87ef07ce0e6400383a1246601847ce821b1eed2eb6099852902d60ab43aacfaf242a3d2a21fcd4f0a5215ac2b8856f09b604cc035805108fe102421f82ab1f6e0aa47cb869f0946202c407887d0fb61fbc3aa83ed013604dc7e0443f881211fc6a785290ad615c42b784db026601ac0288fbf1f6e2eb409b809b1a4610fa5d6c6cb07be1b4c3048bad1f793efe204847f00a20ab41538f851ee23e5c0d1821b1f7e0f9c1cc83a124663eb27dfc7070fd61fcc4408829100e1e2c25181fb0d32173434b4d4f853a353a7bdc51b0b21398e2e68e629a9f04cc294806b00a20a847db848d1a9e354c3f7887d0e9e026c0b58f7b053e3d2a7bdd215053e3eba6a9c48d07be15bc26d856b00a2354c1cc83a1246609647e983ec9aa712342b784db0ad601441f383ef081a17647bd4d4f82660a847db8d4f0bb20a7c7b84d4f80a214a42b784db0ad615c409983df05423edc2048d53087e123436586d30c1201ac6a78fbd891a4d0c731c3ed2436128a21fc48d07be1c1c3a5874f110221f440387ef093e0f9c1f6844b073210fc12c4d53881204cc1ef82a11f6e123436586d30c1214a42b585710ade136c035805107420f9c3f587ef110221f4403874f0946127c2178b351a9f04dc04d4b358d321c1c3848d550cfa097a596cb2d16621a0459a4b2f96562cb433c8b2e9a471d3c43e87ef0e962204403840900a20e849fa83e70bb2136c7b785690d3e4dea5d6c5d91f823dba12fc7092686353a099c5290dae1b2c383870906be04cc05280a7013a02a45bd8b6f0692097c14e9307175a48547a88f4f1e8a4c4c15083351e163d6c190863f18f12eb61af85470dae1b2c38387091fa248aca128f79066a0c841508c790c7e3f7a12fc5290266029404e80a9175a029c5bd8b6f06921b4c36587070e120f7c2b5829d0542097c9ec8609264611147a98f7908ce160c2ec8bc71a352eb677592151db5097e1ef86d30d961c1c38482a10c12097c90a8f511eb63d1431f940c84bf3f447ef863f04bd2dee7a492151f3d2dbe3f2921505363d1a3f2c29b1f1910b614d8f9484bf0f7c36986cb0e0e1c24a078f788267) (q (ReplayFast.packedGroup 6 0x4e3441f4fbf8bda50747ba487782ae124438584cf0d7e019432082a71f124f542f6841507ea0e947c344cf80d6014424880650c82026c3a688830ff61e443b4874b11021cdc0ab81330e0e1c2434b887706924ebc0a08d3f002a004c24b941d086a133a43bc065092219043838697054e4cc49ea85ed08423e4a320c67502ae04cc03580510e161c1c3848f971f3605d492382a71f3a0aac7c18dab1ede068c69e8d41283a026c32086971a761d3435f86e31106182c2ed8769107e050444280bb017221da032c49102ae04cc36986cb0e161c1c1ef8fbf0d760194154800b0c124f649c98f6f0bb2398e9a68e8480cb12440ab870b1f7e1aec204813300a2019415193a7252205d47b28fb70ade15ac34f93d909b615c473152919f7e0194151813302ae124438586bb274e102403580510e0e026c3a5874d1102220c40387fb25223edc7c2869f1f9212849dd8faca5233efc03282a300d6014404d874d11061e443b4874b1102201c39b813302ae124438586bb274e10249488349275d4a467ca869f1d1e128c38885710ad63e42032c49102ae1c2c7df86bb07be04cc03580510da61b2c3048065013605d47db93d91f2d01961ef86cb0da61824248870b0d7610243a5874f110221f439b87ef2522136c2b793d300ca4f6634f939280cb01440328f80a7a70f7c36586d30c123e5c7b78fa71f461c442ec8e889f7f0ab40ab82ab27a605d47b2856f0ad6136c2b88fbea7a71024035805127a6026c3a588810e6e348c9ec83491ee2019610d8064a7b304cc3848d169a4701ac028815701361d3444187690e96220439b8255026636ac69153d3a7a6102415393d580d6014404d874f10fa1e1c3a688830ed21d2c44087a50e6e04cc3838f6d1f0a086ca0380610b9a000c0028697028207e434c836105954f4e0ab82a71f054f167d6863f1d154ebe099806b00a21c240a08d3f0006004c03082b704b54e9e38387091b563e9c69e8d410cf234fa9cacfa309ce3c4a9c9c7071d1e3a2c3408e86a71f1a7c1178b16a6f73e5c9878fa6a6df3c4c7d081111df9055e14e8156a61f1c241a487111a814bee26d80511f1213dc9d78f10a4371c1c3848fcb1f223f949238349271e3f527b4c13300d63f947c88f691faa3f261d0843a9a671c246a08d390a9a34ca7b2c17502ee3eca773c05100c9154e440873700c9055e14f815685db154c04d415782661c1c0ab82ed05424ddc4da939485db0bb40ab813300d601447738fb30eaa05ac150856f136a136c04d8fab0e9e4c4c43e8f150ec24dea773c157026601ac028870702ee0a847db809b0e9a220c3b487fb136a3eac9238fad05363e1431f843b087200542a2813a936b3edc7b886d30d961c1c38483df0bb218247428d3b1d1219e414d8e871f0a0b4412b8bb282af0bb409986d70d961c1c0ba8157136a15ac15085711dce3be49239313066a4f149b38f650baa0c8466e868519b13d967ef9427242a1d747ad888127613be62b58133025a4cf47e39323242648542c081651f724f4c7e4841914253b9e2b58133025a1c241ef848d267a3f7c909858105362f1c93d8d16936b1c1c15092871fca123424493a72831055e0ba82ed00d601440ab82a101361d3c43e87ef0ec226d46a9942302ae0bb40ba806b00a204cc150809b0e9e21f43f78761136a354c3a588810ee61cdc2b585710ade136c2a386d70d961ffca1292151dce4c4c19a8f0b26ce063a773cf4f03124e140a781531eca0a3477349b58ade136c2b580511fbe509c2c092fb1369055e09987090542486c0ba806b00a20bb4150809b0ea2218441381330e0e1c240ab83df248e4c3c9b783491a7a3be46a0536fa57e05d415081330da61b2c38885650ac2136c2b8829b27254c3e0ba806b00a2026c3a688830ff61e443b4813326de493c1a481a3275610d409e825b089601d40a7826d010e3bc20abc1330da61b2c38486092832055c2ec8d3b1d120d24946c711257d055e3a688830f221da40ba813300d64dbc1a481a3027a050412d928d016a09b4783815725863bc25d6c7110aca3a241f18de28a534eac09e854508690bb698785291ee20bb4099806b00a215bc2b582a109b615c47db8bad0da61b2c38383df08124a442ec86090fd63a2474288810cf2201c25153998fda4cee44187fa8a5314a4987c47f090611f4150924e8a5305d4176813300d60144383856f09b60a8404d874d0e9e220c43e87690f221fec3f78761252214a4a139423248e4c4c3ff93cf0536506a294c56f09b60a84035817500a2026c3a7887d0fde4a443a688830ff61e443b4874b1102201c39b856b0ae21c1c7ba8fcf0ffe3c642778fc9083e127c2258529088a3f12294c13300d614a421d940ea523014420489b49a470504001805e85db1244099806b00a21c1c17692651a463ecc7b88fab02ee491c7d682a11f6e026c3a5874d0e9e2204441887d0e6e1da43fd876127b20e6400a9399083e0fcc7d884db09e203ec78a52658e0e120423e93089a470bb4099870905425064691921b9efa3e043888d4106924992691c707248e01ac0ba805101361d3444187fb02661c2490d841f25224c3c1a48d41267605d403581330e9a220c3b48d2327aa04547f0530f8ea22184413874d11061fec0ba813300d64c3c9b7529180d605d4028809b0e9e21f43c38399002e) (ReplayFast.packedGroup 6 0x1d2c44087370a520f7c2b28d2306923dc47db821b0bb24b9a691c6cb0da618240ab813300d61c1c3848d3d1a82050409e8d3b002602d40a7868104b63c1ca02826d04e201345d6c0811de11596365843f0da60f7c30480650eae14a4099806b00a21c1c38485651ee23e147db821b0bb23a149518e89033a19e4320c26b04da4c9a2b2c13300ca10fc36586d307be18243ab806b00a2026c3a88861104e1d3c43e87ef0aca3e046a98bad1ef915960998065087e1b2c36983df0c121d5c035805101361d3c43e87870e9622043d285290e0e1c2410d8d230aca1a6499382cb04da4d9c1358315033a07e22b2c6cb0da60f7c30481330e0e15942ec8e6327251596099815700ca15941ef806b00a2026c3a688830ff61d2c4408737280a484c7ec83a10c81348e1ef87091f2a4b842ec8d3b06da3a222b2c6cb0da60f7c304870b0e0e3de435d8fdf0bb2398c743443f80ca1d5c294815700d60144383843f0aca026c3a588810e6e353c6918fab1ee2086c0d1941d0d2e485c3558fa926e23ed2691c06b00a2026c3a688830f221da4294815702661c241a48d41028204f4009814f04b609b4138826f1a46208e028809b0e9e21f43c3874b11021e94383821b254250741b388229a9f01943ab806b00a2055c2b2809b0e9e21f43c3874b11021e9421f852902661c1c7bc8faf0436068c950941d062a1a5c9b393a28acb159443bc2a71f0915962b280650eae10fc294813300d6014436b86cb01361d2c44087a5054e1c8c7b6821b10ee1a6469fc2cb065e4d9a43bc06b00a2026c3a688830ff6055c09987070d2e50742558017254d1d5e0ba816b0eaa3d9221fc43f0eae14a4099806b00a2026c3a688830ed21e4443b8f710692050409e8013029e096c136827104de348e76f92eb1eb921de3a7887d0f0e1d2c44087a500a21c1c10d92a125ce0c542e685d30d2e1a6435582cb26ce3ed23abc15700ca04cc36b86cb0e123ebc1a4832f07224d9c682443f8a5204cc03580510aca0a9c7c2817501364f543a6840f0806220c7c98f870ed21fec3559213087e4f8c320c435089612aa2b2c06527c914a6032815702661c1c7cf85290aca3e9c15480091ede190405c82a51f0618fc10f8b148c830aa47b78fa70da61b2c38587070e120f7c2ec86091d0a34ec98882550c7e095c7ce8bb326460a522b2c2ad0a5301940ab8f9f026601ac0288f9702ea14a47d3809b0e9a1d3c3a88753110621f443088290ed21e443fd8761104e218c3208f9b0172159415193cd1f0515967cb8fa702ea04cc7b78fbf1f4615862b2871109b615842b884ad0d321a2c2e683f88c83055c7cb817500d60144294809b0e9e21f43f7874d11061fec0328f9f026619041518f831a464dec2068f69282e3e82320cfa71aa64f4a294c1571f2e05d4099806b00a2026c3a688830ed21e443fd864101720a9c7c18dab0a5119060ab8f9702ea04cc03582a71f0636ac6918141081a02d405b936e80cb04cc36b86cb0e0e1c24032847f090611f4932924f13660ab43ab924726263eb47bb86411fc51d5e241847f08fa493c93281330e0e1c247d58fc508920a9c7b983a706923ee420a8d168c830cd478d84cf86920c8463840b98e0e4c52032c49102ae04cc38580b90d76133c0058009271e01940ab80b9099e0aa400580091a9e124438586bb00d604b40288641013605dc98c92d48c831d3444187fb26221c1c9238f9d026601ac31f84391d16125c6f044cf8922055c38580b90d760194099806b00a21c2432084cf05464e9c0ba809b0e9e21f43b087570d3e4d3469f921b06924bec2b747578172133c151806b00a204cc032849102ae1c2c35d8641274e05d404d874d11061fec3c887690e96220439b812d0e1249ea267c6410922055c38580b90d76019409988770eae05d40b984cf1ec91d5e05c86410922055c38586bb00ca04cc03580510e0e1c249dd8fb71ee24e9c34f93d90436173499392a304da1d5a9ddc0b900d6014404d874f10fa1d843a588810f4a190424881570e161aec03281330e124eec34f934d1d1e34fc1b282cb0436508c7be53bb817201ac028809b0e96220439b813300ca12440ab870b0d76190443b924f1f02086c9d58061083e10547f08fc3074a0fcc9d7c4db09e21ffc79253ab80d6014404d874d11061fec3b481330052001c0018005005610d409d93bb1de2112c0a7826d01114e9e3838fb71f563e1434f9247278949ee9278f9524f64eac9d393aea77701ac028809b0e9e21f43c3813304364a5c0fc831526cd4e9e69f849708694d3634f87111d1d21de36986cb1f9e18249ec46418922055c38580b90d760194099806b00a21c1c7cb8f9b1f4e4e9c0ba82a301363dbc3a7887d0ec23efc7d187110c8221da7dfc56f09ee136ca10487782ea01ac028809b0ea620a4431875110c2209c09987110ac21a2c24d8de28c833a3433b8e8e81730ab41558065017205d40b98f651f56133e9898f1481730194248864102ae04cc03580510e0e02e47d58f71248e0a9c10d8fad1f0a026c0d1874d283a220c34b87690ff61a64993826d04e209bc7728f63008e0214040844b029e10e412b813c81731244032867502ae04cc03580510e161c1c384809b0e9a220c3b484cf0d7e182c43b83491a7a35040a08013017602e47df8d3b0b2e1b8c998c5db2523))))) (q (q (q (ReplayFast.packedGroup 6 0x29404e80a91ea63bac96b8f3882af0f9c099ca390e6d01960bc817d1e422ce479e405b8e0e04cc03280a70152055c21693f31f3e4c8c9f582ad001600241528f830c7e016c58a442d853e055e03280a9014e0294099843b085a055c5bd937b1f45055e14e842d02660194053809d015210ec2b080a50da61b2c38381571dca3edc9918fad0c7e3a3431a8b15059e0b541698bb51d16366433e838b1d0a1f7c30087e10c1621cc9054635885a10ec7db813300ca029c04e80a90ac23b949918fad0c7e1c1c02dc05b1bc1145e7b88fb70da61b2c38386091f56176474241578e1204cc21683490dae1b2c0ab87e5156510b60998065014e02a421d80a50e0e10b45bd8f971f4e3e0c7d182a30e223dbc9e98e8d1f361d4c58c89f1242e3a247cc85d10cee3e94747863507f2378c741841907823e8428b8e3893e30194053842d1f2e10ec7d380a9014a2dec7d18711026615849f98f8305461d4c58c8f490da61b2c300862f095a12ac6f1858708da3e8420c8f98885b1c7414e8065014a02a45b7843b085a04cc36b86cb257e1c443a98b190fcb0b4c1978d228ea70194099805b1bc5159636986cb07be1764304928d1d11158636986cb0e0e1c247cf8faf1fbe1f941a48d3d1a8218fc3408fd11a76491c14e860888770a8403280a702663e5c50982ab179d055e03281330e12016c68b40658266055c21d80650ac2002c15480090a5212342ea82a52786086c2b24561855a019221fcf9d090e3e8a032c43b02ae04cc3838709087e1d4c94385290ac201941a48d3d1a821a147f29215072a3d6c1c38d0480cb10ec3a9928700ca1c1c9bb8fb71f66491c2468ef88ea70aac589843f0876026402889f11a9e4e5c7b88fb31f56086c2b784f709b63c5405b93b70eba1d8c44088610e6e1e2402e92e7006217343a94d4f8266055c69fcbcf14270e4469149f19a7e2c4c21f843b00ca04cc0968485091627c47d98fad0ad61d5490a9323242616040b28ee5178e054c50949f18876122c242806502ae04cc1a48d4f13e23f5a6a7c2550e161c247ea9323052a3bb41388b689a7f10fc21d806502661b5c36587070e123ebc15583491ef234fc7e392471fa2121ca12922b06420cd46384d3f88760aac032848509163f444f88fda96270aac0ab8f9700ca3e7c21f843b02661b5c3658b131f3602e42438fa3242a4c4c1ca83351a474d9c9c34b13887601940ab848509163e744f88fa2887f10ec032815702661b5c3658707087e4a1c29485610e5a123424493c305461fec90a8ef9072a4d949239313066a3eb44dbc387270d1fee38393088e5b1b5c3658fb71f2a3f941519215072a3d6c1c3832f270d158621d928700ca1c1c7ef8fdb091a122477c92471fa114a698b8fa6887f10ec1538f85087e1c8c21584871fc63e4221fc48b27a23dcc7c8443b82ae04cc294843b087e002c15480090ac208bc2b2c05100b21b4c36587070e122acc58c8b150d02095c31f8679162626ec92386088ac3055c21d843f055200240058529026601ac09680510da61b2c38382a51eda086c58c8b150d0219e4589860907be1c8c7ee92c7013626dc993443f855a10ee2948065026601ac02887070eae10fc151809b0e9a220c3b487910ff615842b28d230e5a3edc7d592471f5a18fc21d8439002a005c225813b04ba053c1368271010e3b92396c75700d61c1c38483491a7a050409e8013016a02dc0a7825b04da09c413793070e5a4f3c987863f24364c4c7e24d238aca1584032875700d60144294809b0e9a220c3fd874b11021d0c09987071a463ebc7db8fc91f5a4c8ca018ee49a4715942b080650eae01ac0288529087e0a8c04d874f10fa1fbc3a688830ff61e443b481330e0e1c241a48d3d1a82050409e8015002602d40a7825b04da09c4137872d261e1a049868f688e5b3c1c7788f6b009602022b2c56100ca1d5c03580510a52055c21f82a301361d2c44087a502663e547c2870707220e0c1178d991b3a19e41654561855610fe03287570a5204cc03580510e0e10fc04d874b0e9a1d3c440888310fa1cdc3b487910ff61e1c2b285610e5a3eac7b88fb7248e086c7d692e7087617341ce8753a42e3ea2396c13300ca1d5c03587070e120d2469e81410026096c13893070ea61cb47c0475380ca1d5c0358133069205040018051043601722b0c56500ca1d5c035805101361d4443088270e9a220c3fd874b11021cdc29481330e0e15847d78fab1ee23e14923821b1f5a1d4c90b8fa900620e7403084350832112c1fc8fb10952136c27685710abe3eca3a9c09b0e9a220c3fd87070e121734951819d002e09ac21a826d08964c9c34c84aa8ac31594032875700d6014421f809b0ea620a4431875110c2209c3a7887d0ec204cc6918f811eea508c7bc85611ef9348e2b280650eae01ac028843f01361d2c44087a50a52055c09987070e12086c6a78d230b9a354c69f8e631d1a19dc993826d07ea00941354e638e0e1c24340867d1a7a0d941654d3f84361d2c44087a50dae1b2c383941f1f961c4474686771a7d354e294821b00d6014404d874b11021cdc9278fcf2756485c0308fc308320fe49d78fe09a9f10fc0ab82ae9a47026c3a588810f4a1c1c38482ed25460c540ce936704d609b4161456580ca1d5c0358051087e026c3a7887d0f0e1d3444187910ed2) (q (ReplayFast.packedGroup 6 0x4e1402e8f29005200c40d38027074a3cca18fc09305a2016c04b831f05462dec59c8d5313e22dec384814d017e0f7c99e805106de10fc7c58f0100da00b404d874b11021cdc02f8fd30ad510fe384814d01622ce402d809700a201bc216809b0e9e21f43b093df0add0dbe5bd8709029a02c459c83df267a016c04b805106de01bc04d874f10fa1d84216843f0c7e4f7407d443f80a24ef47c8442d8fca3c921b7c0511f163c6c7ea806d09ce2ada191cf9d1f0618fc7d3431f87be024c168831f167236341688093063e1b2c59c83df0daa154c04982d1063e2ce46a98709029a02c41ef933d00a210fc04d874f10fa1d84395809305a20c7c59c843f0e12053405886d70d960cd46a983df267a0c8c1b7937304da10b221fc6d50d960f7c28286d30c1201bc7ec8f1b1faa0964273896a885b086c1ef86cb0da618240288d17252e4c9c2ec934306c20bb21b7cf9d25fa3c4c9ca806f03050c8e18f8b391aa60f7c99e80511a9e10ec1918f9d00da068c12c93ec863f0f7c36586d30c124cf402d870b1e823cbc79b8f2b0bb20c7c0b780651e4e485435d8f3904be1a7c1b78eac863f1764037805b1e5e086c053805106320bb2049c2ab085a0b4402d870910462ce4960814d029e02fc153831f012605e40be816f00ca36347898ef31e223c2c2b784ed005a4b5c90a8f1f1dae5094138841f1afd0c7e168842d10462ce46a98709029a02fc15380b100a210fc2b784db1a823db47878f7700da03ec3ae87631102218439b8751063e026a6a0c2d1085a208c59c8d530e1205340118d411cda086c1fa8e869cdb0fd47cd4d41887e15bc26d82d1085a208c59c8d530e12053405f82a7016201442e68d41043639b4973806d03461e2ca0e88290e7e1d9418f8f1b0642040218fc6d70d960cd4168805b012e11f4218831f1a4648541ca4d4185a24bf4789939b0446236221fc2d1085a208c6a98709029a0a9c0118051087e3dbc7b68f750e1e3df403683f526b217b404d8f7f0e9608cc95e443f85a210b44118b391aa61c240a682a70162008c21f821b1cda3a1c1fa8d4127f23c6a743d3f91e3135060d1806d00a21734a0e92e7090e1e2c790882906424c0221fc2d11f3a3e6c97e8f13087e01bc0c18d4109b60fea742d4131e3139b69fc8f109a833e0c21f81a32839208e02d8f2f1e6e3cd479580a70436208c2b784f71e1205e49fc482380b60a9c79681a3012e01bc797821b014e0144383870900ca3cf4982941d10461a5c34c932704ae149c6a0442d85560f7c2168b391b1a0b446a982a71a9e3e74731cf7728263c6a6c6c05b0d961b540bc816f00ca3c2c2b7856b0b0614026a9c0a5014e49649f94d4f874212140378709029a02c459c805101361d2c3a6874f1102220c43e87370e3e1d843c38bcf1a9e1cae787872b01f5353e384814d017e02c459c8051034600640168efd1de6086c19092a0979f1c240a680bf1f063bec5c98f6c8aa715bc7de856a885b016c79b82ab07421214168805b1e5e029c36b86cb1e56086c216856f0ad6154c79d84ef0b02160c78483351e720e54793832108120e1c63f45538ade136c028840d07ce154c3f5442d80b63cac10d82a71e5a068c242806f014e025c02887070e12019479e809b27e24a8c3a5874f1e7e1734440887d0d2e1e9440387870d321aac16382cb03f23ce412b8367081212842178d40863f10b47bc8f0317263e7a168c05b012e1c1c38482a105a23cc47db814d00460c7c31f871d88923eb218fc71d05a30a7402d87070e120c7c16892470fc7112479a802302990b4618f82a100b6025c02886d70d961c245e78b39029a0cd401180b105360b442b784db1626353c31f8f771f8a3c6c0d183210fc603f26a7cb391f163c440bc84b2962701447928f951f023f3c0bc83210346284c3f1c76310c21e2410086358b9a0fd2168c29b0e1205340588b3900b6025c0288065064612cc39187fb1eee3c6c0d18711064231f407c82570ec62d7c43082d10f1233ec33b820089671c240a680b11672016c04b805100de122431f8f6d1e220c8407c876310c21d4404d80a5013a3d1c96b8ee08647016c0328709029a02c459c80511f2a3f94509806d250e1d8c43087510c6a026a18fc2a100b601443838b130ade136c6a7842b088a1124225802307320e9c93e8f331e823cac4018031080612341f787eb0fda1fcc440888310521f8c38f878b078e0f1414d805b012e165402892dd1e5a068c973930b0032088c10a8323063e12cc98d4d4f962615bc26d856b07be0a8436586d51a9e2ce47de4d4f87be4cf402d80511e823cac79b8b7b0bb20e846c683ef1e521fcc0cf821510521e2c0fd4b138d960a8436983df0c12016c028870700ca2c4c215844900460e641d3927d1e663d0479e88030806123438883e9132a1fbc43e874f0136027421693231db12c4e36582a10da60f7c304805b012e1b5c36a933d179e2ce419a8505053610ec0368d170c7e09647ea8f1b0e222c4a68bc709029a02c459c805b00ca3c949ee8f810642060c31ac0a5013a18d25e7c29b16f7016c9da4b6f80da060a589c4e71cd910ee36586d307be18247c885610875284e0288f250ea63e024f8c1791e4a3c6c3f2c63f1e211d4e19080f88c6b3d6c96b8ef08ac33e542ec8f6c88773e547b68f110e220c8467a442d80b6) (ReplayFast.packedGroup 6 0x6643848c711a663df41908f20812f1b5c365833500b61c2475e8eb51d864864267409381260a842b2813b0226024c150856505a24c4c1ef813b0e0e12cc7d68f4b27823edc31f92c9012e290c0a98ee489674c4c1ef85650966140c9c887fa8a070d243838709275912ce1a4931307be1c247ad93c72592025c4fa81531de10b4609d81130d961b4c304813b0e0e1c241688fad1ee23eac7db89b50bb218fc28142d18d961b4c304870906920b447bb8fc51fb24ff42ec871104be3f5416b856f1a160d9c0838c7685a30d2436586d30c121c1c384831f0ad615bc277859105a212cc31f8d4d1d523dd42e78f7e89671b2c36986090e123e047e78fe11fce102c2e98d1a863f0d243838709063e18fc6aa871128210c7e36586d30c123f3c7f2852d063e0b442c684b31fbd15969b18a408a07353409a92c914a912ce3848349261e34e42bc8f5a887f18fca08431f8e120d249878d3b1f02174c7f342d184921ad4942863a8277016c36986cb0e0e1c2475e8ec31d923b4c1a4863f1a7a48649898609281a3b1a091c05b1d7202b4765409380b63afc0898f8b05423e542448f6d00aa016c75f8f2d25ba3d1c049809b013e3b8404bc03d2592019c167934681273e542448f6d00aa1d3c43e87ef01264c4c2b78f8909b60e842b083ee81271d4443088270e9a220c3b48f9509123db47c28f910a5a2c7c09d8565002a4ee203cc25b0026068c0a08f770a5a3df202dc07905521c1c38482d1255a01e402d8093054a3cb2049c09300b63cbc795821b0e0e0b449238f350856048c04c808f00f2025c02886d30d9610fc00580090c12200c91e8a7125ce023496f932308123ce2168c079054a1c24168814d0036008459c809300f2016c04b843f00160024191831f25ae023439a8edd03d20c04259863f04e23ba2259c709029a02c4960814f26aa024c091808f1df62f3c01680d0863f048c02d8097269e18fc9a8412380f20c7c1548122863f12cc03c4123863e1c1c38492ad063e024c383924700f2016c0288f2b1e6a3cbc10d8123001612342ec82a527390c7e03c82a900f20c7c259c4b3053e354a259c0a700f2016c567431f80f20a9418f809300f2016c04b805100b21c2421f800b00120c8c24684890baa1a0c33d86850e46086c55e8257137510fe1568078863f01e4152831f00da01bc7c5431f80b6025c049807905a20a94156832300161b14028809b0e96220439b8bcf0c7e4ffc7bb42d180f20a941568b7a81270a7c03cc05b0e0e1c240498f31029a008c38e805b0126025c03c81579ee202e61518f850c7e0aac7db407980de016c04988b91e621c240a680bf1dfe4b040a782d11aa61f147cb8b930e72220c3a280b902f605b47d98f4b0eaa4b5c772845100f102e616880931f2e016c45c8f310e12053405f8eff1aa62e4c39b88810eba1d2c03780b100a2026c07d848709b615bc7d9409385a2016c02887070126491c05c82a30556055c047809902de01942b7856b246611146c684db07320e9c2258b3909de3cbc79a8f411e4e2f1c2c283e71e721fac281843e82af1c1c923805b0e121f8c383870902ae4ab418f443f88120dbe34f84a0863f016c0288f2f1e124b747a080a7091a026c3a7887d0fde48cc1cc83a71e66100c1f384db09ce22420abc05b00a22ce479792dd1e82029c246809b0e96220439b9233074e4eca05cc7070126491c168805b00a202e4047809900ca15bc9198d8d09b60e641d38b3909de3ccc7978f351e562f1c018821b02ae018205cc2d10e0e024c923842b00b60c7c05c8f351eea029c59c8e84863f0b4404987070e124ab4091842b00b601447a08f2f1e56200c24680a7043648cc1d38f330806501c96f800f03f5048e383924700b60144153923300460e9c93e8f331e5e3cd479592dd1e5a00c420180a70436018439b88810e961e0c04d92e708fe17342e98f390d2e1aac79f409380b6025c049836f05462dec59c89f101260dbc1518b7b0e12053405f80b100460b446a98b39063e014402c843f1f8a3c6c7c5806d0966026c4d992871fa2048c7ea44b380a21d3c43e8761096510fe049836f05462dec384814d017e02c401182d11aa62ce402d809706460c7c028805900de10fc04d933d090e122423e8fe51fbe048e2b7921509da048a21fc05b012e0a8c21680510e9e21f43b0843f0c7e3e24259c0fb09b60fca21fc74f10fa1d843a588810e6e01447838fcf005a017407d823309b63f9c2f983f686df0c7c04982d100b60dbc59c92c1087e05e40b780650eb63c2a21fc2d101260c7c1b78d53167210fc73180b8887f024c168831f06de2ce436b86cb066a016c04b843f04aa12cc2948487091210c423e872d1fbd12ce9b9826d00de1c240a680b12582053c6a98b3900a2026c3a5874f110221f43a187370ec2284c25986410e1e01dc76f805d050e4d5a320c06f00a2026c3a7887d0f0e1d2c44087a50e8609b402d809704360b1c94b867726ce4a8c0ff842f000a067c190807b1e1a0a1c76b44b380a23c4c3a98f6e887f1c240a680b100462ce42598b1286df016c7a08b7b1e5e3cdc79a8f2b00de12241b7817900ca4c4c784436f8436029c02d809700a21c1c384809b0e961d3c440887d0e6e1e1c1b78f0906420bb40fc8677033a19021b7c21b014e016c1b780bd17263bd21b7c05b00a2))) (q (ReplayFast.packedGroup 6 0x1d2282c03d04b718bc033407580e61b5c365870900ea3e747c58349065e0e449fd82598706319a09cc0af0902026a04bc61324a101e67c58f9d0e161c249f4407580e601d404b921504b6141428b85531a7e14141a4921502ea14b403c88830fa20e0c90a81752706044c12c407980d61da43c8813900f1154e90a807300b6486469f4517869201cc0ba806b0e161c1c38482950aa609c40508b69118e2db429684311efa026c0d192ce8a0b485428b425ba42a141204bc07302ea01ac3838709072a025c7b68f6f1e8a0d241c380ab121a343468284310a5a026c7be874b0ad622042b893b0812f01cc1ca807502ea01ac02a80970ad615bc2b8858109b6096c2ea834903461904387803d1a7e1c747aa83830e0e1c24686842f19fe11b42528f4d0d2e33f420b83ff1eb217b47a7471d80aa1c1c384838701563434217843119fe129434b80670b9a083c951470f8b02016c38387091d723b346d883871a1a3414217843119fe1ffc2368eb51d8a33f498983ff1d8d1906039807500aa025c1ca856f0ad615c412d85d5069216047a48fa11a7e0e1438387091a1a10bc67f846d094a3e6434b8cfd082e0ffc9cd45d58ad616042b883950e0e1c247c18f471f1e0e1c0558d3f0baa3434217843119fe4ea42368f891f0e0ffc67e45d582ea01ac36b86cb026a06343bc88610ea2026c21893db197e0b46989833484b7136c02a817500d61c2c3838709052a05942ea834903461904168870f1db609c40508b6d04b610c499f470f8e1e0d2416881650e0e1c241c380ab16c234344f7827108624d4c3ff810f1dad1c3e02d87091d724f9c758464186921c247a48ee302a60e144f745d582ea01ac3838f831dc23d1c0a980a1070e06345058a050ef210c45a3413d8ea2026a04bc05500e60e540ba806b0e0e1c2404b813d0692145c69f852d1eae0e1c0558d0d0862026c3a888610faa175228bc5171f4504f6038849127ae34fa04bc70b0e120a540b28097069204f4168852d1eae4f9c77642d18e1234145b4838704e23b6a09ec7091e923b8c7d181530a5a27d204bcf831dc23d1c7c88153070e14b4502407580e61b2c03a8097027a15ac2c18700827b145c7be409780ea3db41a480731ede1c241ca8f45070e341429682d11ef901d6039809700ea04f42b5858324f1175618c93828ac311f494c413d80aa05d409e85050692068c28b8fdb08fa01ac7d180af01361d3444187690f22096c09cc26d268e4b0c0a78f05016a04e2282c5171f2104f63858709052a11dc09e83490aa614147cf8fdb04e214b45b445539dda145e2968d3e8a0b1c242288b651a4209c42968fa2827b1b5c36587091dc23e447c6852d08a2348470c836d065e32aa03ac073012e0e5403a813d05a315ac7bd856e827b01540ba806b05a20d240d185050e9a220c3b4879104b609b49a38fbb029e04f409c80b7279114162678f9f1ea63f6c0559332899f11f404d80af015a3d22168c58d1f063d1c7c88f8d070e14b42bc8d9280eb01cc1ca86d70d961c2c23b816500ea15ac2b7859109de0cd416840758e160a54384858d0a0a0d24267852d13ea348469c8d0516d201d40c28eda8a0b16347c18ee11e8e3e447c68451070e15e46b8409782ea01ac02d8ebd1d963afc7608055015e11f41a481a301361d343a8888310c21da43c887d504b609b4138826f1d623aec023809725863acc04080b5029e04e204bc34902ea016c75c8097070e15ac2b793830b220c842778eb48a0718fc97142d18e161c2423b81650a060d24049850506423de47a282d11dbd14163848f0b1e3a0b4476b45039f1a3d1c7b68ee11e2211440a9832113b5133e3848eed1eae3f6c168c15308a227ca04bc58d00b61c2490c8ecf1d963ae42bc8d3881271c1c3848c7918e210bc6354073853601ca03dd26300f501ce36986cb0e0e1c2403982a10aca05d40b98f651f5a3dc47c28fb71e2a4c4c31f86091f56145c2ec81371a9901ce96e86d70d96024c19a82a10aca0b4404b80731f5a3dc47db8f150c7e0c7405b805500b63b0c1ef87070e1231e466c8135278227a42b7934109b604043b188610f124a84259c20f00cd01ce36b86cb066a1c1c384834900e63ddc78d8fd900aa068c05b832118fa31e438886811faa08042b7878b09b620a43b2810080e71b5c365833500e60c7e18c831e84b314b49e483211ef901ce1a487070e1223dc6388c79086214b4216863f086602dc7c08fe5034615bc26d87ff02021d8c3b0886110fa1c943ca876b0032096c09c802900e609b40a78bac812f0b4415086d70d96024c19a86d30e0e182404b8fad1ee23eac7db8f150bb218fc67840978d960a84369860905a2159436b8093066a1c241a480971eee3c6c7ec8259064231da04bc2d10542159404980970d961b542a9443f93aa0d9c4f7431f86363c3a09dc24900cd025e1a486d70d960cd436a8505012e0c7c09d852d087e3f92168c2a10aca1b5c3658093066a016c75f8f851f163db47888f9500aa02dc190848905a20f7c259856f09b61ffc080876310c21e2426792151e8e027c770803d00ce48841078f5f033e07e2267c56f09da15ac02d8ebf0da61b2c3858f8d0b22028c770803d099e11cc90b806704921802267c03d032a020a259cf91277e1c4466e42d18da61b2c7c486090ac214ac66b413b9a46) (q (ReplayFast.packedGroup 6 0x24c1908f6d0c7e3e0212dc385257509663848f0f1e160e1418c8c6704ae2d3209cc42f02720c6c049c09319010626020922082733c3c78583850632320203ac05300aa3c3a032c12d0292016c76482a11da618fc14d8ebe806b019415180350556159201ac065054600d47d68f85053a04e41558fb70c7e01d209cc03500ca0a747cb82a31f0a3eb4385870705563edc31f81391ec60a4c137822514e504e602d92ff1d8500d60c48349027200d403282a30dae1b2c384825b05a2044c19882ab0646141428182591e3514163848f2507060c6c6334259a6d60962168c1390721096e09c803500ca0a8c155805b1d823b243858ed30e4a485435d872a831300d402d806505463afc36585d480f3039440f403580ca0a8c02d870b0e0e04e401a8ec31f5a3e5c7c282ab1f6e18fc03a8067007e010401e934105263b749a989bc80eb3edc1518f851f2e016c761870b0e0e090411c86b91f6a3d8c149869d04de2f3201ac139072a0194151805b0e161c1c38480351d923e747a88f8b00f20e1c1a4803d1a2234341558fd90cf21a046878d0b04b61ae201ac139072a019415186d70d961c2c38481890a2e14ac2a9834905a200d4033824104721ae414984ab00ea4d1c96483310646140c7ad85ff1ed501d6151870b0e4611e42818207242d00d6032813905460e540c485170aa60d24168933d006a1c2c282823905264d1c0b180750d961b54964811d0a0215ba2ffc26f16c114163878188806b0d240ba82a325ba1b4c3658067041e090411c85ff0a0a00d4391c70b052a1c247d38f5b1dba2d8238ec1a503d9154e0ba839505464b743858f831f2a3d1c24480ab070e154c01e8067041e090411c86b91f261a7449993a08aa73d1c0b285531dc114ae0328139072a062429586cb04821bfa01ac0350c7e2cd2295c06502720e540c482a30a2e14ac387c34905a2019a295c70b0d763e0c7ca8f471f1a0e1c34f852b1b35145e1558064806b00d428b8f4901423b6a28bc0ab013e3b8a282c70900ae24349778f9a806b026c3a588810e8614147a48f611dc6054c01a827300ed141676e932685a31c2c3838709007e00f49a0804326a611e44fa89f9085e27ca0c4c2a300b63b04155851682730a74032407580ea3d5c7c88349070a1c7203ac52d00ea0d24987871d070a3d6a03acf951e8e1c441c28d9c80e74cfc13040658dae1b2c385807300ea3cc479b8f2f0312019490a81391e821aec19783910ea904e679792151e72016c75b8f2b00aa01bc79882d10ac205e40898f0880cb062403a8f2b1e6e01bc0398f311e5e1b5c3658f3d00ca3d043888391065e0e0c3a940659e7a016c75b8f2f1e563cc436b86cb0daa01941c8832f1a7e0e0c18c8c930aae152c6428c890b0e044c27f40659e7a3cc40328f2b00aa3cbc79c813905a31d3c43e87871e560154798935d06324a843ad418980ea3cac02a8f3700de01cc7988f2f14821c1c38483951e4e05bc1c380ab0e460b442b28f410912026c3a588810f4a062494b936d04da19dc135819d25450b467988f2b14821b5c3658505090a10c479a82d1136d1416055816f00de141434c81890e1d1416055816f00aa026c3a888610faa1d2c44087a5070e4db497285050eb70a9c7964505843a3cfc02d8eb714821c2412b827106e6343c76c81f70a0a342a391c07300ea3cbc79380ab1e620e1c0b783951e56015479b806f0dae1b2c38387091e7a4c1404d874b0e9e220443e87a50f0e0cbc9ae831926da319c64982ed0d32502c2e686971e811c3e02a87070d2e0a9c2e6939c8313016c75b8211043a3ca490f8f3e80eb01d40c486cb00b63b0c2eac11f0e01062603a8f7100e63e5c02a8fad00d63d2c0b580ab03123edc9bb809b0e9622043b987a50712086416586990d3e3ebc32084ac83133e5c7a580ab02d60e547b8805500d60e2410c87231f66175404d84851f5606240d1887683130154387869903111756055874b11021e9416585d510ed1c8e03587070e12121c29692971a0a366412b8876831302ac0b5805b1d8615ac2b793130ae2136c78a80b701f61d7444087730f4a0624163814f02a609b49a38ee48e1f05ac02a87070d2e17342b7931303f6136c78a878b016e20a43b280fa8bab1d3c43e87870e9622043b980ab02d61754320856a8bab01543838699057a1a5c2e692e680eb01ac039805b02ea01d43878723242a17547648f771f3a3f647e88055090602bc04d874f10fa1d840898f1b27f633aa3aac3830eb61a7c3aa8f788eb71c246878db506da32423aac9ad0cf21d4e18c8c928127024c1b28cb28a071c1c38483490a051cb66798681263d1cae02d87070e123afc76583490c7e2bc2391c07500e61b5c36587230baa3e747ec8fd50e220cbc9fd838319251c9602d8ebf24324c3c767472380e60e42191c7070e120c8c6d592e28e3b1c1c3848d051a1a14b431f8fe48e1f01cc1ca807502ea01ac02d85d51d923ddc7ce8fd91ea201541c380ab0e1e3f5438e80710ad619043bc88610ea21eac04d875f1b66083c9b6471d9f3a3d44055806b0e0e3ba40b28153141e282c2b586850ae22d6a387cf511fb205d40358709250e1c4404d8d9d1a221d2c09a88810ee6061a320c571031d1756039852b1a7d154e0a9852b1409145e02d87070e123b4c75f8eb90c7e0d24a0a4075854e) (ReplayFast.packedGroup 6 0x5021f5c05707d50fa602b83e880ef01a403b443780de10da1f3c05707cd0fbe02b83ee87db015c1f641fd80aa07f2100c055040107ee02a81fa83ff01540ff410180a6040207dc05301f503f602980fc81ff014c07f443580de10d221cc06f0871098603682608fc321fc43c47df90fe21023edc87f10291eee43f87ba8faf21fc41a479d910a1e723eac87d10951f0643e87c08fa322049d2471b91021c6a3e6c88110b51f1644087f882ff1f840bf47c38fc21f7a3dcc7e10f991e8e3f087b88f431f843d14795905e20b23c8c82f10211e3e41787f68f1721bc42b478790de210a3c1c86f106d1c7e444871e8f032224428477f911220f23bcc7db10c91dc63ed884e8ed31f6c41547638fb6203a3b0c82910c51d7e414884c8ebb20a43c0475b90c2209a3aac86110351d4e43087c28ea321843bc4019910600623a7c8830efd1b2643d86c88e3f21d4364417f8ee205fa00cc71f00311c6e38d80188e9b0d240ba83728e9701549504749816e014c96d47458de249d232bc7070cad0d6638483588cb71c1c32d46598e0e196232ec7070cb91956383865486bb1c241ae43578e120d5a03ac42b00e91d0e02d8f168dfb1bbc37e472d875a0fca395c05b1da51ca602d8ece8e4b016c766472380b63b2a387c05b1d9117fe02d8ec68bab016c762456580b63b022b0c05b1d7d156602d8ebc8aab016c75d455380b63ae2295c05b1d69141602d8eb08a07016c75b44cf80b63b0a21dc05b1da110ce3c7825c885f19b4386442d8cc61c3219ac86f0f410c8e0538b92863f19c414942d180aa4ce212dc0ab070e0b0a12cc3190171080e97c879083e716142b3415780460fd20a5c14b030604042ac876502720de20a5c5570aaa4d841bc414984364e2a09cc8290fad02e602a8175270602e495040f982e60c7446c40b98f0e21f43e94075853e00d2032c05b1d6a0c7475e40398a9a2e9201ac05b0dae1b2c3858709006a04b459c806507220cc40a480391d923eb47ce8f1b26d60e0c633807505463e2c12b8139052a4acc14940758dae1b2c01a8b39066201941c8870900723c6c9b58f9d1f5a0e0c633817900a6016c764812d02923ddc9af833501723d4496b92c1029a3ba40ad80b101423c0403a92bb1f163d9c12382a71f9a3f6205cc03900ca3e749af8f7707221b5c365803516720cc478d936b1f5a0e0c649870918ce23ec0bc8053025a052405580751f164dcc13692f10d0a0a9c7ec4075a542095c0f94039806a04b436b86cb16720cc40a48075017200d401c92d700ea3b94960815b1dfe00cc09688b900a601947cb805b1d86053c03786d70d962ce419886d30e163dc418e821901f2052c7c29373199a0a9c1238fb70d7218047da869d0e5a33ea0a5c0a1254209c43a440f980ea00d402d80f91d8504e63848b4d16960d945af40f98e12053404dc01b00cd01d601a86cb00ca00e42ea84ce807300d409686d70d962ce4198814900ca0e44191820f00723d2c7cb8157071204b445c816d00a601bc0a48709063a321c633843125e209b412b93731f0900e6191820f006a0194101806f025a1b5c3658b39066205241c88d23086200e4151823900ea49f40bc812d0dae1b2c59c833102920e4405880bf01f2026c7a18ef707060c6c95d409b82f2014c18d809a81f305e47a48f611dfa0c6c12d407580de2ce47858f130a060e1c2164039806a1b5c3658b39066201941c88323040600e4123807481371c240558387252e026c633874f04ae21f477d876105a101d659c812d029204e418f80751a4610c40a586d70da61c2c38492c1029a008405880bf02d20c3c03f937303e2170c236825902f203e4976842e84b309647884335863a086454a4323806a019410183230069080e02d843b1d8500e61ca8b390dae1b2c19a806f041e04b41018d23086210cc59c80750a061c240a680b1017e14147a28f431dee0c840cf803903f20064394878a8a0b1c240a680bf2582053c0bc8b3900ea1414055838725a1141603a8f6f1dfa3d8497e819f25720b42281cb391e163c4c786816f01560e1c94b826d04de4dcc78844cf80de4b040ad814f25ae2ce402d8ec11d6a29d47588eb300a605e401984cf00ee1d14441874d0ac2026c7658487242a3b3a267c05b04da09c49b98ebe885b0a8c3838931055610b221dcb3900b63b046d88eb51d7205e41c393551d6602cc02d8b391d6a014c03792c1029e061c3bb877910fa21843b0875101f6026c26d84870ade3b3a217c06f099e026c7cf80ab1ea50b4605980f8812700740334065853a00d459c812d00b61b5c365833500ca4b5c960815b0536140c04988b91d863dc47728eff1f0a090c45f830f1ec6333418e850481271c240a6829b0162008c960815b25ae04b40a48b390da61b2c38586d5085e090c1248ccd0b8a4bdc15086010876485408f83f509fe134c168851708f2024c7ec8f1b1dd23d9c7ea82730e222e5228bc02300360f6a21dc31f087514161838b368a0700d459c86d70d960cd4384814d003604b40a48067085d10ee03a870b08ee024c7c58fd91e363f44774806d02f203e424180a325e910be02d8ec91d7e18fc1508ed2827304e46914065806a2ce436b86cb066a019421782490dfd10be01a8b390dae1b2c19a80650647019c0a5c03f0e12052a168c43b1f11024e691842d085e)))) (q (q (ReplayFast.packedGroup 6 0x3aac3c682bb0ef21a1a15ac2b504ba1e644c78779247e0afc34342b5856e0ad476186869d5f059475781689e031c243864eff89760f6277ec3c11df716542d74ef9855a002a5b6c6790b2a2db43214ef78cf2363477ac59510621e043214ef38cee165c3214ef18ce201fc14a4eed87223bae15886a49dcb19bc3864ee38fae21aa46cc8d900c13b7e08c83969dbb0c6c8a04edb83320e4a76cd103063243ca76bc4970d453b4e87f831d22f53b4629287009d9f14646824ecda41e1c52765c36d197d3b2636d830c8f6f1e0c3db45138a2631e2763c4891d8b1a2c761c76112ed3b062ca85b09d7f00ac02e45e58bca1b7a75ec78b0f95055686a81552165034604e80d100b93aee890913902a642ca75cc19307253ade3f0888c95f7199c38641b595f62ba41df8ad6836706cc0da86de9d6b01b44bb45838b0615b2759c055033e1c6a758c489074217641f74ead816e2ada754c06f090e1f42743c17d26693a1610a819f038d39b607483129cc715d42b14db38dc61c52232c4650e1936c635a84aa9b5736ac819821f22e936ae1188219045e409a6c6c5950b691146228844d20dd35fe32e866308811d1e296843480ef1d1c03b46898c7e1a226aad2472492131e331865681a71064263805f26b6034a6a9c0c702992ade0298ab69a9f013c0134d4d8b461bdc36f42038586080c11b4d418b9219b433780889a7f0684137825c9a7b12342e783e89a771a7c1654d338182042a687c4ed07f133c60b692f501fd3336322835f04aa0d5a65fc2570cf246925e7c37b05f20d5a5e3c07f02d12eb630a86a496d314943824b1383321ed2521c31b21d926562c985b0932717744c8c77f106126262c9931a930314942c5497581ca0c3a4b5c0ed061d257e05f8144928f19e438a445d928e11724a9c6d90b85251e4ba89470a6626024a3c9750a3e333246bc65f0e1922de1d683f488bb117445b88d68f6b0e5c14f839288bb1ed422e89890cde1c345b486d509a2257a22ec94700de01a44ca870d0ce219ac3328953132626441df845c916f251c3da88b713122654589806900da134436e896b10420cd46998a4304f926563da89470daa2f1c26883c112bd22de4ca806f00d201b45e787030c6618dc4c988b7056e09ec3cd8781175a32fa5e7c9470f6a1b3c36584d116272c4c4af4b4b99e213423dacb4b16d2257c1e789890f6a235c33883b90e1a2f1e38386cb13221c0c2ca8a750c162db62d788ef8fae21523dacb4b1a1e2db402683b9019a0f3c1e489890f6a23bc070802705ea34cc3cd8bcf0f021c1c5e34d3380d201b413e81b906192f3e3cd8781179d1ed6034806d038609f43cf87b50fae0c2436385b496972d2c4a948058cce1afa22ec49707bb29d4402845c87af0f5c00f83dc9a47118c2534d218d9a171268bc6330e09344636d85c89a1f33fc5b64b138a82254c38686690cc62c4c3368993132221544c485950fae1864686c3c10b5d32fe3238cbe9a0b1bc43804cff89a633c6367870092d72654035806f095e12e44ba896b0a63155c2984ceb86ca0d425d6c99500de01b43338661175a264a666c53512bd32fe4c88c8f8e0e1c3226ac4b909a931e625c84d298d70bc41884bd18f021e6a5e7cb130e192f361e785c8978f29d44c84bad9322191e33c8646972b065c1c948058f0220125c9c3b909a12dee16f839696db257c5b4c53512e92d96078831096c30ae413d4b5b866a1f2a5a5c53712e91936326870c968f18cc37f4b3584ca195a58fc2f306ad0d4e17383529627198c3368991131229d6037806d14e92bc60788312959f0b641c84a758b2a1922521c1c311dd284e02a87f326564ac499a8a0b801e07ea4fcc06f09121f424fac01b03d127ce94885dc93e311145e8844882670fa4099806093df0e1c1b949e98062029c119841b00c127561c3897702720dca4dec9bd237610648db49bd880610348dc49bb818205124dbc67108f126d634d85cf0d0d26ce18d92b4935b010c09d4933817e056c0a2493183d607b417a830e921b107431243bb8cc20eea41bc26f034220da420c1a306920c8442045f989b6158a2fac5f50bf21b7a47bc3b1075e1b7a039c06d069201ca46cc8d103f5231e3ad8562917f087c3a542ef85de0982420c84104c122e6178830c9123487416848898cc6196a442c59b0b851ace25586b30e19220e334870c910302f4085487f83f6005c1f4487d8ba21a7434343bb8b36196a0e5c3bb039521ee94781fe90f313dc1fc48778d3218ea43ac4f707e521be357870c90cb0e9427683f290c7107c77348618ba21a7492181fa90b7139c08048578fa24fba428c3a507f5213e27b83fa909b136c2e683fa909706a40f848438e760182420c81f0f2520f61cd83e8906f3c8c12e4835863a1d2c9478748905f1cec773482d8e760172415c5bf03d520a63328294886701b413781a108650ea61d583a90dbd209e958873f00b916f62de870c904708640fc481fa5961d2a40dd32907d1052e0be814a902b02ac969407b80d201ea408c05525450bb602a82ec901f015c96f480380da323a3ffc48126d11fee1588fc08ff3015c98547f78c1649123f7c70924951fae0b693748fcb11fc9fb405b80b648623f1c41f24750186028806080bb014402e406380a2018a02fc05100bd07e602a81f884bb01b412e414180d6) (q (ReplayFast.packedGroup 6 0x14d429d8c3ea43714d42a0853b1c1d486629a853b1cf548262928fe2a3771d7c3f94a77838229da5e7c2f9179e0dec37982a3065d46e62a68712a36f0b94375871ea2f707dc1f1916ea283165c3408df8a2070b7c1c850ff866e27b2827c6f10e0513fe37c810709fd40ce252858c9fcf0b5c1cb4fe58de63f7a7eec6f71fb90f7615183dc9c0715147014a238a82288a500c54114013f8e0cc858a9d871b4437f43b387663b0a7f0c6330d6d18a60dc86289fbf18e437f4fdd8c5a1bfa7edc7a306113f666b5854514053f5e3db83089fab12442c446298b3218a42e24fd386be0e426a6c70905f235327decfbd18c5192630c86489fa31bbc3044fcf8a9a396242ac8550fae3bea7e6c52309a13f2e9338c329f93007c0f74fc78dce0d9c38a43b5876a112227dc6f109f53f1610985dc9f871b2c3864fc1804a11227d6cfad18453efe06081469f7b0d9c5ef4fbb8c6e07642e54fb990a63ed643486a29f67126c3514fb18c5649527d7c6e30cfa1c4a7d6c53318493ea6728867d1c952aa67d4833d066e2aa27d4cad1067232427d3c33d066e2aaa7d2c6790d0237d27d1c6790d023a6a7d0c6790d02393277ec54b0a9a38923f1c4c10dbd19262ca86491df90f0e1e187e29f3b483c3ac4f95866e33527bdc0af10ad23be7bd81288c9323bc3244f918cee393a6fcc3e30bb5192e2cb86810c951fde3fb8df89f1f1e2c44787149f1b0f4c0f285c89f1319f46d94cf180a633c27a9c6191df93d2e30c85ae9e830b741c84f3f97861c52039c17500e503e610f80f8932718344c94f3d8dc63d2a21ac39d086934ee0578d3a9d0f01547434e638902398a79bc0ab251126d624689b490c3087443042658cca099279ac0551ea53cb679e8f3e8a5b05dc2964981832a2602742c02f1d0926ce0bc89b28a6312d429847ff815a1ffa3fdc6750ff53cae055936c94af18344ca48e580d61c1c0378f37248e3cd40368f2d05463cac1538f410da61b2c47248f18a6614f44a648ed8c9e11a414588ea88b3199c334869908b22542475c8eb010918be31783f491d7007c22148e78bb2203a1a9c06b00da0d4a472c5d90c12117246fc1c304f9116622c806900da255c466865f0386255413e8bd114e91166335867112ad0f7617c832e84f3238c22c88f304f201bc03488e711ca125c47588df0572230c337866511da23c41df83dc91d709e415888e711ca151444b8f8914ae23aa473cf8911d6238c22c88f30cda198c47688f10c3229d42ca88550fae16bc77e83b911ce147c5a54f8991c61164479849b0a7a2394336866311da23c430c8a7510a621a4351867911e923a6372871288b3116433388ed0cd223942a0853d11ce23ac471860f08ba147c37e44598cbe23c433388ed14ea21543eb85950cd23e44472427980d201b413c88f30cd6197c33388c311e223b453a88590f4209ea13cc06f00da09e44788f8910a621a442c87a110aa1f5c474827911e201a4036827b118619bc33888ed11ca165422c85ae91d33e34476866d11ca14dc4744f8d8c16183492a845c84f31994461806900da09ec3cf87d70cc6239433088ed04f222bc22e85930c1a3e425d6c6cf0e0522be318925484f322bc5d688f10cca19843318279118623b4472879f037e186c3eb8f8f0b6d2eb67c6885310d22eb422e86ef11ea19e43528f938c161bfa5d6cf8d10a621a4457867717593e462d78f8f877e238a7c6c06f00da3e2632388f484f301a4036827888b3116435442798cca198446188ed037e09e27c3c8690d493e1630881bf13293e0e0d2820c9f030c747bc4d7f9afe195a7bfd21d03fd209e41381fe9efb0bcc1ac4f7b910204aa78dc26f04b5203e78d880e9ef3067c10981f89e77068c1004a1f8a6a150c2a08a1e82ab05548904f238fee50246fb47f78cfa19e46f943c387861fda3f1c3c320aa1f8c82c43c39e763c8a03bc3c307822b52015c02b00ed3dde279856e9eeb16dc77186a49ee702640fc8f71a51e03fa0fec40b0ba607f43c4878d246e1fd407f809907d93db636f83a91ed716940134f698bda0fd27b3c31905d901de04e807700b93d96064814c9ec7029402e4f618cc6169c21e865484cb099414949938b26265433e89929ebb01240404f5b8bb207ea7acc15d01053ca60cf8f289eaf08dc3cb8eb49eab05ec27380fa9ea701b40d180189ea3170c36c84d68fd70c843f54f4f833e07e27a6c25724113d2e33e85da9e8f19f41b38db29e8b0f8c8c44f438816105c8204f3f9e7e477c21191e09e7f106420d91f69e7b100c207840d23d53cee2068409081e47fa79cc1a310213cce82783ff208d3cc600a83ee9e5f19ac3864f2984222042793d3490ac13c9603a870e9e473c8c20f842123ed3c8e8f7842323e13c863f8932b246e4cd400680fa8c0f164c2d746038c0e1b343014f1f8ce201fc23d4ead82e63ab278ec1c30b6d3c6e00b800502653c66258926c9e2f1cdc51c83e69e2b1bc437f4f1384024a3c0804f118de61bfa688c66f03c6344418649ef82de27ba407c80f03f53c3e1cd83ff07cd3c360cf81fa9087210c405443588fa113421a83c50fcf1f9c3fe4f0b874e1102784c16f070a4b42783c38304620b2a296c52d02813c160b980b702013c0e0ae80809d870ed436f42bf818a13d408542bb82f2040215ac06f0c7e068c15a881103f6) (ReplayFast.packedGroup 6 0x1a922dac03924ba4c4201cc7091106037c01c85b50a663a022dac03901be4dd4930935d0a66037c7e78bb11cfe396462082b90cf21b94948871305f20f744498ccd06be4d9201cc709110649845dc936b007214cc9308bb7188e3a2c72e81c30b2a0cdc66d83dd06be1d64133888b0fba20cc1dc85b4807337842998039174a2ed437285950cf21c4c44588330a76498c3ee83b91e962e0a6f0c5330572498406f853b1cb637849c186e50dce30c4712934f19b1378693087091106311496b81c301ce1f749b783b91bc21b7430c93509cb715349018efd1cb6070c3ee86790772374430c8f7499b3336472d8cc50cf20f741af871899b31b943ac871306be19e41ee8cd880e301c41dc842b26a94dae9b5938725ca14ec2998d771b324dec5f9934f8fba222c0e183b9106636325dcc70911064db45dc937724c214ec29992991c723a340e180e70fba4dbc2ca83b90dba4d3c2da53878a662dd29c1c5330cf21c4c44788930e621f0c353849b0af60e2c1af836707ba326a9bdcd851b321b9433c8712a6ef14cc74753758a663a0a9b8c533173314ec5cc40398a9600e29b7c0e70a46134a5dcc53317714db62998d9ca6d714cc6cd52e58a964b927c7cf8f26d3165432253678a76371a9b2c6a70f8615ec1c5536383863c7413e87a11075099e29d8266a6b314ec9ac53619066070c76092d69b8714ec2998dc2a6bf0cdc66d5291866e4a429aec5331b294d6e77186a8a6a714ec9a953598a6638c29abc5331c654d562488474a6a714cc61153519cfe2ed474585b7269f1f5c3cf534d8b2e1bac33b934983ee17729a1c33719694d0647b83faa67f19cc3864ac9866e2b2299ec2b9056e2b0a99cc2b9056e2b1a999c2b70d494ca625f86dea63f10ac1dc8472a637309429a8c3ea63315347d75317857a29aa98ac3371b394c4e33c8fc6a62314cc29d8e38a61f0cdc66e530d8dc6375a985c2b90d494c263bf88669c47390c2a08e229c4315047104e9d8cee3a72983c2b9056e2b2206fc0df257e37fa982d0b71b254c0614d8356a5fb0cf45874ccd90d2219c429920f0e261c643608ccca5f719e43738712a43716642e34fad83262dea6ffd21b1bfd18a633386289c0348ac7d64dff9c0214f42998dfe9c03380429b8e2e9b6f36dc29e8dc4a5f30bf41ab52f78a7614d46c942678a6638da0dbc267036d4bd61f98602a5cf039c970c52319fd4b4e2cb86770c891816102860481bf037c179924b81e20c3a901d2031892152461e40dfa57e037c70f52038a9a152c6184e1fa54636ee29e8533183113ee1ac82ff85fa0bfc01344cd889211e206fc0df24ba15a21eac5230e09037e70f92e7079e13ec97a924b094e14cc29e83d5079a0f3c3848e171b76037c33c849b1c161534286920323fa1a5c26685990dde4b8496952f5a5ce0f3c95e84faa5df497472e52e7a5de13ec92592bf25ce4af433c92f50a9a1b94389888f0e6214f497c92fb25ee1a9a97dc53d171e0ac415c8d6f0dfe1b3c368839709ae056c3f752f98c161a8c97bc49b1b754bd696f853d1c154bc6315922ca5df14cc27d52eda4ba382a973c53d1c2d4b962a68d8489f713ec70fd2bf1c3113ee384924b1c3e13ec73c86790fba0f3c7078ddf092e037c72b92e50dca364c38685bb25ce219c907871506be3ae2973c6a30c26495473a52e59cee42de19b8cd29cef2ebc15c8e570dca0f741af8715111e1cc435384971bbd115e22b8453216d13ee9738e1f249639dc33c83cf0e1214dc06f8e0d25ca155c37284b51ae21c4c5e7870d11164aec2dd82e5271a165c92a8e1c81bf0f541e68709097213ec28a8c7901be4bb4378802705fa1b7a976c59907e94b96706855725c939de1e78e76a5cf387c92592bf25ce39da474c55711d14b9e33c853725be38342ab86e5096a1c4c44692e51ae22f3c65682e50fc2165c7d88e1ca5cb38343728713111e1cc45c882b90d4a182c19b8cad25c71bcc29187029cef14dc7104e1f9c3e39da970c2ff0dbd387e95f8e1ea5bf12e428a84d0a577334c29b8caca40f19e437287148fbb148c95d479f85721e7c3ee920704fe0954038835702d20d7c0c0838aa5bb18c491652db8c6e1c0a96ad2d725a90f7617c86f307b94b5e29d85331c694b569228e3ea5a71c2401382fd1ed94b461f18f3ca59f126c371867d0c26153492852c986f60e4a963c3a7088d13ee25c84fa9c3f14dc70f52bf8cda3c0240cc81918894af629e85331c294aee07384d89f9f152c7e74e118a7a14cc70852b98386070453652b399ce0cdc6d244fb8a2a13ea363c6c706110f761ee8356a54f1bdc2d286dea547306c950c537187d4a66624853318a54a3694689cb0a7230fa946c5330a7e272270cd28d0a6614f470c529199be14cc66a528d9c4614dc73d4d719ade35c429b8d929adf14cc29e8d6ea51319a47805287883a105c20591dca50b03ac013527b8a42162293cc3b9019a135a4e3c9c7183615144e549c78a7a14fc4e352758c720b7c1264fe18cce3f82932ccb70a6632e2931cb990a662e6a515ca2b0a6614e45164a2b9c5e14fc51552599aee14cc6bc4c15984614dc60a524f8cd63c02925c6671e0149260e181c114c928f62a18a3ca48b14d429d8e76a48703341844a3d8a6a14ec51e522b8a6a48aa91ec6810dc61c4a91dc53b1b2548ae2a08c18a443))) (q (ReplayFast.packedGroup 6 0x3bf482c4e739ce646d41c49138a40f1b6c3668330a32f065c0b44db79b6e14ec2a08dbca29f111c01a46f9888a00d227dc027028613ea0f3c6f9265103760f380dca15b1a4432b508f84ae09da39ac5650e6a14120eac4bd03a93a061e684bb09ad1a3e34786568fc71bd43f14e239d02388a139c0e509fd09c61389197215a09cc8a9427184e209bc13a90a484e3423c138914ea26b0d941a74f278aca00d47938554a16f386497a4ce399c61c3239ac2a50e6a09c42b04fb59f6a1c327e7c1a704d527d601089f49f6b064c671cce302c93ece1d380268fb31de43ec40fb81f600343e84f27854a3c9a7d3c63f04b93e8e91980349eeb03c426b8f6b8dba0c3a7a9c26f16e13d2e25280849e7f05340b14efd8802413206ec1d51d3a037277bc4a90d7d3b3674e80dd004d3b261b28c6895a73a744ba4abd95562af41b08ad29d173a2c9c48a949d6f46d48ac826f234109fe988827e81bb03741874ea39d92171274ec2f505ee009a745c36706da2ab25e1c3650e2e2f0c1a84e818a7614f470444ff829a059a27ec10709fe13f425f83f49cff03941894e7786ca3cfc1a84c6f86ca0d9c6374e7387060e1489a4e5d9c8239942858dea9cb734041b68c828f771eec4464dab9b5608d41188221203139660b2811b02cd395e5488fa715a5323e3328c8e9c6719e49284e2fa686308270cc6f50c01384660f85371889383e2b7858a9c1b1b443804e0b8b2a190a6fcce370a6e381a5d3cba7061930569158c149b3319dc6fc4c2f9b0630bc19b8cc29b1b36646c64de1855a0e526d2c8331f693666767803893e327c423b4d8d807235c62b789809adf14942c84cd9a55e295a666c6f50dbe301e2d18f6a975f00940f6433f867e13aa59fc53b167d2e9e0e681db004d2e6642a936896ab068c7ab48e9815e1a7c99347b18cd211e22dac53519a5037e12a827680e3070c2da403981be00e403887b125ce38ea3d8c0710072037c3cfc5351ce5156e766886680e300e4038924525ce38fa038d26700e10f761ee8e78886b145438143dd8a6a3902038c07125ce37fa038c03900e22f3c93083dd0ab614d421a92e71c4d10d601c8071179e1c2444192610b2a0f742ad8535096a155c3cf92e71c8210d465c479f807201c45e7926107ba156c29a92e71849156e61f8baf1cae334c0e186e505ca156c9738e2e8ab71654258871f10621ec46c684c9061110d6603888d25f50f76973827fa432390a038c03924c201c413f83dd06be38649518dff086a14dc5c88e0d038623a221ac0710072498413f92a31c3235c470784351cf23f9497e4435807219e473b427f807249846b78071807249842ca8709110610d413f82f907ba0d7c5aa855b0f3e2e640388ba7177e1b9425a85570e2e222c419938d06063b0430c8b8480e3070c0388e6511d31b942ab8717111620cc4748d8c80e3070c15c867900e21c6429388e91ded2e665a28c3318a2155c15c8679199a1a945bbc61918111e7e37982f90e12220c5e08c531d46070c15c8b771762148c07387030c621e7a5bbc6f30a461f7438183b90c163dd25aacb771b4a364c6c38bf51b46070c37285570cf21c4c44588331d8218646b048e987721f722adcc3f175e39e473d8e0b03860ae433c807084ff1c2444185950ab609fc5a28bc1175e2e9c5df8b550cf212d47e38c07111909fe66c82b91bc22e6433c8d99038601c47e388e9198d01c62ca888b111e20cc3ce88530e62363413f864300e21a9a6cccbd91f8e223c39886a50c161834291922d18992e66673833718a5156e6d28d931b0e2fd46d18c890dca12d42ab8b98886b498401c8d990ab60be421a4d99807236ea2adc03924c21c244418d99086a0f743f7835f025a38cc29a8e271c8630947208e110aae070c15c867911163334419879d0ab61a9c6c6827f00e214c2719ce2f1cf2382c44588331ea6377a708ce271c86481c7204e0b9cae39e49038e7a9bc342dc61f4dbb975e14d45cd4d999b2614d46bc4d6f9ae24a8c19b92ba99b3339419b8c508f3f1e7c3eb8ec10c36186456e4435886a488429a9304886b10d46124c798dba4dba5d8cfa31d3a3a8a21accb9066e35e201cd26701be00e49739358807300e497392d680734b9c01c8bb118f214cc29d8bcf0e1237fc93292631dfa220c37381c304ce10d45c7888b15ee20cc4578a571c6531e69739310980f0b9437687e0976b14ec7294bb18e122ed493092031762220c6dd4bb18a66311462384350cf2223c3988bb1180d2ed65da9298977314ec6174bb585e60c3c078931097330b945cc4ba58a2a31e25ccceb725f52e3e33c861b0e2629de9928ec08b6b29dc5a44435a5f6336201cc0df0072384429985b5086a00e46b7853d1832385c19b8cab1fca0cf457545b585e600e49258dfe886b14cc01c843509b614f49768dfe886b00e49308d6f1c3214f429d92bd1b76382c5c785950cf2070c372854d05721c4c445888f10661e7442987311b1a09fc32186a7176210d201cc5b501be00e492e93588b6b1c2444180390b6a14cc26d92ef04cd16d629980390b6a49745cc45b5a4c22e942da80390de20ae428e925d0a76308c71a86790e06182c352936110d110d601b843497070af45c14ba58b6a00e42998d990cf22e9496f8d5f077218645d88ee31df52ec630c8fb2974b14ec6bb4b838c36) (q (ReplayFast.packedGroup 6 0x342c1b3836518ed115627c86de889b113486f845520e9113622d844d20e51286054884309414f1e1c28acca78b139407f53c388fe15f420284a2a783007c1fa5385a43a1cdc9c24809889a128431f8809267610da9dfc1a31f4d128622684a0a77b088ca0353bb956e3c8400a83e6a1df43bc8a68235201143be115822d204d3b4e8778ed29d930d9c7644d31998634c41b08d82a77334dc66883611b21492653d924915954c36372930ca76f104c8f7413f8a4a14742b441318a861514702412f825e04c409f53b5a0ca16b483753b38cda170a9d8c1d71cfd28365068a0f1f1228225b6c47b08ee0ee42158b6c979b167c0e98bcc84a3186412853af8c121cb432a534785064d1a9d6c2ad07214eae5f7853b17e94ea6624853913a54e9e61d849b18094e9608a8330a5732a1c62581bf16892c6e95c8bbb037a2c6a957c4630955294695785ae8113022452853a38e6e0172526c0af149929de53b8946a74319942d08656a6931bac9a4539d85560a7435c539b837e3b029cbc4ed0e59457e807840d22bd4d6e17a830c9f0f19bc2e24f27879e13426ccd35b0b6d1f9e3098d9885271c2c1498f268e2f3bb41138f86867f1b9419f87168a1312c437287590a9a142419f43c7873a10dc3f383c6a72b00f404253939f460e9c01a5391809a13429c7c36d05d60d32347c5a10d1d172e33685caa71718349c4c67d0dc649429c3c31903fd27de2e989f69a1736bc685836d1919239e24688e6a70705bc05693caa7030efc2d7537b8c721c129bbc51f0e05438e2e985d921c54ca62469328a6eb41bc8339071091a067c994c39b07fe206a976c02302154a56246881a96af4a545ed81bd16ad4a560e081bf166d3bb60178eeca4eb08cc773405f805e017a8cdc18d22071d443d550e78436498a841c7ad05853e1e9c082c29ddb089c02e4ea5a582140a359c70d08d61aca690c751031d2dee062810a87b3006c1ec434f85d60d3a527c06d00d6420a526d2951a75080e0d0826f0405292e8359065086641a21ecc02307b12106836905f20c2419c4209068949301b41379296946f3f5c78e4a2d8632439a510c33b06722fd22ccc5990c561712503c3ad07f527de50983e91373004400b88108f071984994467f891e1a32339c66b0525154633f85510e25006625b8018894311f425041dd83ba113e761830c885b3a7401380d9061d109e383842c85bf19e46d28ec084a719f44ca936d10660d7c4348eec84a3125c1df81cf8d463b8c2d740899356281c0e78089145a094c1288a4e84a70b7c31c825316f50946525867d0f060ac416c89b9084e288433686631492293430682511f0d109e5258783056219f42278a4d0cc229242c9860d0d4a21a441984270b5d113e2258a4b0f060b64158867d0d3218f433986371e221bfc38289e30da2113c6d9835f06da0e4c4fb811f06ae0a8c127444f9116223c42987311de6113c353478387220e5c1af8f89111e1e0c524863704a71c1408f8252945b22bc4d549cb8da20c3222bc5e3128d094641988531d824da40e18257139606ac4fb4089915e281c0448a4f03bf0b7c5bd91030c721c1408f82a904a1022652581b90d3219f4516835f26da3e24524888b0cde19840ef866d0b82214c52686971442022422b8ef2945b3a945034427877e28520e7ca07084e073c4e589ab03720774524937503ba29240dc824505be293c4578f111496278c348c99306324db20e7c427140e26ac78089f705ce348452782df115e18e47f28a4b0dfe1ae44f186e30de219d41b68a3707aa28541fc8a2d07c612c493a8a4903b2073c4dc8691149a0ab41358257233549d62c99377266134864d58d21048a3f4e7e186fe9a4322bc525867d07223be43864845862603b45154427884e281a197c35f03ea0cba213c42713551afe3c3888e8bc70d7c9764427884e292431b8d210dfd109e4578a4b0dc6164c7e98a4f05be18e435f85e30dfe1c141298491108a1bc42838059142a1e3c51b937707c6109a7e9c8af1496164c371860d0cfa3f4c15882d90d4a26e4434886b10ce20cc3ef920f14ae17747c481c30632272c45c89e29fa722bc5258783111e3f4c7c447838cfa18342c987830f0e1cc42d78f3d0d460ff450a45e3915e292c16f863924ea1ae437f81f50cea1bc42f18a1507c628da9bbc60f115e292a9bac8af14960e441af936d149e18e415686b8a6db3e249928a56a6d702bc24092969f733ee43215365809e3eca72bce5726ca0ce419e8c92a6cb2ffc19d8be086df02bc1b7536180a24f829aed27304194d562f99216917f0c7445f5351875a491c6aa85a107f54d3e24283a107cd034e01680d290b705ec42d53438b0212a2994c59b0cad4c160fb85e0a5fb029c03052fb891a067c40d44e9896213a2877c31b063243ba97ac9910bbd4bbe33582dd0d714bb61588390966b199459a52bda4d607ba4c9c6e31325052618e8148a4971bc4925468f8cbe1a3a51ec07f136d28ae51e8a2a9f1b19c47c64fbb8cde3eea5e6c66d17994aee3798ed08297014c0a541fd89ca07f2763c06f1d8d27560b789d49e43014c79052a386323d3a94cc9770f5a3c1a40dc5d910363d6a948c4150062017a931c7890e7a017400281fa9d5b01ac756524b8a321c0a915c5810e01486629084d287170ae41c54fe38a423f8a77ecf2d208a) (ReplayFast.packedGroup 6 0x41c081832d0256209c83a90771fd2024418a881520fa122483983270416419a40ac5cd054e17ec2f6906920ce41ec79d821f08462052413c09108fe11f4240848320e241cc83c907d140e0a84349906a865b040c7f48091020e0c54196907508fe11f4241907120e641f49be8a0720de17342fd929120ce1cdc10f8f7e865b040c7f48091020e0cb4838848b0def4dfc83c432d862a3b549be83f907e641bc2e686f711ee00c41949067043e209a081c11702050c9e083832720f24fc402c8107062a0cb49bf812a865b04546a79076864f122c9f84103820e3b54089810320da0c9c19693dd20e212346f053dd91ee0fca081c1030255353e048840d091a41f415382a120d241ac0d1821b11a307e440ac8d11dcd040e831810702060c5404c838510ae41c4246907d05560a9c150906720d241ac0d182190173205405c814f028e418242bc3f307f2007c96e806687530ea46a742c980ae11f403780ad10ae0ff4202906f20ee010c4d6906b10ba1f443b987a52812126c1c482cb05920864112826d20ce41942df93dc90bb05b408b905e90af02b40c0805708fa01bc9ff906b10ae217499a53ff892210ac4d6847508a2092490f8ad520ca084c9fa534fa80e41e242bc47d07424cac1f4934f09b6215c0b7816d02d641b482f90611a660cac83385d91bc30ab483e4857a7fe015c037847d05620e84965818110ae0e241128a4d157e378483e4857841e090442b906720fa4a8ca00540b8ee650261c4818ea80f139c270905f27f3045c83b4f31822a41da1b7c36f09453bb6085905e94df41a4832906b052209bc1148a6e8ebf3cc4833875f0fe248dc9fc475f9e62419c3af8fe9014e10347768737253a03f407f801501320f9a3afd40708fe101405783e7002233c483193fd0ebe41eaa03d075280a12349fd54059e1e41bc940824120f6102c9a79403a42641ca798c31d1e623de483e8789246e03fc0bc9401855a41b27b9d3fd20ce047c940907720de08647b993ffa43e41927b9c31d033e3de47b9878d0fea3c3a9fed3f727f70aac83e53f7a79a044c82f93f720d63cc48338241279a044c82f93f720d63cc4833811f20ee1234940906f1e1e1fc491b93f906364f2a9fcc0ff02f24f2a798c48d27d2176418e81ff0f121e3491b87f51e6203f29fbd3cd091a26b4837811f20ee3c3c3f887f3246e4ac414e90670bb20c74100801301f94fce14e906721be4dd29e6ce1909ca46ea486c0a900c11d7e3af93cd121a174c91fc2ab20cd243691f847f12191d7e91f847f20fa173c3af890da7e60fb23afc9b520d61a6c2e787f30ebe243411093f5853a419a9f9c4e51c314f363f992b105424f3483553d3815e1a8425153cd854e0aac83490670346174c10e81faa47f10242028fe92377047c83b4857a79a4f4c7f447a784de0844163454f845e0e0c165436f881212343f293f507da215c839854f06de41e23ccc63f00da34fc1378799131e1de43d3923f0d120da416446218b9e41bc9da84011a7a46ec31053f18e5a41c29f7c29f20d53ce60368f38a33705c40b690792336417a000c1ff05da487400093a2802f4fa42ec848d0cea07d41ef921f20f6180c22e8017081641dc08f811720c6417c055816d063a0bb200bd21f20f61a749f485d9091a18944248a39243a005a9f4c21d0422086c83d93e920c94fb62ec848d26564b2c00bc3e9002e3d6a9f5c9b520f64f9c9f4d21f1fd14f9e057821b0812239a9f2c45f258d4ef6055817127794f8e108826f1d554f4625493cf88be41ba70cc11320bd0ed62e8821d132e1e343bc83b50c7a21f631f924720e50ed643e848d091241c483983ad0cea182c0fa83f307ea38642d083b4a77b174410e93bd1e0f01b478353bd9022068c783c2a520d123662e893bd0002003c46c41498292417a349c5ed20f617ec833821d0b9a0ab4153869320da41a44cb92cb0f5248a483a86a11e0d3efe9fc905e9e17060442ec16d02d6417c221d06102d23efa1b7c47f088621743e6932b100e0fa41b7839b08963c2c83744438d3e02bc23f86870c7a110c1f4932b1016128c2b8856aa7970aa483644439daa0e641cd844308ca41ba42bc0110d3e02bc23f80572796215c3b193ce936b08c42e784070d3e02bc23f89b507d24cac9e849b58d3e02bc203847f136a4f4640593d0936b0e6c8378017000e1a7c05789b5058e09b42e784070e764b2c3ea806103f618847f490670b56010c9ee906527c309bc9efc2a320d14f7611c871c936b101c23f87a90f4a1ebc99587cd0ec634f44da836f07320e8431e844b088641ca9ebd06b0d3e083c057840927a641ec9ed87ad1e0e4f5c83653db8fe61cfc69e800700c14f5e47393d58552419a9e9c0af041e102447390670d3e11fc11d9065005e01843a0876327a30dbc9e7c53d09454f3634f820f015e0904123906720ca176497d8f0d080a4b2c83b87a9023e4f26165838920c5466e277937ea1bf06246a5c21320c9342e24183f307ea136c27b84f10b9a41e483b871102fa1a2c731875b10bd34262ec839b091a0fba317c4db09ee18bc83c84ad091e1c440be94008bd7096c1c3816f233517962f585e498ef31dc822840923c931de1fe840320a52ac65808365156131d66858d5106c233d2421ccef1b520d846a544f989f2322c1b68d0889f30d9c1b28c7488b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f520c3c18720ea0b160e4906302da11fc056831b070a0f842bd92f30eee0b122bdc1c920c605b402b92b5001a04f21f0c1c920c602b40b68751058b15ec0c7425b8636067c10981f90f124b2c91b9335040f003495a418786360724831816d030e419c0cf821303f21e2491b80ff09b6139c37b418786360724831838506be03dc162906f2502083c11e824120d60e3c0c38207240e4f845a6418781560e140b6826d04b61eac3a8818f0a7e061a103d07b041e0c6c1c285ad040e322c63f86191e560d0c3a987aa840f02ac107838502da081c9ef805704de29245b883e116f116b60dc85c50cce11ac25542c586360724831838506be06e407b83b9058a31ac90385ad04820a74835838f044a171c2e4866f27c229922e3d06b044a06e492482a3052116b61dc81c920c60e141af81b920f6171c11684010b5a2b7c6b1823d071d0b160e4829d20d60e3c1128a9518fe0904200907a83fb0c6c82f41c983fa072411e906b047241941629071055241b408f90770226417c18d84e50ebd07260e4907b058a41c42e5811f20ee102c0fe82a920da1894089905f06362a5a3b3c29d20d5189618a82c520e2072483d811f20ee4a04837839b081607f4154906d0226417c0bc93c50ece1fd469e93fa858b0b142e5c20f039241ec11684d5a5fe4192162c11303fa0aa4836905f09aa41e414e906b058a07f4155907d053a41ac154906d0f821ea43df929d02f20c6c1c18d3b01fe41d426d81f289ab07f4154906d20be05e426a907d0e22172c11e862520d61efc18d83830f9e0dda2e5c4d50b9617343ecc87d07e918960fe82a920da08f483582c586360b122e5c1fd055241b482f8179039241ec83e8711091e172c11e906b06360e0c34e83770fb21a2a2e5d07d03fa0aa4836905f02f2047c83b84e3091e07f4154906d0e22072483d829d054641ac34e868b10be1d6c731856320ea15c494084a925fe4ed42e58a6e89ab0aac0fed06709aa48d41079067039241ec76a907d0ba23dec08f804320ee044c82f831d03fa4a44205878920e248dc90b937d074a1bd485b84db0db21b6c07e80b11ed907f60e4907b1ef6047c83b90670226417c18e9235008641f42e8820f109241940cf8f0d0f1a1dc40fe86250c4641c434c869b0b560e9483a83db07e6144c2564849839241ec833907d0ba248d4107824320d61a744244f7b839241ec833907d0ba248d4107906f2376047c83b841710931894424921d1ef546ee83781c920f6419c2e89235041e1a74835824320ca4ed4786878d0ee246ec20b8622a46b419c91a907d279a41ac0e4907b0ba2047c089907720be088418e81ff0f1a1dc494085d120de105c311818927694f360e4907b0ba2087434e811f20ee044c82f831d03fe1e343b88625082e4906940906ea46b419c26ac2a120d60a9c83481a3039241ec10e811320be0c740fc8789055a1d4c83682c587060d0a0e4c1c920e24fdc26a907d20da0b147b9c2a120d507260e490671c330904784887d803e019a0e4d21f20ca21f410781c920da4a8c3c48753049241ac1c18319068521f60e4906d00ce044c00f923f20be3da40bc907d1f020fca162d3fd20ce0b149e68f731c3121ee43d80fe8c8722dc839455f8836149e1fa83a520dd0b1690f9065041e4a8c96587a90f1a1fd43c4875b0f0a263c124906b07064fdc83e82c507470a9c83442c5a7ee41f490f90650c1609bc69f82c5058618f434c808f012202bc9e69075095a48a434b86a30ae241e42e688690abe0fbc42985270746190a0e4c1c920e213569fb8de083930a94834921f20ca0724124906b033e083c0fa923503f21e144c78d3f0c7a0ab443e907c83930a94834921f20ca067c0fa811f2502019c089907720de007c014905f053e0c7410982ad20d60a440fc907d04de1e149ba8a670e9e0fcc0e484d5078229a291ad067063a38627bdc99703fe41a47b8c3191e270a948364d0ba79e12aa1f8d07d0d3e120c05785cd09b60fc482f805302f2004c83382a30bee41a475a884b8ec21a1c31f8d5520e5004e0bc80530642212c99a81832596004c100484b801a003c78947a78d3e02bc15482a520ce41a49f593e920ca265c92087a687e30fc4685469580da068c794881120ca083c10d92ff1fd1140634f8f7a856b41f4246848920e241cc1f892470b4235fa10ac489056905ce82f817320c2173426d81a30d2a41b414f906b055a41f437a8ed50a020fc410a924720e618fc9f190650352009c0639235076a41ea34ac17906423dc410042158b9a095476a863d0d2a16849d093e30f061b7c8328e9d1095017e2e690770086013c7f490650152107c02f8737243a504c83482a320ce08547865413a0ca173412a940720ce0a74102906b28230a44137822714cd503e34c869f095a41d2a06d05f065641b2a03c1a1042a07ea776c4db09ce3bb29ffc4f720f1489e2409226a7e3104456a4f8189b64dfc94885d120f6487c7c09064a6ff1e2491b831d01fd4a4618e81fe9a97083c97f8d4aa47f01046a540fb9016201c97980fa9eff083c90f806720ca007c784821320cd3c262f983f49a9f102420690750b0241da413c16f0fa10dce1c2816f00da04f47849337029e1d341b99061068e0512196c06d26690c9e18a81031fd20cb483b832720e212346a78815a47e41f2193c10707f2) (ReplayFast.packedGroup 6 0xc429345fd804604141f945ef804617bc246887520e117be02a887d02ee0304830806b018a030c0118977256217bc836817701824184035802310ea41c42ec8f668bdf0a9483481a31eb617bc83841778182418406280c30046023c0bb816b02ea41e4831906d055a072414f82a920fa3fa48359067043617bc83888e7081a3cc22f7ced5076a13dc83d85ef07f51696224907288ab087c7f442fb82ea008c0d183491e72265c242878520e6263c224863d04c106b61fd81ad08a90afe2fb85fd0dbd080683d823b20c906b632884488353009476a81a905f64a9c27a83f2835316942e686750042007476a81ad02160afc83a84db09ee1bd483c81b3035249cc300829f091e41a483290670d6a04ec83684ad1fd205f43888571280e158c3b4878c835b16942e68675004a008400e8ed510be06b482f810b057e1bd40d981a924e642dc834906520ce04ec7f49385280d06b6241885f0b4a173433a805319e2080483381ad0be641a483d806d0d36212c4bb420199e208040368d21853641a2100c0530906217c0ce933525960c741004cf182f229be14f906c90c7120c99a485d80aa217c10f83190e964b2c196816f02f2418c82f8115100f218c83b440b891a17641f443ed84364bf2103c1c920c641dc2be8491054241ac2a381710b1e120442f8207075a22dc7b485cd0bf641ec833841d128a3ca2103c49120e6081c83385fb07ea0e94837847508a210446de420780de120442f80551e523aa42e6880707ea0e9483784510822127a00ad067033e41c47ad87890f1a4b2c95892370fea00549a7906720e2067c7ad8789246e4b2c24680550392418c126907510be0fb483b811710ba417c99a831d040d0fb642f906720e2067c7ad878d0ec60724831937527861a7c34d906b135a41ea00ac48d0bb201540e490631a120fbc1f6906f00220054021840b20f2093483a885f080a25dc42e90768817072483181711eaa4cd482f80ab022e019c83590770492102c83d48c78392418c124824d20f205c4150907d091e019c00f89ad20de487c83286b50b9a0a74833819f14de41c425683f3247e0a7c2b884db03f641b43c48711118d29be12690791a964ca47ad90770f1a045c3fa905f09ce342249bc78d243a1fd439b83e9000e018a43cc85f00ae07244d6906320de05c41fe932e8f630a8483e457b853a419c16ac2a10bb241f2169d21f044a4192126c0ff20e20724831824d20ee21742c084ad05a6487c35a906520d608940e490630d6a41ac05586ab20fa123490f90650d32015c16a9067054641a4036826f264d0b5635a906b0d5641f490f887920c90b4e12690770b0212b407f90710392418c83d82d320fa173c2bd906b053a0a7c16b82d520ce180c8368221278d15ee83d82d3049a41dc2c084ad268619a415886b885a7093483b85810392418c42e80ff20e20aac153906720d215b410b85d3132e136c277937f20bd093607f90710392418c3d8907b08160b4c83580ab049a0ab415582a720da419c834816f070e085c2e989970f124b2c3a887a9031e0b2c2b88848849b41ac83d907120fa1a74126928125fe4194114857a849b41ec838907d0b9e41ac12682a304720814834829120ca09bc5c3424da0e241f48359067002e0932169d07b20e20724831829d053e0a84833906d21c6180c10b8ae105a60e146b247b181fe41c490f90650f6241ac4d6906f053a0e6c1ff82a120ce41f46a592fa8f63487c83280ff20e2072483180ab0f624a04107824120ce0e2443c907d055a1aac83684ad02de4a8c2b88d210f1121e60e490630712067c0558f5b0f124b2c3a887a910220b2c834940f054a15c4836816f031d1ec6158921f20ca03fc83881c920c641bc1ff8389044a1ec483e937504820aa41c78abe8f63072483183890562419415682a7071e41a41488f5281ff072407f83a5075a29bc83d85d70f6233c409245d7803e04ec83581c920c602ac1d6907300de0e9483783af004641d423a844d08fa175c83b857d0822127c49b88070fa205b40b5905f20c221e427b810b1a9a05322ebc1c920c602ac687885d0bda17cc83e90670d3e01543e883890432175a537c0ff075a41cc03783a520de007c0e4906314de41d423a844d10be11f420991bb1a1e21742e68dbf053a0a6c033906720d2083c79c4dbf926e41d442f860b20d61a8494c8dbf20da0ab435e51bba0ea104c0e4906320ee15f42c88dbc94df03fc1d683a50f6229bc82f8cf189ee215a537c0ff074a0eb467887b18b024d0c3d884ac81ff0fd407f90670be6081483d928125fe0a8c14e921b276a29ba1aac3551aa53e06190887a842f085c10e9065031241aa07fc1c920c60fcc27b905f02da136c1fa85cd1eda41f4156906d064203fc153876520d23dee9588f3a9edb0724831905f02da352c7c04f379ed241ea42fc0a9015a217a731c21f101d34f60c4906499e3072407b812498d70ac41264a49891641c4247848720fa41cc1d68f6890fb02ac053885fa0c607247f448498d3212b2408c26f1e6d1f3e118906a8f571234247848920e21d7e83c939720e51bde18d906c8c4b33c403693de8c431a7416545cba6fa41ba2e3c8110b8b1f4400293a2876b0a94154829f20d2419c1da906a8b5b019c7f4457ba0de0e6c31043e1847a090483589b520f5061e0c3906d0426)) (q (ReplayFast.packedGroup 6 0x26c21183410c46018c18085ab038a00a4018906503de032c8374003a0be21f4835829d20ce088c150907d0ba20a6c8348997243a1cdc3c49237053e41b40478f811366136c00180630836172a04dcfe9014a418c305809b049e419c18c887d20d6024410782a120fa17449c387890f1a48743a987710e6e0b3c08a90770846018c1a08623126e00a401883010b5641c483781f1019706a490b40c987061882058c14d20c101ce15190690e7e1eb439b87cd00a20a7415582a920d641f4836887d04661a7424489f90c420da43444017802e417c039907101621234245847f20fa41e483a921520c60aac15082ad20ce41ac836824d0fd63fa2058c0c90282419c0399071002e417c058815720fa1764009906d053e0a94835906927d21e9c4cb90750f1a1fd47588d09019502c6064814120ce01cc838801720be02c4047887d20d604b4150829b020241f483487650bb23dea0abc0c90282419c00b905f01620ab4153906d20d205e41908b6e8193136c064856f20f105060649079054641a4036829d20d621f400b905f00a60aa483681790fa21dcc058814120c60e1c55b817909b619042b34141802e417c064907900e641c40a084db09ca160c83b4141853a41ac43e801720be0aa48368179054641a40368140819741cc909906e8193032483382a9019505060588ab681970324833809b20da01cc83880b1002e417c065885b25e60324833817b00a60cb49ef40c9828241ac039907102ae41f42ec807320e2005c82f80b105360a7c834906d0642032442d41579ee6050600b905f02f601cc83884e7016221f40a0907d156e052e03683a2828321f400b905f02f601cc83884e7027317649f480c7942626e41f7409b90fa1d9a039c0c7002e417c07e809b1fd204e40ab80c7002e417c02985fb0be60a74151907d20f641ac83482a90d3a21f4119906d02f201cc75a8361027b1eb4165409b818e005c82f86f7002e417c0e4906302da04e40ab809b0b9a0a7c10282a520d6419c834887d0d2904e6063801720be1bdc0ab8023054a0ab409c412d802e417c14f906d053a0c8483341098d3e378207ec31d20cd031e00b905f0046006c1f983f509b617340638fe90392418c033816d041e081443d9066818f0424835802307e6130426d83f5002e417c05880fd09da41e40bd8101246e21f42e6801720be3b548739067057e17ec063907d20c2123c75640fd821241ac43e802307ea17341f9907701fa48dc39e90e720ce17cc83d842324e903f600b905f0162136c07e4109802e417c0588023053a0a7c14d906720da41a41f983f509b6173415d80c9a51e3cea039c07320d603249fa40cb802e07f2064c01720be0c840d1807320d605e403680530162008c06587930fa64cd413083790d0a1ec2039c01720be05e403680530162008c084907300e6419c19080cb0fa64cd44f7847d090e418c2e2907480e73b540399061018e032415f8156821301cc83080c9018e008c76a810920ce0afc1fa4109802e417c0bc80b10046068c19080cb0f26098431e924681974bcc9658101109a3cea039c01720be0d7c12a8053004604b409e90670346042483992470c7a2104039821d1e6e032a084c0b1002e417c0bc8109028201b409e90670642052c83c81a300a6008c0bb83fb09b6060c782843105dd05de2e682151e7641f43c48693266e27bc831413d80da005c82f817900a60954096813d1d6a1d84155907d02ee17342fb85f31aaa41ec839869d0c7e1a1a0bbc01720be05e4058802307f6136c18d8182827b0aac065d07d091e122483c907326a2355436d80ca8213005c82f817904aa01b402980230eda04f4084906707ea0aac0118139856a0fca084c76f02721e5c3b592cb03460c8440181f905661d3200bc0b100463b5406080c3018a41840358177002e41f415082ad054e0aac835906d20d2419c43e834900aa04241009071109e41e40d690730a5a121c3934201802e41f4150906b0556419c10c82ad20da0a9c83482d1002e41f4155906700aa030483082ad20da0a9c834834903460a84835887d02ee01ac01187852596263c99a8261090a18f42d24109802e41f41559067054e41a4150906b10fa0ab483680c120c203140618ed50b9a17d42f2907120f6087417d4017802e41ac14f829b053a41b4834906702121e1410085cd06323cea100c1090f0a005c835829d20ce0a7c836829b20d2055c83883190ff104260609061002e41ac14f906d053641a41a4829d20ce068c011898f04c218f431f85a4802f0314061802300423b5400b9067040241c410182bf07f604241064203840241c400b9067004608141fa4201802e419c2d68fe9045e01440609061055241b41519069069221f40bb806b091a25dc3d6835d070621f4101862104010d760609061002e419c154906d054641a41a4817710fa01ac2d68fe900a2123409e9337018608bc1ae82b107060dd45268aad0e2241d41c785c5a42a41e22d6c0c120c2005c83382a920da0a8c834834901860d7400d84b320da0724831838710fa0ac4101906504720e3c55640178036005c107821b0b59005e43e81770182418403580230bde41e424785c51fd2005c838863510fa3ce483482a51ece41b200bc87d0bb23ca400b90648b8b05dc02a80c120c201ac4bb92b10bfa41c42e28f5a8c03) (q (ReplayFast.packedGroup 6 0x15c43e801520f607248318f07055a41f434e848d01f61e943e881710ad641e2021c20f002a41ec0e490630712010c82f816d00a641c44da82c5280241f2029c01520f61a8443e81c920c6014c0c7813d0ef5014e0e490630af2014a021c2030392418c0219067071208e4832801520f61a8443e820f022e41dc20e809520e24f0c405880d0f821f543d683450c4e070c1664095802a41ec83b841d0922072483180ff20f2163c2408171040e25144a18a4d20f9010e00a907b0d42083c0e49063002e010c82f8203012a41c407d87af0ec6045c83b841d27a61ffc83c84f70206042a07dc87d03924f2204ac47f080e174c9e9880b26564b2c43f404390fa083c00a907b0392418c0b6804320e211fc20389f680870724831816d00aa005483d86a110fa083c021809520ee4e7c23e84810ebd025602181c920c605b402a801520f61a8443e841d244e014e07f9078808701bc839806d20d2025443e872d116e136c2e680131e2500560e4906303e2417c029816d008641d442f8015041e0924120824720d6419c8328389063a3de43c492cb256248dc3a887a9256a0aec165800d092625da00ac04320ea217c0e4906303e2417c0b68053002a41ac07d907d027641c42f68f69116e175c83990791d5215e4a05413b8392005c09d806b20c205a40a3413b802a41ac0f8905f00a60724831816d008641d442f847f0fa21dcc09d84e720f2136c9bc94088277072483181f120be010c83a885f08fe05b409d93bb07fa490209dc14b01f70054835804320ea217c0e4906303e2417c0b6805309061a7c0a09071027641dc9e184e501f504ee838804320ea07f483393e9035900560e49063008641d442f81f120be05b402982a120fa120c0c4806720ca007c092801520e23c241274015808641d40f8905f07be07f40c38014808707c40e4812503e2417c1269079008641ac09d907109ce092430580cb118e1ad483e921f20ca14740c38b0d160e19f458540438c16032c83e81f120be0724831824d20f2123c90f906502da014c43e804304020904127d067063a3de412d92cb20da3c1c99a42018c16032c83e814183e2019c00f83f31e120502021c87d0c16032c83e81f120be0724831824d20f2123c0b69071049e139c00e80431e4241bc684839b20ce0fbc12085cd0c4a0c5410641f1a7f2182c1009075019641f40f8824d20f2123c111921f20ca136c0e490630aee0afc09d906b044a0aec3bd87730f5a2094408856320d21c44789413b918e4f0409d42bf8392418c0f8820120ea093483c85770c16032c83e848f09b641c4127804320de3c3c1ff87f10eaa144215dc87d2811093e30580cb20fa487c8328067041e090400a42238392418c0b88215849a41e2100c1c920c63c2c0f8820120d626b410a82a1044641f483c84ef09ee41dc9f98d3c842b07c40e4906320e60b2483884f1042a41da111c547040241ac4d6906f03920924101849103e20a8483e822309e204ec1d690770b1e3c242088add247e419a111c4810a8e080483589ad20de080c42f849103e2136c0e4907107fa0e6c1f387f126561d6c4058563094619f443c81170b1e25120f8c0170216093c83a81c9044641c415d820120d60a7483389ad20de217c081857b03e2437c50942bba0c605ac221424f844641c400b810b0206045c83b860b0392418c90f80cb20ca41f4126907902e215dc270824f20d621f41c48225031e00543bb932b2809093e30580cb20fa487c83289ad27e5088e08b8856842b41cc248820120d609244d6906f08ea11447bf93f08403080c0e4885f09220804838811701fe41e42c784810392418c1c4818f0ee60ac410a87d100aa24ac83382a9071d0856036892d20d20a941c74201840210149fc42018392418c1c4847f00ae080c42f820100224b32101c1c920c615f49fc42018392418c1c482c920e6005c101906f00863ecc0ce847f042a4cac96583e709b6042c18a82011046419a10ac85f0eee063a101c11707fa0724831847f00ae217c83b857d0712080c0c790670eee1dcc10c93ed0fa2052e0a5907c84070ff4100c1c920c60e24158824105a60e5c55f41fd87be0a7483582d3035907c623f83fd107906b683881c920c607c483393eb0bb2419478692cb0f5206b20f8c1c920c61a7c23f805710be0f840f887ad022e417c0b6838912ee22f47f388b083e3072483181ad871234ea0d4c17120c5060e0bd817d281905de3b38255056241a40c1817720d9060e0c08059065604820bbd06b03020c5443e805100b2005c1b983270241055e10d887d105d05361d2887d27a6128c83d869f1ed241f2084d06f0062107c10d81090942190a0a4d05f02f23efa0a0cf6d20cd04b62cd85c8820300bc43e80610e6e4adc69f88e720d20a8c83340cb854241ec83580cb20ee21f415682a7055641b4834906706320e0c10c874b259648743d48737058609bc832921f1fd23b9c20c840d20de41c41d28f6881971aac256906b10fa16042c3907920c629240b882ab20ce015410c82ad054e41b48348319103e0cb204dc1491fd10246359906e80073fa443e906b01220a8414e829b20fa419c83485d10446265c0019071081e24da001cfe910fa41ac14e906704460a8483e85d1053641a44cb921d0e6e1e343b887890ea60a7c83680a520c6000c08a90770632) (ReplayFast.packedGroup 6 0x82c104810320e604f483780310736100c0488132827b063c34793e4820741f4246906900da0ac400a8fe9085618fc32e8091154e2b8c201906f02064194148826f14e5040e43e80151fd2014400b8ed5009e16fc1d481ef03da0bcc1368ab907060dac94b4091802a08bc7f4406390fa00547f4813b0052001c018802f0fca41bc83287f30b7e06943d681ed04da0b1a029c69f08fe00547f4840910fa1cdc3a08a390ec60dba001d06b27ea00547f4821f000641d48358053002a3fa40319069132e487439b82a1053e41f4836848310b9018e14d906a800741ac029800320f600547f48ed50d6a0a6c2569069053a419c0d18103041e09140fd9065243a00bc39b8f6320c6161c83b806308320242081c00320f604f414e906702060a6c83481a30d6a032c83e805305c209b40a08785131e3e9c83988b70bce35520a0c01502963fa2081c00320f61ad42569197019641f414d90691b62112c02981a3053e040c836846108d641cc83784890c7e0e7421b87fd10024b2c3cb87611e7609841b6868c827b014c001907b20e2050406586b520fa04f414e9067095612b48cb81710896123400a8fe9053641a4081846108d641cc837863f080610dc9cc83e882070a6c834829f20da0e0400a8fe9002e3c040a2821f020505c61d0839b1a1641ca09ed3f5000641ec0a086b520e200547f4817120e6063c837840320e2000c83d81410d6a05c4839818f20de0e6c065907d027a06320c7c45f095505c683880030282032c83e848d20f61ad402980151fd20e840b880a520c6061c1f487ed031a263c10782e1053609b49df9068831b123440d81a31a41061e00a8fe9081a12b42c3907682e301bc0018141019641f4838848d20f61ad402980151fd2005c09e880f081a12b483b8d4f0b0e41e4831817105da031c18a8eec8297087c4cb4141a0ea0a74833907100a611fc00a8fe90812217c731413d802a115209dc4091219014e14e906700a60b548384053800641ec2e6805320ea1ad41fc8ecf095903ee2488415089a12841ce890d0cee1cdc3e2843680a700547f4800320f6014c1229065005e0a74833820f0b9a485c8378415121a1cdc90e92a314dd014e14e90670b9a000c83d8053054241f42ec9071116e03ec83a86b51b62485c4db82e081f70a6c42f800320f60a8483e829d20ce176483885cd116e41cc00a8fe920d2149c04ac63f092212240188415089a0e741e388090b5621da029c2d7053a419c2e6800320f60a8483e829b0bb241a4838921720de18ec1fa88b707760e64839805320ea36c4336847880a7122400a8fe910be1054791880880871d7439f4003a7ea000c2e887b0800700547f48235054241f430580151fd2010c14e90670c060a6c8348003053e01b44cb906d2596487439b8ee7002a3fa420d842320de41dc43287ab1d0e41e2021d3f5054241f400a8fe9053641a40018997243a1cdc0299071091a010a029c0151fd2157c00a8fe90c020182021c40f101d005602985cd01f641c40218015012a41ea029c0fb20e2005483d813b20ce174c029907d00860724831813d20d60874156906d070e0e3c566413d80a61ec209dc05327f503fe9ff905e81f7014c83e82a120d6010c00a907b0392418c15582a7055a419c834906d043a068c07d85cd03f64b2c3d48f1b09a903ee02187d880a7005483d804300a617342e787d920e102e613782c680a7005483d805320e2010c04ad28120de10040219281002a41ec97f9065276a08b456f921b15c1014e00a907b00a61f3c029801520f60a7410b906680a7014c833876700a6419c0e49063012a41e4154906d02de0e1c12690750906005483d869d056219d402190750d7a22f445d8a4c812b005483d869d0392418c9e5848f0e223cac34587cd0f49014e00a907b0392418c07f907902e2025483680b920d621f434e80531e5502e607f9079012a41b438881c920c605c4247829b20d2265c79c87890f1a217c3ad877920ea1a2c33f86990c7e12b483985710bf21cb204ac48f002a41ec0e49063277a4fba029c055002e1ea43d292cb13f207ec7869073033a41941d68041004d010e00a907b0392418c107804320d6090c11e906520ce014c047885f20ea0a8483e85d11e1a1e2499b829f20da0c641c283770e220852029c04320d608f4833820f002a41ec0e4906305420a7c14d907d20da41a42e8816f1e72120c247821520e9010e107801520f60724831887d008641d4029809520fa02e411c906700aa17441c4822301fe188483c87a90f5a123c9658a0b12ed02e600a907b012a41f434e804320ea21f4158820f0392418c83280b920ce0a8c1548205071e41a41488389044601b4137883711964c9c3418b788173005483d869d10fa072483185d1033e07ec43092cb04de1ea48348f2b1e2502560e49063055a41b40b783870556419c15390690346083c00b83190171014e43e820f0392418c00b9071012a014c07d907d05560a9c156906720d241b44cb838702de1e243a8818d029e051c081c25920c103ee029804320ea083c00a907b0392418c34e824d20f205c407d91030575014e83880950ae2014a04ac01520f6174c2e7881480a741c40219075041e005404a805300da117483482a3054e180a04ac48b0429014e0e4906300a641b402b887d104e1e9442480fa80a7)))) (q (q (ReplayFast.packedGroup 6 0x41d4003800120e2014c833800310fa00547f484f109ee41dc83c841f0aea22dc0ab90731016127c0a6845080c30174000907102f205f407f405d802641d4003800300a6419c00a8fe9043621f402e906900c241bc018841500524d8439b800f243a3dc40fc4061800241c41d2805d20d2004c83a800120e2000c1fa82a507e641b415383f080bb004c83a8007000241c4001805320ce00547f4821b10fa01440368f39266a173439d8527005300c420a890c8027001c00090710006014c83380151fd2086c43e80510026032c153906900da00a499a8f390e7617344f485268053004c0009071055a00a2009c00120e200547f4800300a6419c10d887d00c6173490b906f0062004c41687fc8027000483880630b9a0fd41cc801320e641f40308029054a41a431f805d20f6001c76a8437089621bc2554063802641cc83e800120e2018401482a520d218fc02990670346001c00180151fd2086c00b89970f0a1e344c7933b0ef2098434383470d3212ac2258439026e02c2030c01320e601bc030800300a6419c43e801320e601bc00a8fe900a2001c00090710436173490b906f00624a4a030c0070006014c83380151fd2086c43e80510b8d0176009907300de41f40009071000e000c0299067002a3fa410d887d00a21a742e883b520da00a476389f905da0d9c3d28620805341b40bc817d02de417c83c906309ee07ca009c00120e222dc2e68053000241c400182b120fa0174157906d075a001c83380151fd2086c43e80171daa1cb491c84db0026417c27a84f109ee06cc83b9079004e05f4014806120f6108c46c406180ba41b400090710e5a001c001887d00a6419c26d801320be13dc83c871102fa0eb400a8fe904360144949926311821d6c317405d800241c41d68007002a3fa4001805320ce086c43e82a520d20fcc45b85cd027a265c34a906f243a00c439b83ed083241dc278939720be05ec83c4007800241c402e800720fa12243214007800241c402e907d091241cc001805320ce21f400a8fe90436001c0a4906d054a0ad4396405d8006014c833887d002a3fa410d800702925002003c00120e200547f4800300a6419c10d887d002e0c9c08584f109ee41dc83c8481091e41d483e80cb084649d415682a70e6e41b444890688003005c000809900c601cc26d832702150006029906700c241d40488003002a3fa410d887d002e203c20690770002001c18a805d20be042c2778115035241e202ec00700a603f2003c05320ce018483a8091002a3fa4001821b03fe487439b878d0fea000443e880f081a41dc02e800723360fbc83184db022a417c0bd858320f10006029906700c241d40488003002a3fa410d887d002e018c03984db02160c5400040918bb20242039c095090a122c839807320f1025603090750006014c83380151fd2086c43e80c7027202462e980cb20f901ce0309075002a3fa403984031a9e4f42039c06120ea000c0299067002a3fa410d887d11ce41f406582a70ba641a44cb878d243a1fd439b83eb000e0fb2031c00300a6419c00a809a80c3000c0299067002a3fa49f3907d0746014c83380151fd2000c9f3907d2802014c83381a3002a3fa4204800300a6419c10d887d11a2014c18c906680a7000c00a8fe9055641f4048907500e641c403085cd045e014a030c0151fd2000c43e82ab20fa0a8c83482a920da024483a807320e210240309065136a41ec15893d7029641bc018822f002a018c7f44073812241d4154906d054641a4155907d000621f400a8fe900e64d542f9906f116e00c420a907302820252039c2ab20fa000c04890750d3e0aa483682a320d221f415880151fd241ec35e823308422b94030820520ca22dc039406382761cfc1c187ad1a75014e4da907b056200547f493d70d3e014c031406180da0144017822704de068403087370e7e4adc3d68d3f046e02e416183630cf61f42048c2a320d20aac83e800310fa00547f4809120f608cc34e80c920ca20dc05c863d0c7e1ea4839873b27ca27a483740c980060aac83e809120f61a7400a8fe904660aa483682a3002e069403980c926ca41bc20d810115ca1a3c45b8ae10b9e41c2064c0151fd208cc154906d055641f443e8205116e41c4064840f0f5a4f6a080c0151fd221f49f2906f13d21cfc3d6854e80e7069400180151fd208cc1519069055641f400b90730c7e01cc4f4906f009e009c1d283ab20e2197420785cf15c608146f94091854641a403682a920da0aac83e8003002a3fa476a809120e217cc58483f5116e0ec483984890c7e040411d8f83062a079c194905f02f24c0a080d06910fa00547f49065044e0e0c21940918266500c154906d054641a4155907d000621f4158863f0122083c11d8383149502461519069055641f431f813302061234154906d000621f415880151fd20144048814b20ca292c3cc8101070e1a640c390628297069402785bf257a3e0a099c2a920da0a8c8348003002a3fa48378031080604cc0a0c87d002a3fa4107823b00c2419439f838304de420a099c0151fd241bc2018103054641a400182b102663e0ca089064826700547f4906f080600c4155907d091a0a8c834806d000605dc831822f10fa00547f4936103061712081c2ab20fa123415182a920da000c43e80151fd217342f885e9040a) (q (ReplayFast.packedGroup 6 0xfee33b86a287e7164c30685ae87e325ac368927087df1b7426943ed8cda0f3c7a843eb8a3a1bc496d43e9823e4a0426c43e196364ae2195d203065630fa1e3c2a907210ef63d0908e876b0ed41ddc53b26ad0ed673a85351c790ec6020929e875710049db43a9a3d647dc1fe91fe87470ff41bc43a180da01a403790a286eb0dd4519437987360de21c3c4e509c646f21bcc057091a4cb2198c2f106610dde38582a305290dd650f85451c0d0dce3dd832486df08ac7b1413983823f6c09c436b8de649c21b4c6371e210d8e41988531df6114c779435d8a7a151404443479d2a39a42a68ea684bb068c12e42638cca16a41318656868b075c189432d97623a7a15dc0a700a2123494942b585760ad44fe42d38b260704169432b98a6155c61943298a9615246ee4327863a3b72190c31d220101c60388a91037e07045a442ffa4be49ac1bf42fd8906140217dc37f05fe1fba177c06d00d24282176d27d004648ca16bc4771eba11ca16ac07f0ce21332169c6110b650b4619c8c8280bb145402e42cd89321aa2164cec91a3d0b1e20c83ff1fe10b1629c8a84857f008c00f80f4857710fc15ac2b5141e0db44eb409d813a3afa15ac36506c227b2157d20f1b65096e5fe833915a101ee050807a84b3194c36f424f85460aac3c1424d89f2210a125c0db2509068637181a0840f052c103419d8c1a067209dc6390275091637291b882c3023439a408382c2020a121c15b01f508f63308884847301a452741dd8c6e077211bcfab006a1c1c92341b785fa06da119c48311d1088e05589d480e30c04038421d9ba2378c2a68dde82fb05f43888ec480c3018463b840d080a0ffc821406180c2087420c8411209508768ee841f2081018603091de84371b3436d86d32681085e2918bad26dd08263788434840f06d401c41fb8c2e07ea0fec61d0dda0f8c2c981f70bbd07ce33e8886826b206409a8207139e07cc38041fb8dda0f8c982413583fa07ec2a3813518c21b8437986f10dde2f7c6318c3918b63ebc33e888d0fbe303c10483e3260a2a32103c20718b61bbc0fd922b042b06546b7420798c606540fd8547026a31847d7888d0fb6081c24885910a0e147c28c8c2b18723c646074207826a31840fd854718c61b8c33e8207151a18549284207832a07ec2a3813518c2081c61c924b0a3218dc318859118c6315c62d820b89224e2a103cc63115e136c60781fb0a8e04d41038c608413136c60781fb0a8e04d463086ef18c6081e34b8c5b07f219f430983e3033a47ec31b8c56840b2dec44084d284074a945ca42018a42496a0ffc715249a1a9a0fdc1fb026a318463181fd03fe30e428d858b03322fec9118c5b09fa1b8c33e8fbd110d07fe95d920917f63ef463186e503fa07ec09a8c61110e19f462d8525244507f63058b6883f712440fd89cf0b1207ce29081f283f706542c641b58ce23c0209ace11036a40cc0ca89cf0a8a04d460f41f38a8630aa09ac883139e1c249608a4117d604d462241f18a42162a0e4c5210b2106d676792571872072428f8c2b0962303c2c08507036a151c62d86e907c649b4409881710661e1c0f88fe10d6e315c30585931a1907c662d8c0f0b0206d433a81ed039e315a0f6c5930c1e176a0e4cc0f0392345c62b41e78c2e07dc8c541cf8c6648ba0e4cc39036a072460f84a50b2248bc31c8a8d03324aec5fd833b17bd072637e8c5b07c6183c2c986e9270220c43bf85df0e0a18e454681f725762f7a0dac6691c21018603091ee836712ac2c441ad893648120d4c1c3132906962d887b702e106862cb86810bb906762c98faf031f1afc79e418d8cf2369477d41878cb60a9c32a41838cfa017a0bdc06d269505e60fa8c6a82ef19f47c486bf0bb905ce30a934c82e30b9c184416f8552092a0abc5bb0c750536706830c8297198c780412d8cc204b20a4c2eb2719050693588b901d21c72063c1c310661ecc36385b08163031c058413d90da1c6209dc2db0d7104e62c986e90d9101de03b8aef036a01dc1de8ade80ef01dc0da41338c623c42084c36106da35a2081c4870e8d040609d847f1e2d03fe12b92d281fb191475e834c81f702fc0a34083808a020a065cc6f190903269d38c32817302e4306861315bd031e11090ee81732b8430c8b24816343bc10f82132029026e012826b054e3d8204cc4990d45025638388d681230f4426b40738ce20a62031c54b1cc9018663b84152099017e3068593039d017625c8f2680a719bc2e44029877210ac51e401784ae4e3a00ac2d9072d004e3688974800f198c3388038800b119c963400388c623aa000c0151fd2014c833805d0002417c0bc906d054a41a40148737243a22fa000c05f002641d4003800120e2000c0299067002a3fa410d801702160c540148737243a1d2c0fc81ff20d200142e68a0710a241cc83782a701f641f2014c05f002641d40009071002a3fa4001805320ce086c01485ca80bf004c83a800120e200547f4800300a6419c10d887d00c241b4152906900c617344cb921d0e6e017c278880680bf00547f4800300a6419c10d801320ea0004838806120da0a9483480630b9a265c90e8737005241bc02e905f02f641e427984ed00be05ca031c06120da01740099075000241c400a8fe90006014c833806320be05ec83c84ed20ee485c08440638026) (ReplayFast.packedGroup 6 0x1da610990248ecf04641894421a3d64794210904487b740448b2840922c1013602683da8eab16fc3aa47658eca4084202901e8ecb103420f91868ec71d8c10c821f20611d8e811822f22e11d8643780608ea31d44811475f8ebe0c7418c90fc8ebf290c8bc4747a0464624204918c88fb4bfc3a3432988fa0ca23aec38d11dd1d6e18686d71dc91d565d783da8e7f1cfc81343c7853a0f1a3a8d185080646223a6d2c304e11d1e62783128e7f08d410f918b0812463a28cc22f0456087c89f43298e7e408210ec519043a0ca46f647419dea3b0239fd01d07fa407a39dcfc30e011cd693488ee88fb11f420a8409230111f623e91868def3c8c37b416f82de0e42396cf2d1e651c9e39185d507fa17fa1e4c679110d02461e480908e3332843068c9e8e2f1b948a046f79f4a37f237ace4b26da394a364c3c109622942363c7f71bf50fde36383f70cf24c2c5b580ef16cd174e2e98df88d8f347c69b8d5101de355a310c6211c2614cc70e46bd935214d44d346b7940614e46bb457b9066214c77d931f1c15153e2a7857a8d6726ac29c8b0e8d4f0e0c352469b8cf21a0467946959986150c4f6469393c614e4669468d86da3e22289c51306b50b5e33482d688f3150c23c42f583c60bd216bc4a505ae27c2345c5970d024d22250c37f00690f4e0ca84a085eb19b418686db05ee0bd42e483cb07a6009a32ec65d26b21e7a27dc4fb0d16009a2e8c541172113be96289ad053113664e88539188d11e629a8a0487a32f341e88f2684df09bc23c44bd8a862b0a1adc52109b20d6c1f485d086b714842698127097a042a07dc0fb06b50246048830e879b0f3427740df83562c7c0dc80de890b16fc78f407380e60a6c24243cd9eea0f3406e468b82860bea277caf101e213bc7ba44439746110c727468996e636046be80ff1a010fee24d83fa8d0f2e7c7a68d2c8bdf126c70d43f787ee346a240c0c3061d0fde5b184431a390ebe1fb83af09a1024636e809086df0bcc240402f805e0dba09dc66b027516762ce85ee825f01ac0974101881204022f5c0ab0bd511e6053871681df1ba423c40dd81ba03ba167c2cf00e519463288cc0802f27ec52d89eb137e005c52f4685828e1fba341cbb51d4119fe33f85430a6a278233fccb70a722772070c0ed1ed64862048c2f501c2024474e465b8be6196c92282570ac5196e32d82570cf7349c2998d288b6b499429d85b48cbb4d6471d465ba5ae38fa22bc67910d2222c22b86a48ca73a7432945758aea2be429e8ae88ca710b40108ba68ca3394472a8ba1002e34ba320c99914ea262a2fdc53919b51206240925e8b4b066447741db83b639b22c6c66d0b4904c632081310b190dd62fd83748c870664095445b88b631d2247c48f1c0628ba320c131146118f66988541196635cc1b08d248c4b189465685411971073607781db039a3b32312c53d0a7632a2077c30d062603bc74e46038c4a14fc30146358c6a28d42a08a288c6b150c2a28e088c5f3f642a18a008c4f275c2a18c82891f150c511417d891e05f2312c9db0a7a278a311c623195215144ee46238a8615044ed46218a6e14f473a41d5854e3bc20c8c0f11d0206440ea84d28c3b14fc50e46038a8a32b2300ccb30a8a27b22fec9e50a7e337a2fdc5430a82289a2fcc53b1b3d17de723853b1d2917d665d854313c917ce9b88dba8bdf0f2c9d94047808e012c0b445e9879e4eca2f3c4ab0b2116062c08e1d0a8238f22f2c5e51c8214f470345e58a7638822ebc53b1b99174e29a85411c2d1746940812a87df19bc1f745cf9642172e29d8afe8b8f00d414f81608b8b0a8c15586568b5b282429f8da08b5314ec56b45a5879e254c793458fa5de0ab47a0458d8a8228922c1c5431431160629d853d1c0915f629f8a188af738c429c8a2e8aef0494627812881c7038c03345758a76150457640f3934a14e456d40e181e6038225dc3d109a613441e4824a87a312ec906824b07a213622b1c5350a7634e22afd39109a5038607080268a9f150c29a8a3e8a5b300c29d8c088a4f14ec64b44bf897e333226bcc090a7e271226ac4d50a86135a26ac4d51421146e64b853b1939146610e854b0aae374a28ac2571f1d0b2616c92768407150c4ec4197832e080a084c2c9021231fa0b1c0e5032a354c0b141098592042467e42c985920d847648ca68a2314fc50b450190621e049b444fd8a7e37aa27cc0ed24d513d627a8a7c89ef03c40c884d909a6013c77f44f58386299a279cc090a7a3002278c10b024d13be027893089db021427f42018402039c0ca8f6502c5138e429883e829706d40a58d8c89af14fc6e244d58a8614ec50a44cd8a76374a260c5930dd2336225cc53b1bd5128e29d8de4894303945e3449f845e4072245c3391819121e29a853b1bbd0b5e16b8081003e11221dec3bd1d811216338807f052d0ef61de883a890303645d342538c1a094a23ec403230511e62cb87e6864f0c9c51690e888eb3b8c52b43c587360f12233c1e30cde3a8a1f7c1e30531064607883ef16c9062e115821f2295023e0c8808f0315115612b8b9888a70664094445190622652226c6110c0d110e33b930a80e701fc039443f89621ba42c983c114a110e62c983e30b5e264479e4437a1f646fc27291c2886b0864805443186363b62207c31b063243c2190c32122f9))) (q (ReplayFast.packedGroup 6 0xf041df8d6a849b19e44a383c9049a222a1e2d35326350b0e1e282c30f5a1fa2328c2d924fd09a67b084c704d2009a31ac0251f91075e0eb84d08c5f08644c946058a7e267a12ec79704b917de349853f0bed17ee5df853f137d17de29989e08bdf14fc4f342af932a0abc41842df89220b7a2dbc5930fae1f7c7e2899483532bf40d48a688b632a0c5a08f85186d169e2ca867904a2302227bc59325a110f62c9843c8323064427b43e982320fa22d1c67d1dad15ee0ca81688a5715bc7f14107820e0492004c2d900110b16162899e8a03190c124c24924ed13fe7268e2b07c63732276cab115851326536853b14d10cce199811124d512de7e78312892b16849d744558a023b02221c59d01b9110629e853b17190f3600b83cc887b1bac0fb861125ea3e12211caf70a762c3a20ac65705464eba1fbc017041a3e0c9ad43dd896e494a1dbc1e306190eb635985330a7a2baa1d2c6bd0a72150c57b437587c6079a197c51f24d1005e00b83751e220cbc1d243ab892e17ba1d3c3e301210e9637982f1066604449344375a4d6005a1a2c6570cb2169c220432f847622e2196d26f14550b3e9b6832f132509ce2c985dc849b12442bd42378a8e3f5210ec5fb13d5077613383dc83b702ec92941d787720fca0e6c52326f5058e0e681630c6907368e39035081a472a0b1c41907fe40da018d0e5063a449a00bc01724c2005c4ba803102c6005a018c01724c2005c0e68017076e005c0188ec312e902462c985db132216c2018c273002e076c7b081d701360e341bf824d006202441e5821d03b609cc7b0801703ae00c41e588af074a02441dc824d0c16026c1c6837f0616474c73f81b9048e16dc81f883310d207743bc853b059d07760ee823686170bdc29d832d17620dd434141dd88121a8c1d34031802e3dd4126827303b63d840eb809b071a0dfc0ee8031043b17dc3bd853b1a5639247228cbf173900c600b81db04e63d840eb8f75049a026c1c6837f0062196c8cc4031806222bc10e83f8846f0dfc17b865b234908761c6837f049a00c41ef823703b609cc7b0801703ae22bc7ba809b0de223dc10e86c7059e0d1418584c921ad0d1673f8016859f0b3c6e6421d9ec207747ba860b03ae0e341e08e7f03720874760865285ef0eac7d08fa8843b20cc43488311dde0f0429586510ca60fec1a2403183b622bc1398f61049a0e641c6837f041e12b410e84db075a1054363903f23a6473401891d6843b076c1c6837f002e15a410e82f708290b3e3c48b7e849b182c00b827303b63d840eb88af071a077412683b901220fda126c38d002e076c1398f6102120774126860b03ae22bc7ba863d07820fda0ebc1d7059d0fde31e8495074f14ec22a436f8d7e3e221a2ccbd0ca61a1c6be4273871a0dfc1d3803504e6005c0ee836f07ae03c41a2933e84e7007c01181db002e169c1d386550cca021413943a7874e0dbe1b78016875b005c17bc2471cfd076e1c6837f002e076c1d6803507ee07341d282f7110622bc34b43f7802e073400b80e5003e4ec401184ec875b0eb40e642f7947a07342d3809b0f19076e1c6837f07ee00d400b81db0e1a108c238897501ca0bdc27f4423802e108c4ba43f783b60fdc44186cb1fbd0fde00b81cd087a1a5c31886ef0b450ede0098fde83b707741fb801703b625d436e86db26de0f5c1db8ad288471b6c36e83b703990fde00b81cd074e0dbe7ba8dfe81974ee4065836d18de340a00bc01706de008c1798684875739547c88e5287530ea494383f723ce10148f043a987520eac8f2840723bd0fde20883ff23e1005e00b81d7108a04c6292814c802f108c00b80e18a4a4dea00bc1dd084604c430280e1071a1e647678525029a1c1438081b90c161b842a7862f0886150c3448ec1106220cc9078eef0efe21a4506801714ee0fdc34a8f4d13811a2652e8a5b26da2952221c6531d8220c44198eef0f0221a4328868914ee110a329c6f51ca118be15a85430c7918160ed87710ca6169c3b6447988f21ada098c1dd084603841c686050f3218bc09881b902991e6630292dc8c7b34c472d836506ce31b2302c5250845087610e86c723b5168e2d192470c0918be317863d06ce188a247c2f31d3a026c24747939c1a0c3a31ad03b08064742247c6db0f1a3a721bac67d1d3104c6247837502624db431a41f38dc607ca3c6c43d11111de66f48deb1bda32743738a768a5714ac1e08cb91c7e38f472186eb14ed1cb624d857e871b0e344ba87790e591e2664b8dcf1b963b2c689477b99be350c7498bbb1d963a5a3bcc30b05e60bdc1c681931e7d1cb673f838c8a573a541e08e40892b197432d827f25aa19e45cc44559d2a0cb46a38bbf08aa3a7a1c6c42324ee12541c687b4892b3b6c211c3f114550406080822b043e451a080d00f04264082018c0310201105e0b5816d0a062ce42954413892a104c2118417083a410a37bcefd1e5a3d0c39644158ef21bdc2018415239d1de68e490350812471a25fc7e3097e009a24ac413092a10642089054892b411c20f91e68843108424a849b15e51086590849715d9106e0c4927e812303c404844138842106c209841520b1106e829841b23fd1dce33386331fa51bde81b83fd20711b1e37b86c68ee310f4329476fa03e0ffc80e476d8cc6061a3b5d05d043e4652021c0431d09) (q (ReplayFast.packedGroup 6 0x48621cfc6ef0c750abe04482ae820f147408342af994a0abc6b3838d18220ce4572863707aa1c146e6852509710d760448ca5055f0abc19b8c10855f005c1c68ae51ace022419d8ca484cb02241bf42538d020aba0edc1db0b9e30120edc1db1baa174456c86370e0a0f5429284cd1b81076e132808919320cdc6ae8d151bba0db42e88ad90bca4c346eb8593127e24f40ef8ddb0c1a19f41298715038606ec0e2888b170220cc3e381490ca20b242d786c3073e13141ae81da84cb37742f28dd70e1202242e88c9915b20cdc6ae81df1bb6094c0dc81c317020b6422b82651bb1115e2f28dd70c1a3774986845706c648446dc45ed8c72163a24ac66527420a8c24a45e58bca22bc56c45e58b9e30142e8c089067232622e7c089002e2b641c68d5d067632621edc3db22be107c202900c83cb2edc1598b1683a702245e9402783ca074c01345b7844208d480d459f8112042a2c0ca83066e2a721bcc06d06f113d61088f4e8123024427a455b80723f3a27fc79d01bd13e62f683f8870f0e1c87b84e121e913b614782e089c73a2c55e44c9a06e101481c4475853e2c7a21acadf15ca2a5c55f8ae115ce0d9c9b643fb89fe2b2a0bdc05502f50446152829f05290226044811124d50fb60c9866f07d905ee0d1817a87db01fc67143b38a8e49421bec54d066505de371817681134aec044436b8c26168a125c24b0b3e17a21b4c4e30c890cce372923d0d7e4502198c3f923e9092e2ce824b07d90cb61fc913a85e31e0c09a42df8c260fea044c08906fa0dac28c84228437086c42885c2812f19f404b41c18cda338a044c6f301120da4938865c83170ecc0c58768831b294c62c80cf1c91050610c91c481134aec0444091838206fc59e408981220cb4044409189f20226048814106d602245158dff0a3219c403f8fb4811302240c6420b9bfe0f1413f92d50ce201fc0e082df16d9063657c8535161d02460489268805306340148fb8812302240a080910a46146426440918de649a493880911456064c3298dfe82231bcc380811105e24aa419841a98c361b8c33e85b710d61a94112862e828306a42d586f30e020bc43798141066506a61be843506d611d492b92670de61bfc30580890a3215d494481a9150e2be45818b1d04162ad20d4c53b16022bd454081a909da3e7441844c98a6614ec57b44758112499c26485190b5607ac23a44c989921466343833d0789132617085ab03d6132429d85cf15ae4cf424d84ad22a113fe56183c1157d121e167899488eb15a41708a6d16462c0c5878b21260e155c8aa44558a76356a223c53f135d0df622a837d1d71082e173820a886b1bcc93880890b560f8429d84470869115637992711455111e2d583e1037e070459f44359502070c53443b38316404a1b7c36f0a3210d4804436f844a084c115901883430dbc0d043a78cee11521bdcfd714ad0d0e1d98446860b070c22a42f783860bda17cc86911161a9a17bc60f074d0b3e4188833241e21a43534089a5760222105c4b10d6504ce2ad930a81230be41bd93a5259102267f2926704160dac044808f8ca228aa044c20f062a082c1c083430f821ddc3df921d06d60b3c09980910702083c18a85430a76023c78880890326109c93f8eb90d2e0a94185823f225a1d2c89840919e22182c00b8091185230946018c2d18421bd43414091812237143b68e4081230c1404882f7172e38b41ddc1c304a50bde3c881c314ae20c490793191b9e0fec2138e52812338ac27f8ba10dd2070c21382f701210c167148dc91c9a393c24d84270a9a1b9417b9250859f22bc00b85810bca388c2e8825284173f94933820a84cf2e2c0e18c12841704cc18286c706d60b3c133820b0782121a105c771041637146bc8e3d1c4e390c27b82e38f0e1f7c447886b0d4d082e1dc83bb05c637046e784d50a9a082c78f42e3877614cc71283e30f124c42133c3050e3e0dac13342cf86d60c14099877b0de6005c23a83c10a761e346f38dd318122e146f684b10dd2070c16782e3131111d61b5830502661dec00b877108ea3714612876d9c7a2e6c71383e303861ba43bc809088eb1dec00b877107761db46e08d75184211d45cb476d8d0e1e5c1e243fb8eda0fea3cbc7910386295c4188833241e21a498c920b0936373a3c8cb7f0dea2e8a3c4c54d03391dee133871f878212e223ac49b038611d49054305a4ce0c12265c49116d90c163bd8133002e1e2429d878d0f2e0fcc4188833241e21a41828ded0d4e3582182c3f3106621a4418920f060a361c3538e66860b0fcc41c879110621dfc2c984b10a161ba427b871f09960c1462947978a6a39d23c4c36b0ef604cc00b853b1bd6399474d8c511cba12c437485930c1e181c3c48a508f1b183430c8de68f1320e4182879109951dee1b5813304ce1dc43bd8d791c7a0fcc4188833241e21a472186a78cfa1a9a3bdc77b0936370a3bdc77b04fd1e0698c932507e51dee0c183ba8ef319f472147718c1a18646e4426784ce39023b6d30901dd1a9e3538f888deb126c2a6938a8ba338040e18441888217445cd46c786d637fa35ec52325b91ade30592e28d671ba44c446938332383a211c4230a6614d457c46899066031c93c8f1c8283005c0a04687a5ee4962341cbb918a519664e68539188519566c385331b09194e03f8eae8793) (ReplayFast.packedGroup 6 0xd7460680b914fa18ec93381db013230240cc8525182619f405d8eeb24ed02ee33e81f70dd6182c1c6886b10ce1f7c90781730bc23e247d7813509c20d7c127838f0542464a04cc03b071a0064044835d025e02e453e926703b62f4c305835d071a3034609867d2632223444787df0e6205cc04c8135084e300205cc38d01122f4c606860b0c6e304c605867d0212219c35282b124fe49dc26b40198032499c0ed4019803222bc91185250a4602e429d81788173022464e833915b900661ae803b025e0064172833902ee02ec09e86ed025e182c01d835d0a4a148c56e8dc50c6e12c46f280b902fd04f62928de68177006419c8571027a2b8431b85231b9202ec6fb413d870204f4291853b1b9d04f619c860b027a14ec0c286370a46371a0c2c52315ad05de1ae803b025e006419c860b0e021b3c0bb81850c6e2b9c57093190cfa223c398809915aa3c9c2d4418586ba05dc0c28df703763724973857c837715c405d4185825e05dc01d835d0032182c0c2936725ce14420c2c3810b2604f40c28831236e12c46e792e70c3906161f983b90a762d2c6e7413d8b260ce4172854d0cfa04243c4813d271620c443384b1093212741f98a570d4a070c0e282c282ef00ec1ae812f0032136c0bb803b067204bc0c286370a562b720c2c03b0e021b3c097860b06ba1a4c6f68de71bca042441881d682ef0d7401d812f00320ce40c28dc515ae0b2431b8176830b00ec0c28de7032e160a0c2c35d007604bc00c82e506721bb4258817f0c1604f42c981850c6e14d456d4185807637940cb854e82ff182c1c68df715ce37b431b82c91be2099c4c440198c16022447e88ff1942329c33e817f111e00643988c9f0c6e2a5c9998b4f0cde1cec29285230a3505fe7d793190a8e482464e40198cfa164c374888b111a223c41987df0e62295c79e85dd0d4a0c0c0dd81c507ca13d49c680190f0904be01d838d07aa2da4097852c82f3022464b833915ad04be09786ff16d20f54365842f1b6d04be01d838d07aa2da437f86f103b64954044835d025e05dc25880bb194e37dc6f882e504ce13020bbc0891b9e371c6e48771192e2dfc08481c308a104be01d83d516d249541ae812f1b9e371c6e481a915ae194426a412f96d204bc29d8dec825f2da437f86f103b6495405dc4a30962022429d8c9d0f1a379c17280b98b2604f201dc35d015e00ec05c8b691ac214fc4ff853b042e356a01dc03b0172022419b8b69193a02ec29e8c9f192a14ec1258c968177022401d833701722da464e8ca711fe23f42d58185025e328438c904f0dc6164c24382cf05f2076c29d8303037607141f9938d0a7a1e241f283dc8173182c01d8089017231fc1728339157e18dc3188d631ad235942c9813d021220c405d83f2821319f4373920f0efe04247c4413d8cfa1b9c3f089f3111a0c647c440bb898a02ec2918d5a82130c6413940bb895e0ee426284d11ab502e63058089066e0cf454b86370c62327c6508ca70dc6164c24382cf05f2181c18183b9271a12bc2628fcd192d00ee0448bed11c2238c5e9833b14fa304c1b386e70172302c084860b0c62303433e8f470b264db40f982cf0c0e04cc446888f112605dc01d87df0e620c5c18e819f038e3cf435287e10efa0e6c23f8389058228e43e8871b07ce157405d817e821302245e9833b14fa304c1b38b6918120424291853b18050426609922d209e30340ed867d0b2618349b6854d027a05dc0dc817881732fb40448bd3067629f431b80b916d2302205ccbed01122f4c19d8a7d0c6e15c429d84f30496300a057c089015e329c04480af002e2a5c0848c9d06ba02e464f81a9025e488c650412f811204ba0c2c089025e48b205cc089015e042464e8017152e0d740ff80b90c2a06120ffc089193a005c54b835d0cde344417a81e308ce13bc2538c950b320fdc25c40b9811202bc0848c9d18fe0d7400b8a97057a2d3c05c818599424bc4097c5230a4d02e6044867d0dc602e2084c089015e31fc1ae8017152e0af42928ed1194e1c1437086ef0c1618ec65084570cfa2d3c05cc13305f20d7c27f8ec8815f005c1ae8109067602bc56e85251da22b9c38286e10dde0d9c305863b15c2115c33e813314cd02be00b810906762b9c084833b002e0d6c57086eb06ba0d9c33e8f47111e224c39887c3015e02e4305846714ce0ae41c581ff030a12644d2844315a902e600b81330132299c17a8ad4815f042419d801706b62b841ae8f47111e1cc444687df11161f1c419867d06ce1bac459808915be10d405c85930c0e06e40f982730d4a3cf41cd803b035639fc24980af062e067c55789a5025e44d21adc10906761bbc38080170a4616a2084c01706ba2afc0848d631ad206a46b286ef1da2358422a87008213022400b8abf06ba0d6c6b0810916e219bc68882f503c6119c6ac84a70b320fdc27784b989320402084c35b1ac2042422ac52308a9042600b8abf1ad21b9c9788d650cfa18546b48017157e0adc044933310d2219c3ce920f0e2a0d7c06f810886b7022400b8ecf0a4a1c04368897513fe150c6ad80ed06b5115e0f1814c86bb0d746f5845714364b9c2eb445789fa0d761578def1bfa0d746b3838d0112304465282e50dce14949338ed124461c140ed86cf1bea182c31d82c91712070c4c48995096220ec6e687a32486))))) (q (q (q (ReplayFast.packedGroup 6 0x19f433c8b2a80ab199c0e740298b2a01fc5b684910051001e00380548013095c33c834d01fa1ee43608893128d001e004826d145637fc1c683c500f6198c334866d000e015c96a865b03ba197421181c3115e0ed430683a680f701ec211838d078a37fc515800904da109c45792d50072196c7e186ff1fbe182c31b830b060a197203dc00904da01ec6ff8a2b084e1c3401c855b0cb6106c2b0407b871a0f1400481bd1bfe28ac13684270e1a00e432d8f5f01360a947d140579bfe002451586630cd219b400392d503ba197402b8035856e06fc30d83bc801317cc515807b00aa109c90883ed0cba00242118035011a077430d838d0415023616e862d03aa4bba01ac07b00aa28ac21392110012108c1f6865d00fe19c4046803508563d0496a859504fe0774185861b09963ee2046c08d05ba0c2c77c4009915e17b45678697001101ee02a844101121894047857506720e347004073866e2a0202ac68700aa022419b85b480b70a840ea40578ac619ea02ac3c5002e108c044833b0b6900de373836d0a29009e2858f1880173b94002c6d50d961b4c36b800503b205843629392800b1b4c7c6802725821c1c337800b0b3a3e1c2f485c3006e0a34002846d258a20142b2872308761a841ae8407083a17fc392886500b638dc2a18a44806f019c38384490b8d002e3838027089619bc136800b0546015414085bf050e0a9415389b708f610ac9238491243e1d0c99085d51d4a1594282872b091a00dc3ab807a80ab002c01392c111ca1b5c36986cb0daa19bc0b083cb09de3a942aa8055053248cc79240558e121c1c151855900aa09b4002846d050600d439185650422015c156872a80af19d434f82330d762c5c09b8aba80171b4c7c68707004e19bc00582971a820c7c00289ad1e49002e36986cb0e0e009c33785bf00160a544db847b0d6a0a84923921f0e5617fc14e8ea50ac20a7c2ac8609099e17641a4825e801716fc013844b04da015c0399323243e485401a85d51d4a15843878729055a0aa41ce810300161564400863f04b901ce013828d0cde16fc136847300e604449628707248e4c842158ea50ac21594391874325b21564395847f03460ab4267834902ea3d5a039c7070b7e19bc23992470856009c14686750d7601cc15483b10baa3a942b08565099e1c9c391874325b20d240ba816680e71c1c2df866f08e6491c2158027051a112c96286750d961b4c3049321258223943848ea50aca1c8c3a1855901ae1a7c9ec85d92689015e0a180270cde09b403980ad0e0e16fc23992470856015c0889321258a3a942b084cf0e46048c3a18559069211fc5aa411185560ec43954057851a1c1c2df8473248e10ac96088e500ae04441d885d51d4a158426787270e46048c3a1834902cf1fec1bc40578cea15947cd8f9f1e923e642948f970762015c1cd83fd27063dbc3fa840a815b1c1c2df8473248e0a3496088e5055a002c15481671f363e7c7a4931d1f323dbc2ec80ad0745059e005811102874b1420b855282231c1c2df8473248e4c8496088e508964b1406bc72705fa1c8a039c28d2646487c01a8ea50ac215942a9870f055a05ac055872b055218fc244817b0ab1009e03f81c1084e01fc33781111e3e11dc1e580d702ce01cc01381432559035e0888f1f0796035c0bb411182f201fc337811105aa484c01a842e82f3065403f80230b3a05f4437817882fb1b2c93e8e590e0105e6256848500e505de013807282c3172438586de827b16fc1eb412f802e4bfc3b340998132132205dcc510c1a312a05cc40f0641026620f840d239d01d63b287468077007c012870900ce00ec03a8099017200d4792837f054a0e341498635055a1c2c31986b88173156402a86990da61b2c3838709003e008c012842b248e3ecc3a185d50e4e10043de843b0a0a1ad435580690aca058439586090e42133c2ec845b02fa0e5490a872881331a64385870705460834154829d0ac2173426780350aca0aac036842b088a1c8439586bb0e86129402b856b02fa1ca203ac03b003e019c38387090046009403a820d05520a742678035072215949238fb309c608943938fb10aaa4abc1bb871c80eb007c033803b0e0e008c01280991e4a01d49238fb30e86175439383ff095a14943924099803e019c2ac80990e561c1c3848565043202e401a870f06be0dfc152838d0ac20a4c31f928316622ccc136869d0d3e07cc75540b98e56156436986cb0e0e10ac92387430c12176459740998e12008c15682a7099e158493e83190a060a841a4856504322a4a01dc0190d963e4c00f80670e0e1c240118025007610ec316820d0ab2026405c8c9f152e328c6538ca10d021b8c39586ad054e159493e85610422140c1a589890e8214bc64d40b98e12007c0338025041a156404c80b915c237dc1b684cf06fe0e3424540b98e12026438381f715c62b9c340836d1f6e0ab4267409998d22abc0fb8d1a80771b2c5a3401980760e34044835d025e182c00c8bd301321bbc911850718261b9c93392711da2076c6018c090962153405d80b910d6219c3ed920f09d60c6c3ac40bb871a02244578a7d24ce076c7d88c130dde3b44604854d17a61b9c60582b1044a0adc5c78b3d026a4eb424a40b9859a1a9460086750cf204d42d086630829026601d838d011200645e9812f0c16) (q (ReplayFast.packedGroup 6 0x313430a8b45056e083c01a80b122ae01ec127863a8163022410780d1095a314401b8c4d0c2a00d45ec829d03ee02c48a69281025a18ea058c20f01a200dc6268035016218ec33085c9242e02240808bd903ee4514204900880f72d140688c51056e00dc626913f007307dc07a40378dde02da01ac07b0dde3e4c01a80390e1203e45a280d118a200dc54382b7026a1a9443488332736312c21789c6806b01ec5a280d118a200dc5438135015200d47d88c4a80f703e45a280d118a200dc5438135189a185409180a901fe214c03d412381a2314401b8a87189a18540918bf501f204d45a28bcf17b205cc3ef886b2665048e01b838101ad03e60688c51026a19e46294037915e02245ec8123189603446288b45026a313433b8c53006e03e209bc367026503e607c80a8824722bc0688c51026a0fac6198c53189a3024309832b06650346068808917b22d145439257189a499c6198c0907c610f462586330cce4e7410d81e681fb18447c289910d1500261b6800881f300e494640f581122f6206bc0b501122a845648a86816b02245108c89067a2f62055d2ff035502a605480ab0c6e02fa054cab5016a341c1c68be9015a49a405440b5811202d2055c0ab016e02b4377870501ae4892055c089015503be9ce81e681af351431b86391a86351c68c80b7015a499c3678d351a92021c1dc80d589a2001a05acc7306762ad2055c0ab17d2034405a8ab4815731cc05580d18c7202fe0568704816f02b438040b5871a341c19d8c72815b148c00340ab86722ad2054c33918e502960308f7709a10276377863126ed024e30c867d09ee4c2435140878c3210e2041cc8f026901c60389005015640ba038c0a7014a44ca02ac52500e201542c5407180e215ba02ac63300aa161c38240818b2e0da42ed40718c66492a028cb5714f2298c0e18aa2809301c45948bc5037a3162014c6790ce200a2023c0e51cfe0654023893080873e2435f80ee805b126c30c8e328057150c4e6401d803a015c8bc802b017e02a4109818922b100ae097802f003a435402b9179015a0c0481d8043005a049c4dd912100d602d4028802b236a0c8c39b87390e5e1d3c06a804906260c3c14381e123423a741cc8f3480930204975804922b2472c0cf81cb1d6500ae1808051033600ac170829b051a021c18886690db642b416b4051a1aa448405a802d21660554068402b84da0c4c14690b302aa00aa021c02f061e1b742698195000d00be072801d00ae02b402884e322f200bc81d8119021e02dc3af90fd1342257c8908ebb106a4d1c8d0402f803a015c056805109c645e401791b501ae39cc4d180ed097900be028801d00ae00bc086875f134203b4041402f80a202b4271801d0602015c8bc9139005e42cc04e873d0ea6024c3af8340805f0a34945915904da010c01740d7814e043449990fd01f2448205bc01d00ae04640878e730ebe2a52028c01d00ae014407a80fd01ae043405b411185c21c34147814c82071c14358870c81fb015c00e80f5017e014405680e503021d8c15a80fd204608ac8a4828d0252425c4dd8153221903f618c821f18ce0a6c8158349200626ec09440f580a2007402b810f016f1d7c07280ed0c4d02a68bc82192369014600e805700a21d8c08c8e7280a3313c056801d00ae02fc1c280d901ae04340728725028a014405b9023045608d48a480a9232102de39282130442087c808905901531ad4051c4ed0e1901460288213043e4044801828d0542028c7f7405186764634811910d21da02a4028806b02ea1d2497982a110c6464a051c17500d60cec10f905b1ff6414c24180b701464ba206bd129043e401a05fd179043e40ea056d25f003a3df405f82f312ea051a049cd05110102364f5867d13cd021667d8cf50cee33e2041c543153500761bf801d05e625d492f8045854a03ea020c29b08e900fe033801b007e042c092403d95162b3419b8aa4803b0074152829f00ce00f4020829104e203f4022833d0119011659d8339169900761bf8057054a0a7c3b1801d01260114041801b0159020e049801d053e0a941bf87090106021477281ee810b0a4418f87011eb21b443f7408386fe0a9414f80570ec6007404982ad03d203f41388081010a065427d8f6100710116022808303d21d3407e40838e12035c0f78291063e020a06bc66f052a10bc0414045809601141488110815b3414278401d8042007402b829f0ec6395c1bf835f01ae2a5468288ef09e202b4380870501ea1b3c36686ef09a206dc56685bf037207ac565924f26da096a06bc0d7066e024c010801d00ae0a7c3b182ad1cae0dfc1af8d0509e202b4380870501ea1b3c36686ef0c1613440db8aa50b7e06e40f58aa304c6493c9b6825319ed035e010801d00ae0a7c3b18e5706fe0d7c0498d0509e21c0438286cf0d9a1bbc0db8a8b037202b407a84d10b7e2a240f5936d249e2a3a056c025003a056c17d40939a0a23ba02bc2a9015a0534056829d01260a8c72b80d71d6e03f438086ef055608348ec826300ae19cc59640d78126138c08180d6822309c407e410385464be207eca6114c60cdc53240d7a4460832049c29d012608bc11580ad22a5024e06b92230126083206bd031044a4044056d2231f05026e7c485e30d49023e54181bf16810236044833b166d01ee434933280af) (ReplayFast.packedGroup 6 0x16ac05d83e30c6e2aac38086cd22c206f45af819900a503560158d0524d2334438280a70b5602ec1f186371556488c03888510b7e1a6438086cb19ce126c286916123de06f40e08b5e814f34149348cd100e20ee401587050c1633bc2c985af10721e3c6538b1319ce14340d640718e021b3c934807101aa029c673819709a21a5206ac699003200ac038870124d2058c967818503761c0436586cf24d203542688197085e188a0ddc6cf19be065c26885f4830b00ac1f1867d00e21a6438086e10e0a49a42d5815b05ee0674912835f0aae2b3c5a9416380e21a6401587051a0a49a40b192251992056c1af8acf07762d420b1c0711a0a49a40c28163198d061638286370309058e38086cf014d01c638086cf00e2029e2b880d480e31c0436780d5067201c40cc81bb020101c634c8019005605f491187051a0a49a40e281bf0cfa19dc1fc8019037e058c03881c70bb2042c05e90d9058e4372038c3810546073c11d823f014e072c806902f20523fc4219810d00e1072e1f18e671102190a053c23f0476072c4de840d0806029c8d4843322b9073e31d87831665072e11d823f137a029c0e58419234e10cc8ad41cba35610cc8b041638032072c0e381d903ae073c0b1910883b30f8c2298e6683af00640b18ff6839f1064206910502c70c6c154816283970c742ec91091fee106488241c78ea21dbc20c840d2301071600c87051a0a13e4030802d095906fe1fc81bf23f247b4201905a837f06fc8f1840d209106fe1ff841920a106ee124870482af1c0436780d480571c04367802d01aa00ac382922324d206ec0ab8639038a1c140ab86330c720ee4015817d0c16488c93481bf005606ec38281570c7218cc93492230c1605f401683b903960ce401f85ee838b2d6419c8a70837f2a940e38b2482af1c1491181bf02ae1cea0dfc1bb077200b4015817d0e0a182c38086e124463414934820f0c6e072c0df85331cf906fe0df8f1d0a662eca0dfc45d106220e4419920f0f1e21a40df81c3038a2f245d48b5917962e1c2868759048a126c21483710d520aec21241bf90761e8c41c87951062483c22e830902e20b9400c8907199633d4679849b0eb215342a88d99044606fa0e5cce11d222ef40e3c2e5038628da0e0d211094d06fe286872c837700b438086cb2446484431041b78e021b2c797419f8e0a18e468281b6805b3414349402b9626488c1c6800b005614f460e402b871a002c0cf922318be15340158c290e021b8436586cf1e4e303462a8427110604d40168c5c833f00ac9118d05186e0fc4714402b871a488c0158197244105f60be8007019a06640cf8100819f29640678e4e836f066407f41a3a44618ec382419f8a021c120c2c199020100fe6829269032600fa0bfc339028d05f60668cfe82f73fec82b84e7209905e67d8838d002e0b841ae81470a3a05e40bd83e30676363a0bdcfb1071a005c0bd814682f3005c0a3838d02f207dc0bdc33b1b5905e68b78225045e451490f901e82ef33cc1f18cce82eb05d410c821f1fe905d67f9822f21d505ce879821f1ff905ae0b5902d043e45b20b5c219093d059e97392710d9e3c9c301416596d20e7c7684161804212ec28b415b8c3202fc7c4415581120b42065c0cb02c6076a0a9c4910a8e49ea0a6c51f0321051e0a68b21088e050e0a1814d1642039c2e54143a5c2054a078c0f102862a3a078c14702a603c463c830e82a7001c0a6c123028f26bc29c8b16828b022472b414381122aa209bc60d06c5013e027875482470654080d26701ff149495d803f807e23ba07cc1990abe019c47740f381f24b9c07940f9800e03cc0ca926701e64aec29280f90a4a4aec0b292c511dd03e69338d330aed01e603c888281eb1a6400c405380a619bc27788ee81df16dc81e821f22f902ee01b87730031020e2618006806f01ec01b8c0a80f7022464f8017071a2b7c19d8d62806f022464f8019066e0ce46b181df15bd00d66b083751b0d002e005805d18a200d42f68a87181200dc626861724ce163c61986331896001c03d927118361b2c441405d806a020c044803500ba312c33792a118360014386405d97b202c46198c530dda2ddc02e85a71835017601a86711e02314c054836d0499002e0058c4d01ae02b496e400b80ba035c05d860b006a03bc33782db00163bda077cc510c26302205dcc4b0c1e302202ec00718a602ec6288bf501122f647a38c09111e1cc444687df0cfa00d405f85a31896306c02e83cf18663eec0fd8a86817f164c33e888b111a223c41987df0e620fcc79e83fd0d4502ee0448007017e082405d40bf8c72035a05dcc0918660f8c5ec80350cd617341fc81cd01de2a1a03dc593270220c43bf81fd01e900e6375867d026d00d603d808917b2034401b8c4d006a00e42cd80bb0d9a1b643838a8726ba0f840f581f70c76453201cc039150e01ee05f863700f502c63a2800680f7302462580d118a200dc626926718660f8c629832b033900e660480350072083c03d83e1049e00d4107803900f60f8401b812d242e3134058822b24ce30cc1f19281203d02c601c821300f500e60688c51006e313430a820f006a07ac941866107ea171405884ad031200e419485bf0e7d02c601b820f25060fd45a280d118a20adc626808917b207dc8b783e31f9501ee0688c51006e))) (q (ReplayFast.packedGroup 6 0x2d845e892d2810301b429b894112ca25e44bd83e30dd219dc3098080817702ec4978969018e14dc4b940c780d601bc034806d08b2262c5b0879b12e62074298898c817701ac037806900da237c0a5879b103a02ec4a5894d0a62256205dc53712520cdc1978902814f052c466853711a50286292870d2576085410089810a8e028405383530f921f2c3ed83350176240419b8922817701b4034854108b2488c22e80bb004e249c5b0896c817701a4036891f16c20d72053c06f00d2245448889170a82142c489846108de4302050c8cf0a6a234a04dcb1300b90266955927c8123323c7728f2f2422024449d896112ba258c4a48a75077e186442a409180de01b42a0893912a2255c3248954811f09e43864083a582239202ec0ad0029014e044889880a330a400b8afc808714fc44b403f8e12128201bc6e90dda2a92016c3c310a2104a015c7610ded00560158705005a0e3400a86331a0a00dc61a85930c722a0c9348bd503ee076c61e860b0e021b3436592231e5e07ac5a0808f0b6203f421e8831107604d43bf87a10cbe4d2433a865704aa0a8c13b914905620ffc1b79281228500de382802d071a18e400a8037033e00fc302800a806f1c14016838d0c6618e400a802b0e021b2c9118d0524d2067c01f800b1e5e07ac1e3803709ae143402181f70a7e270a021d14907f23d14048403797b600dc0fb83e30a1a0fe48c4402d871a010c00a802b0e0a182c6829269005a2f545f0867d00a62f6c31b8bd314f201447d78333111e04d43989333191e2cda028c0151a0a49a45ea805117c1014e021801524d200b45f0802b1a0a2f54029805d17a60f8c0498237033901c62a3858880a700549348be1005634145ea92cf17a5014600a85470a9a482402e402d802a010c01587010dc23414028805303b600b45f2807106be3b6c0058533186101c633e871502b6223c61a873106d64afc60b402d9a0a014c0ed8051002a010c01587010d9e0db4346815b111e30d4398836b182e3c9c610802d0105014e0288019008600ac00a92cf005a0172028c02b002a341461e8c1307c6488c016800b0a1a0cac024c5690661010e00a804307e24b9c01689d10a7e002a021c043002a0e34016800a808715c400340159626055c180802b0e0a182c38086cb2446341400a80430c7218cc9408851006e067c79781eb0e761abc358865f078e0f6c1b783e100922c141be8b2680870054021870524d2014c67680510c6e16fc1579281028e029c682922310a200ac9348ccf07c61c043658ce5038214341ed822b2099014e00a804300561c1438092231a0a014c31b8851006e39a41f18071005a0d1c91891f480e33414734850d005a3a52029c04302fd014600a804324461c14682926919da333c5ae86370b7e0abc428814702ee06f48b0850d00e100561dc8043060200ac0be87050c161c0437086d12446341493483810b56164c029805119f600545ae80c703863c740d2883f107631ec3d1830905d202649408147078e07ac1b7875d260102663058f1d10761e840e18ccf0b26083c1ae81770e2e177c0fc87852596263c3d4826126c609dc05082ca802b3414021805324d201446678cfb0056164c2d583b902fa1c1430587010dc21b349118099002a0d740dc81770b6620c441d877f0f461c5c0f6817119ee19d459a8c7a8133010c029926900a234146678cfb077200ac0a382d31062483c6478cf70d020914038c0a719c9014638086cb1e5e3414911870510a249a431c928100a616ac18087010d9607ac02883c700e20dbc079886f07b501c638086cb0205014e382833900a618e40cf803f0e0a18e438086cb11060eb2029c2e50056164c1dc817d0e0a182c0298fd70b65014e02187050672051c1ae82e50056164c2d5860b0e021b8468281b9038600545d586c9174200b497385fa802b1c04365921105b2005438086cf07ae05bc08c84d2808701c4934804300a6029c04c8167000d02660b180538086014c03883b900561c143058d0524d218dc016867d01320fcc4188833241e21a404d4099817633249678cde808701c438287010d9e010c4d6927701e9010e38281930c6e01c4021823f24d234143ae816109e2035491188510e021b2c0c28699021a1c343af81990131010e68280710e0a064c31b80d50056014c33e83b90c161c0437086cb07220d7c38a870d111620cc0f983f3006e126c1d58e610cc6010c749419382c61c1403885bb0e75058e34c81a280a71c140388053135a00b438086cf01eb001c76f84d280a7058c6828185032603d4029850d0a7e28ea029c053005a05f401582e506721c1459186371d2e0dec0e181b917820b640b741859a0a1cd204cc1ad00320c6404c41639a0a49a40b188ef02c600b402980710326061419c8b230a7e26c20c2c02b0e021b2c91187051a0a49a431b816102160614382823f047605ba0c2c85107721a643868199030a06b603a8018833311ac25341858d32006418e91091ff60f8c2ec840900be39aa0b0c16107b1058e029807102fa1c140b192810232044c12090d1063a432a0b1c70500e226b41cb40f986360c748e882a92311035668292690b49029e682926903324a04477405380e21c0436792230e0a34149348cd1014e16ac31b85bf0176214406a80530a1603e46614053805634149348cd10e0a) (q (ReplayFast.packedGroup 6 0x21cc95d852516d24b74305845d261619f4008406f866e4aec070890880a70224007801711ba005c29292dd0e0a4dec47a845d0c1600e4479400f801e003429c88b4801f022400685390676240a006c09b0002226c00680010136003c44d40038002000c4be85391155000e015800300a614e44b8406b8a7224a2001c00300a601bc42c87b90a72026c035806d125233ac48c8545036a2532037c06f00da01f4323864b00fe117402a92f112f6147c29a896280ff01bc036864714ea192c320897308ba14d4377862d26ee257203ec53912f1014e015800100de01b4451805310421e2c00188a70c8e29d445480551149014e00088a100d601bc29a8531113a1d1444f402b800214fc29988a080230cdc485400f866e014a006c897002e2254044833b1131000e332800101061c32000c09b000200340448003001e01bc036803f06fe004401580a91192247447c8367233a01f448d82b9053646c203ec8830a7a244a015c00f0006004401f806b00d201b401588db12160d841a787cb066a1e2c5b0899d15f602544c68a75133500ae007800300220dfc035806f00d20d9488f90b102ba44dc035806d19d61f2c19a802b11aa14cc469402b80d201b41c4827a802324b42998928800715ac036808f0022000c04c802a800701b404780110006243c044837f11f20d9c8d14003802201b4047806b00061b945e1808900da01fa001c06d0022023c0018069214e057c0ae807d124e041c03fc37f11f60db48d1407d802201b40478365005709948d14011801e01fc22e801100fa00ac46a854b11a500ae007807f08ba004403e802b0152152c48c402b802201fc22e808f001e01ac034806d06a21f2c19a878b010200ac347898314ea09f4314897e8103023c03f845d0022000c034806d0112495c1bf909d02ba348c8978579233d01f6035806900da24d446d891d06a21f2c19a8b6124ae2672008c00f0102004404c854d0e2201f2040c08f0006022c040407fa4ce01fa045c0910112022a048c36706da243a045c8fb06ca23e2040c06900da022c040826501424272045c15f174a001a040c91d126a01a403690a9055a024484e407f801e01fc03e808b010225ba045c06b00da153437189171cee249a03fc5cd140e023c00180a702ba0994050806d225e01fc8cf8579130e022c3408982814f01a403682ef0bb2424405082a92139023e00192ad0006003c32793730e19000e0078003011e3f04135408f8006193c472870c8117003c045402b80d601a403680b0800701ac0368239223600ac001808f014e445a058c92d130e02a446a898519d62d6c5b040a78006003c2b9808a811f348c231865f0689022e035806900da24b44c380a911aa33ac3e5833516c202544c2400380da01ac88e8003130e260c38886790d0244444c2845d1fba0dfa001c06b00da08e400780030ae6445a015c8e5001e1934015407f88c612a203ec06b00d201b449689870152235473b8ceb0dc61f2c22e833524ae2d844c2402b84722394386846911d5003e037802b00d2003c03690a300fa0a9c863407d801e01bc034802b001a01b485182a5216201fc86180b1011500ae006800f005601f411c82a110524ab203ec00f047201a40368ee1001a01f414f837f06aa3bc441486f3068501f6007807f00fa261c299897c805701fc006800f00d20a9c05d86f10de61bbc1bf845d140e0a8c053802b2536023a05dc00d054e0a940538d531eca4ab43838258814f01fc006800f00d601a48439089210a02863888099926a2474048c3610112242a047c08f002201a404590bd09ce4202047c069216a42bc83f84e712ce25bc2a5896481171c440088987010315244be407f8162159a006c207001901f6034806d2152429c388909c8023249c4b78365122d003e03f800d91e2253c29b8970800301ac037806d0002323c0068f2f24221c34007828b00fa44540538c8f001a004203ecc8f001a3cbc9578214801f323c0069211001e11141d0400f991e003400780118a3e0242007cc8f001a484479781b300d201bc03e8c8f001a1c34144908d050a42ac1368571029e0a94858800f217200442f581952115004603780690422089c11490951fda3864862400f80d201bc860800f05464252007c571029e01bc0348211001e17ac845400f8022003c03780690b0a0a9c85f90c7080a4a5203ecc8f001a4844222402ba13243242ec90ba801b01bc03488e5001a0264774400d80fe003415286f8801b2394037806d00190006037806d000223949b9800d85da3e2a000c14f0136020400b870d014200ac331814b0a4a12dc000846908de4b14238807d01763c0c2c84001829e01a40b48001025e0e84232800c8057149405080810e1a053c035806d0322023c04580c7272a00ac05d88ed2232444c20c8ffe80574e54053815d0dfa00ac2c893c11e95031e050857a814f05742f3408b814e0f5a006c08b001a01a40368feb214a034c84f40bb81160034035806f224a400486680d32245029e2dd85c1089d02860728080811f24ec2a089388103023c76785250e1a02840538081017611640a5806900da25444a488cd1272255c1e0861926c502ee2a0853712b502063868055085e1984978845d010201a403680c71199029e386806900da029c05d8055085e1984978845d0102031e490895712aa) (ReplayFast.packedGroup 6 0xa7c0098059003a08d405c820f1b56009c17090ef067601f478a8b69008a0152009c01d067601f4017804f00263c545b4805597fe2fc4005854d0ad24652009c04f005e409c00e820f0112015400980891e2a34ca009c04f005e409c044910f00ba044c087912b24be434c1bf815122fa0ad408b80130e050176027802f204e0074107808900ab02e4055837e809f00bc813801d067601f410792c52136005408b811f023a43c489590d3006705b4059809f02b200cc3ba402f80aa009c00e833b00fa00bc027802f045a0074044805d03560dfc193810f0625017610792fe80ab00748778dab008603bc18d8ff3005e009c00e833b00fa083c1708045009f2ff430f8bec808b02240e881e11e2a4bb42164043853e36aa017c02700fa495400c838d0c2e187c62e4027805e0e34013802f07e201a2020c04106fd009e02186f124ae0fe4107802f00aa029c02186fb009e011436583f124ae00bc013801d067602241fb888307920f5c03086b502d50156021802f041e1b4418692ff005e010c36886fb0de225d4044819b11dd013e00e833b008600bc1f88d5b0d9615044418d58808b00bc013807b003a009c19d80430de2362401783f11af61b4410780890a16011429280a0808b007419d80270bf1010e017803587e2010a017c01d00fa009c19d808901362fdc5f68bff24ae499c3738bf917e207dc2c983e303fa10f441f8847167620cc399866b005e2fbc2918f0107f20dfc5f182eb06da052419284df23a100be1e0844c804f007419d807d0cce026c01392570c663c545fc939d17e2086c1ba8bec804f026c3338055003a0cec92b86330dfe0fc478a939d0d9601fc1fc8027005e00d46d0402f8a9a35d42a0842f1ad9009e6b48daf06ea364200ec01d0112009c1f88c97005e006403c8202805f009c10783f10112001c0918622804f007403e81d2803b083c02e8123011201742b88027003a02544e1401d80ba3b3c1c6820f01123b4429283f10dde029c0278ccb197a142c01780450256116c00e404f841e01740538ed10da21b2c1f8852516d23b3c1c6808900ea0f7c1f1804506fe032c186804f242204f2022c20f014e3b44368897524be0114056407580ba3b44368897507e23b3c0448075196a150c4ef40ad9da21b4418785251d9e02241ac8d33048604a203ac20f00ba029c76886ef01120fdc03a40a7825e040203ac05d1da21bbc76783f900ba14945b4820f014e08bc115821f00ea45bc8a281c70d6a16fc0b240a780ba0fc4292838d0112413480f850b043240bc020837f0c7a40da050c02f061d017604c805c80ff199c3198705273a04fc03f409987e2001a02ec05d013202d203ec099004f0cf4044809b06720c0410780d71d9e3214649807d0aae3b443778c8d0d9e14943828c7f014218cc6488faf111a223c3ed8731004e0dac0aa8f271901028619e808901360ce4180820f01ae3b3c6428ed10dde323403e84b50da2322c29a81550a260404066824302720b9c3f78c66813314cc03e40958a7201f2048d167060e4382047c07d0a66002a045c54b0aae331a03fc08b0442084c03f91688117465411682350462452c812818922e5020638482f3035603ec0d384be80fb026c044808f00fa33540408cd301163b42040c089011e321c19e8bd701221b4418780ed010102462b880b6810314ec65b407d80fa1bbc048407d811e0224643833d17ae003c107807d012a078c7c18b530132336c31980550e0a3c54669813f0102326c30b807e813302240478c8705660cf45eb800f0dc6185433e813305f20d7c1b2879d01be31c204ac08f0112321c19e8bd7001e06ac63883650132336c30a8095015d0266319844e812b003c37180891f1219f444781330e622d4c1b582f51955023e19d808f06722fcc4e58090811f023c048ced1016d023e19d833917e6003c10780890da21bc43778d851f0601f40478d95076e357c1f180910c660fe40f340919abe185c0fb8d85041e366c170867d002245ec8bb84f922e9023e19d8d5f0dde01f430885930de21b440dc808b06760ce46c28bf303fa20fc41985b3061e0f040768d768117003c377807d03521b44365808919b6321c19e8bd712ea27842a288831955020e29280ac81030224972854d0676331203fc76b232a06240a0407d8112365c19d8cd680df022454f406d81122f5a029c08926bd010e7688006805707946cd4011a6724c5c5ba400f9bc6003c58c808919ba004419c8c488023003c58c838d0055003e029800f1d0618dc1f5804316d2397c7478e7b09363ec474483e305be3a34330859b047a0fe48f884a708be061a007c8af00223a2400b8c4905ca003c029801524ce148c72f843f1c7101ae0e6863900d32da4003405380a63a0c30c860f1d1e495c744405380863a3c3098fb11d11010e00b8c49039a3f9471c8cdd0a86291c7d6931480570cec6ce400f801e3672008c08919b9003e044930e801b14940034003991e1a5a000c001001a026c03540018006000400780891189003e0008003001e230c00b833b1159003e001800101120cdc4624001801a01a4036800f002200045b0879b0f42483c439853f000e1af422e89870cfa3d1c98586b712090006008800f002e00040158043001500ae007801100560cdc4c28fe512090046007805300de01a40368b610f42)))) (q (q (ReplayFast.packedGroup 6 0x140a1401380260fc403c40138026003c1b380530056001c647802300b60f4c9088fb70cf204d2011c00f15d6016470a40138062003c029844b0a7a150401f804707e22bdc64780130045011e0298054807f00ac62385d3029a39e2011c0231f8d00c60238f2f008e0c541c0802b0e0e00fc018813b05b60754222403187020c5402380311e5d011e2d58053005600149738081000e011c542408180a6005c07081cd01a201ee29d8c2280a70cdc03d800f005602240028a9f0102149410a898101c24b74248854700a64e2c66b4081800e02240028a9f00f6003c015925d0fba01fc35e81cd198a0ee46698cd70f02014a03dc02b00f6148c9b786cf0112001419b8703153e18dc66a407fa4ba35c203dc3370112335403d800f0056001c29282151302007497884910a8e2a7c66b8615271101f63098018805300a403ac619003101be24b8018805701bc04d8b691d9e3b44292860b0dc21bbc007807f003a4dec03e80190056366c6cb8d850cfa02fc049871302a611e2015c02b00de01fc00c852526f62da4044808100ea2f5a040c06f00fe0064007852526f6007403e8ed10dde1b3c767808900a60cdc66b8cc5010e2e4c33f407f800a022404d802b150a2b1c19b8a9e80fb022404d802b18823e546ca407b99aa1dcc66d4075988e182c31b86311882310c00780bf1e8d01be04d802b00ea01bc6c98337001501e619b805480df14fc0374075811217da037c089013600ac4e48a05066e2782033c005158d00ae1f88017000a0e92008c0110055019600b805d800a01ba02cd3130cf2008a02ac0051509013e1eb8077235d013600c8421094e46ca025c4110031011620680188087106400c403b883e006201cc409003100d61e0801880670afc0264031807e00ec9194019800a03cc0358018804f183401c4025907e177a011c88f0e622e0a00ec63716d1006e00e809b1b16005c00d8c36803b0014583401b81120cdc6654015811200145618d5b002a35ec31b8068802b001456180151afa003496e4015802a36046c180051586005c5f78c830b2619f4348815b04a2070c31e8d6b036a2dca00ac007000a038456140139c6a19e471b400180024daa002c089000a004c1fb86ef0069004e03e808f0026007403e8005004e0cec10780890a4200547678b691da204045fe8bff17e20aac28986cf0be2220408c84d1053a3e0c5fc88510cfa10dc112822f202d004e04d801d067601f45ff802717fa083c0448005054607d400c861f00260aa4155820d17f200940d781b11afe0d5c09a8be306da0682009c6ef1da21462002c09b000a0ab4009801b000a02241bf81ab24be012c06c8c0724c20bcc38486ef1fa202049ee401380360014044837f03561c2400985bd004e083c31d401b803a0cec03e801b17f207dc0138bfd000a0d7c009860b17fe0a9415681a903420bc45fb401b8dde3b449388518800b007419d807d0136006c0198043006200145fc86ef1da21464073819a800b026c00d80430062046401182a1003a0cec03e803317fe009c5fe80050089010e04d80330a46149428c40318136007419d807d00662ffc0138bfd000a049c02182a1244600c45fc4043a446083c940809b003a0cec03e803317fe009c5fe800517f207dc0d4867d17ee4bfc193812d044a1a5c8bb403380661e4c019801b01360074002820f004e04640328111004500ce00d811b041e026c013801b023e008c00e800500ca028c189401b800a083c00d8523024a04a40758066806307dc33e843122fd006e013820f00360594003401b804e006404d80050026007419d807d0c5600c45f7801b0df61bc43af850b17e100c6009862b004e006404d8005041e007419d804100464b1405383ef0062368c6da8d810a1e1d7c28e8d8f02f215346878ed28063083c013809b002618ac0208023258a0fbc00e833b006236bc0fb80548063083c013809b002618ac0208023006600c2020c04105c100ce07484b28063013c04d8005041e007419d8121024a4b14053851d0b5a497c00e86e7004e006404d8005067601f40fb805906da010c01890cf0066424a02cc0a9259e340a02ac09b000a083c013801d06760b845be82b721d60c6c8b5404f800a007404d833b00fa013c09481210a46149407293aa809f083c002801d01360cec03e80e3024a148c29292ff1cfe4eaa022c1f70cfa05cc18d917e8047001400e8175063a0c6c011404183c61d6a011d01b045e45aa002c00524ce167a010d1d50632463200dc01d067601f45ff8ed10016009c00c8bfd17f24b3c9338bf0800b007403e80bd0186001418880c101ee004c013833b06b20114061807d017a001418881050036083c76885690656019c0c54005817a030406280c30046006c01080f70026083c0208359061e07bc02785b90dbe1c1c002914e809f007403e80270676011637086fb0dde00545fe8bf917fe2f8c0fb80438d1a0bac1b683728083083c05e848113e900be04d82e080270074009831d063207dc19d807d013600bc5fc8f1516d248b45ff8bf10016148c2848bee805f026c00e8013063a08641108089005e010417f8dab021e43e2017c01d00260c6411080b901de043c18781170da21c0a009c013046a00bc895801d008602e408a8704805f010c0c08393005d010e0098059008500be00980591b56) (q (ReplayFast.packedGroup 6 0x47fc667805519c90106035800d003a0224305863100820cdc03481f319821d14291808f199e015c8f791cf00aa0ab467291f3042a3b4434d89eb0d9a0a9467b8545098e32c2034c01d00820cdc0448067042a004c4f34067803a003401287450036148c0448ce1008601542b691fc8083003400e800f00a6009432c807f0081014e006800f03e630b43a28523011e30ec02b91ef00aa002c10a84d8801b0074002800f0986003419b80070a862da410a8ed10c16274c4cf86ef06ce01ac4e681f313a1014626180070a8608544e1400d800a022400684c3000e150c10a89a0801b22bc261800d0112130c028869900a6182c0038543042a3b442c48695011a1b841d94053898601a2028c089000a130c003854316d208544d0863913d5013e002808900e50096002808900a100860448ce9066e315200ec0832446026c00e808900421d14047800123de015c646804f231a0094382404f8e8a022418e82052215008604d80151a0a0082012c04f003a0a8c120823b047e46b4829916504de4702010c09b004a0074044800107f247bc02b8c8d00a6480415682ab0041014e04d8089191a0004258805323aa0aa48c6831d0a120cfc0388da080a71c442b791fc804b026c027801d004a36bc6da807d23fe18dc6d492670002015c8f78851011e479401a8014809f026c00e8025000a02240078acd152a05140a3804f0cfa46349008319055a475200ec09b001e007437792dd1da2035c02a805300ce000200ed26701360094007800100aa00a400a808f013a026400e80d71b46368431b807d23e1007604d8005011200742898a951102025c883409d81360004014801500aa0224022805709ca368476881c90d9e081426981191ff1026604d80010052005404780250112003c04a927b0a8e0814883809719223234649938b1915025e18e831b230e0aa48e74095813601540058da31b3e01346448da100ea0674373867d05ca164c26e9330806f026c007816501ad009604d80050112003c3b9925724ce0004041937b0e0a2b3453d8acb152a00dc305859300ae0b9404a80550052035c00a81c90a26023c086910709be0c749c68024812b026c0008acd00ae47bc428808f07f64792049c09b001e0512026c00f01360134005408f8e8a21441d7408780ae01548f7407b8aae002203cc74507d203fa00bc017000d01ce0398a9a80a332f419b8050802f01b403c8017000a003c5404079802e022403c401780f6022400b801d01c214945b492dd0c16020604d801501020cdc6168c29184e015c7a38593031d020604d8015198232f465d80570b260b8c79e407b80ee001a03cc09b002a0cdc0028a9a80ef026c00a8089001e3b3c717406d8136003c0448c2e80bb1b8c372801a80b30b9c1728c7c801f003c04c4043803633842a68cf4801f003c1c6808902623b3c2928ed116d21bbc036807906fe01dc2df83f900f6016481b804323a1016602c805d207501ee8e59035008a471a03bcecf00f20e3476886ef0a4a0224036837f000a1b2c1f8801702ca220c1eb8077239640d402283f9238d01e600b847c801f01b41c68089002e003a036d25f05e6498406c868480cf1d1400a406595122a8c19b8aca80330ff400c4061880a006202ec4030031016e20e801880b30ffc00c405787c6006202ac50d0031014e2878018809f022402b404d81124aca023c49b00310106008800a807f0b3c1f9403187520062016c02d003100ae30780188053142c00c40278032149493d81c907d2029200fc061003100064928089000a3214562801717e2009c6c7865516d200746c880190c1618c46c4801b02121a4433e815b003e219c0e183710d4600043524027800a01ac56240238a6a0022009c539001100462998008801f001427140098046002400887731b36022464380190056004c6c985251302085400792f10a8e124437380971b2d004e0118009004e004a008c023003200240158011092208546c9849b1b3600a400a81cd00622b1a014c023001200ac0088491042a48ea008c023001200446cd8009004600a40334031811200240118c8707e20ce45f940298046002407081cd0051004e29d80148023008c0048d950022365c0098023001218c435e8b69005348ec00a40138012008c0334011801e008c00c8009012600440c180131b09008e0118027a5ce00aa011c007032e00aa00fc0bf1f5d004e1dc92df0029004600c800f0782060a004c013001e005c0448009070200ac002805d16220d9c3b980dd003e39fc93089750082078c1bf86d10022008c2478ed10099004e004805318821dcc6238019002630c40138c43000a2a14007863716d24b3c0054027804e014c00492f11881009e02985250a4601ec005401380a6002462083eb00a9002600480650012014c0364009801e014c0188013001200a46238b43004e310c0028a85182a027470f4029800a0e0418a802906fe00c4009801700220b84004800f06ce16ac01583cd009d00a6930802a8013004c018800f00a600ac2138d8d0052311c5a1813500122f9a014c381001e00c400984270056363400b8005004703c45358ab3162a00261758008802700c400780530056004c00b8c470046323c01481348047004c00b80530062311c0078c19191e04d4989888b182a387c09b809d1885004e00980310056) (ReplayFast.packedGroup 5 0x7c00b8119048e00ca01ac01900ae01fa019d0dd22c20c1c02840318016011c62e401ba5ba00c400d401f801e049c019801e8063003c9bd92dd00ea1c1430580890047008c036402187f2044c086810b02c2007c2569229032a002401090db00fe477c8f480570aae033c62f402180ee01b401a808500ae00840184085866243742ab818c810301fc03bc08d006a01da02fc0890e0a182c03a92dd26f6003c02f800d0096018404084db005201b401f856f24f500fe02a800b009a009404a833719be00fc67040818096182c933807e804b339419b802480ff000400d8073011a0fcc167807e80bf022403a92dd26f6003c25684ab1d9e3b4436786cd010201cc046805f09a20214004405f803612441dc846b2426017c0c181870cee39ba040c70526f612b476886cb0d9e4b7425580890c1601d40078029011601b6040806c811b00046648337186901ce0008073199d022e268808788d61c32042c53500ed01fe6688337187901d631b8704808b011403a803b00c240da022d039239e01148ea4075a07600e48e84073866e30ea035c5490aae0132008c011000101a619b8cc680cb026c032403d813600f2033c09b01ad018e04d84e280b3026c6d040018136000200ac09b0029014e04d8ac08087026c1bf40418136367a018c09b1b4d00b604d8dac8057026c53240258136368a00ec09b1b69004e0318e70802300140448580801b026c006801d001e0094027801300fe004406b4013800a003c00983370589004e002808900262682012c00d003a0224007802500da00ac5b48217009a4ea429f90fe80570034012806d0d7a0074044800f005a4ea419b802b19e900b603f8011009900ae006802500da148c35e808f0c6e182c3a2806b0112003c6778be119f633442c986e900ae47bc02a804d042a3b4430086cf0d9a081426984d10abe441c06d83b909be017c5288675010a09a402c402580d60074044804106ce00ac30586310c6e009401680070e8a148c04780312712022c0044031999e021c672402d80d6010400e83670056182c3188637004a022429282150b12151c9c4821c804b026c00e838507060034044800f004a2f746798ce908b61d14354886910e21e5401682151da2279c36785450d1232bc0da8b58805b006c670804300aa15fa015c01d00820d9c1c2806b01123c545b480070a461af410b8703005a023c30186cf0062163426983b90bfa0464015913d00ea33ca020c06b003a003c0208f1516d2001c35e821700a6019c19b865880a72da400385230e061b3c26883b9042e0074044800f00560cdc029801300fa2742015c0070c0616342fe802b0306))) (q (ReplayFast.packedGroup 4 0x3c0009223003234140088005000e051c00b867d07f2015c00191f88033001401e4017801e34140008011000a488c00b804300c60fe402a802900ce00dc00983d100f212ac02240178002003c68280110e1201547728036802b014c0028a7f066e2a62009c04f0029002e0028064801302240158a61066e298a003c0930003000476780091c1d00069bd8001095a0032000cd0501121244004807525ba4dec00785910026017400c801d0016009403e867d006a001c0008f89111a1f7c2ed859319be0cdc02040078096005a000c01f000e01ec0004007870a44ec0478006803f067419683850081007600c8013008e01cc02b801b80aa153402440198062006419b8ce1008e33ca00cc02d008e016200bc05b00c200fc03f4013809a011c6328cfb066e0072004d37b002e002476886cf0d9613443a2856f24f6021c0d940098e0a4b7400b808f0e8a017c044807526f6003c2568567001a00648fa800900d6004c00080c9008e01a200cc01b011e1d143058039003200d403f803102f60464123800900d6024200dc7450409005e93380890e0a182c03a92dd26f6003c00b84ad0046020200bc01b001e4dec96e80750e0a182c044805f00420fe40068035221203e4007937b25ba01d4382860b0112006c006803500be00841fc8007032a) (q (ReplayFast.packedGroup 3 0x15c00687051da21b3c00a80050d6a00ba002c0050012004400b80290026134c268820503e24b0c1c3807b217609d44159162802f01ec8fa4015801600042c28100801b004400c80570019002e9118d05000e000400780890022006402b800b001b006c033400b801e341400080110112006402b800500060024003805d001a1c1476882150d9e1b2c00b803b0052004c0478027058a4a0400587731e4e051c0378014801707ac00581c32019005e03882150032015c00480170c7607ac0058883002a1504009808f058a070c8b0401780ae1dcc0a3806f1f5e00544468f270fb613a40094015800a0052001c089036e) (ReplayFast.packedGroup 0 0x20c00592231a0a0fe40448003000e000400780110032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41190 : (runProg 6 (evenMask 217) (s41190,get4 s41190 0) p41190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h87 h94 h100 h109 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s41190 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3668,Z6773,(R u1 Z4 1)⟩,⟨(R Z943 u23 23),Z4980,Z7845,(R Z943 u23 23)⟩,⟨Z1821,(R Z5352 u100 100),Z1821,Z1821⟩,⟨Z2661,Z5710,Z2661,Z2661⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3866,Z6916,(R (R Z294 u69 69) u72 72)⟩,⟨Z1103,Z5078,Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5432,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,(R Z5825 u109 109),Z2836,Z2836⟩⟩,⟨⟨Z519,Z4331,Z7263,Z519⟩,⟨Z1288,(R Z5156 u127 127),Z1288,Z1288⟩,⟨Z2239,Z5511,Z2239,Z2239⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6148,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z758,Z4655,Z7605,Z758⟩,⟨Z1606,(R Z5249 u100 100),Z1606,Z1606⟩,⟨Z2485,Z5614,Z2485,Z2485⟩,⟨Z3495,Z6448,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z6813,(R u65 Z31 65)⟩,⟨(R u28 Z979 28),Z5005,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1837,Z5373,Z1837,Z1837⟩,⟨Z2689,Z5735,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z337 7),(R Z4091 u109 109),Z6975,(R u7 Z337 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5095,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2053,(R Z5449 u100 100),Z2053,Z2053⟩,⟨Z2897,(R Z5849 u127 127),Z2897,Z2897⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4427,Z7366,(R (R u76 Z593 76) u92 92)⟩,⟨Z1358,Z5175,Z1358,Z1358⟩,⟨(R u76 Z2281 76),(R Z5534 u109 109),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3320,Z6224,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z817 1),Z4906,Z7656,(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5274,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z5633,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,Z6520,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,Z6856,(R u65 Z64 65)⟩,⟨Z1006,(R Z5031 u109 109),Z1006,Z1006⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5391 u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2738,Z5771,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),(R Z4187 u127 127),Z7023,(R u65 Z424 65)⟩,⟨Z1202,Z5116,Z1202,Z1202⟩,⟨(R u121 Z2125 121),Z5470,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),Z5988,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z625,(R (R Z4483 u100 100) u109 109),Z7492,Z625⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z5199,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5565 u109 109) u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3359,Z6292,Z3359,Z3359⟩⟩,⟨⟨Z879,(R Z4936 u127 127),Z7723,Z879⟩,⟨Z1726,(R Z5297 u127 127),Z1726,Z1726⟩,⟨Z2605,(R Z5663 u100 100),Z2605,Z2605⟩,⟨Z3583,Z6620,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z164,Z3823,Z6885,Z164⟩,⟨(R Z1049 u23 23),Z5057,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1953,Z5412,Z1953,Z1953⟩,⟨(R u126 Z2803 126),Z5796,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z476,(R Z4265 u100 100),Z7167,Z476⟩,⟨(R Z1234 u72 72),(R Z5133 u100 100),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2194,Z5489,Z2194,Z2194⟩,⟨Z3018,Z6056,Z3018,Z3018⟩⟩,⟨⟨Z689,Z4575,Z7548,Z689⟩,⟨Z1554,Z5222,Z1554,Z1554⟩,⟨Z2425,(R Z5591 u100 100),Z2425,Z2425⟩,⟨Z3425,Z6360,Z3425,Z3425⟩⟩,⟨⟨Z907,(R Z4958 u109 109),Z7801,Z907⟩,⟨Z1771,(R Z5326 u127 127),Z1771,Z1771⟩,⟨Z2638,(R (R Z5683 u100 100) u109 109),Z2638,Z2638⟩,⟨Z3620,Z6700,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3690,Z6793,(R u1 Z10 1)⟩,⟨(R u87 Z956 87),Z4986,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1825,(R Z5356 u100 100),Z1825,Z1825⟩,⟨Z2665,(R Z5716 u127 127),Z2665,Z2665⟩⟩,⟨⟨(R Z298 u69 69),Z3881,Z6931,(R Z298 u69 69)⟩,⟨Z1109,Z5082,Z1109,Z1109⟩,⟨(R u7 Z1993 7),Z5436,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u23 23),(R (R Z5831 u109 109) u127 127),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z535,Z4359,Z7274,Z535⟩,⟨(R (R Z1313 u30 30) u58 58),Z5161,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2243,Z5515,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6172,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z780 u12 12),Z4675,Z7614,(R Z780 u12 12)⟩,⟨(R u28 Z1623 28),(R Z5255 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5619,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3503,Z6468,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z6822,Z35⟩,⟨Z983,(R Z5011 u127 127),Z983,Z983⟩,⟨Z1844,Z5377,Z1844,Z1844⟩,⟨Z2693,Z5756,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z341 7),Z4111,Z6981,(R u7 Z341 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5099,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5454,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5863,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4439 u109 109),Z7419,(R (R u76 Z597 76) u92 92)⟩,⟨Z1381,(R Z5182 u127 127),Z1381,Z1381⟩,⟨(R u46 Z2299 46),Z5544,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3325,Z6240,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z845 65),(R Z4913 u109 109),Z7663,(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5280,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R Z5642 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,Z6572,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,Z6862,(R u65 Z68 65)⟩,⟨Z1015,Z5036,Z1015,Z1015⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R Z5396 u109 109) u127 127),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5778 u127 127),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4199,Z7035,(R u65 Z431 65)⟩,⟨(R Z1206 u23 23),Z5120,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u46 Z2154 46),Z5475,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6008,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z4515,Z7497,(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨Z1461,(R Z5207 u127 127),Z1461,Z1461⟩,⟨Z2402,(R Z5571 u127 127),Z2402,Z2402⟩,⟨Z3378,Z6308,Z3378,Z3378⟩⟩,⟨⟨Z887,(R Z4944 u109 109),Z7771,Z887⟩,⟨Z1743,Z5304,Z1743,Z1743⟩,⟨(R Z2611 u122 122),(R Z5667 u100 100),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3593,Z6640,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,Z6889,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5063,Z1067,Z1067⟩,⟨Z1960,(R Z5419 u100 100),Z1960,Z1960⟩,⟨(R u126 Z2812 126),Z5804,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4283 u109 109),Z7206,(R u76 Z480 76)⟩,⟨(R u57 Z1244 57),Z5138,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2210,Z5494,Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z6080,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4599,Z7564,(R (R Z704 u94 94) u110 110)⟩,⟨Z1563,(R Z5227 u109 109),Z1563,Z1563⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z5597 u100 100) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3443,Z6392,Z3443,Z3443⟩⟩,⟨⟨Z911,Z4962,Z7812,Z911⟩,⟨Z1788,Z5333,Z1788,Z1788⟩,⟨Z2643,(R Z5689 u100 100),Z2643,Z2643⟩,⟨Z3639,Z6713,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,Z6802,(R u1 Z14 1)⟩,⟨Z971,(R Z4992 u100 100),Z971,Z971⟩,⟨Z1829,(R Z5360 u100 100),Z1829,Z1829⟩,⟨Z2670,(R Z5726 u109 109),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z306 7),Z3885,Z6959,(R u7 Z306 7)⟩,⟨(R Z1123 u94 94),(R Z5087 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5440,Z2030,Z2030⟩,⟨(R u87 Z2855 87),Z5838,(R u87 Z2855 87),(R u87 Z2855 87)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4375 u100 100),Z7334,(R u76 Z576 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5166 u109 109),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z5520 u127 127),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3231,Z6188,Z3231,Z3231⟩⟩,⟨⟨(R Z784 u12 12),Z4695,Z7628,(R Z784 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5261,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5624 u127 127),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3519,Z6484,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,Z6835,(R u1 Z39 1)⟩,⟨(R u28 Z988 28),Z5016,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1885,(R Z5382 u109 109),Z1885,Z1885⟩,⟨(R u124 Z2701 124),(R Z5762 u109 109),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z387,Z4139,Z7003,Z387⟩,⟨Z1182,Z5105,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z5461,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2917,Z5956,Z2917,Z2917⟩⟩,⟨⟨Z605,Z4453,Z7433,Z605⟩,⟨(R Z1390 u92 92),Z5187,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2321 u61 61),(R Z5550 u127 127),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3335,Z6260,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z853 65),(R Z4920 u127 127),Z7699,(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5286 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5647,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3563,Z6588,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,Z6868,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1021 u92 92),(R Z5041 u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1928,Z5400,Z1928,Z1928⟩,⟨Z2757,Z5783,Z2757,Z2757⟩⟩,⟨⟨(R Z461 u12 12),(R Z4221 u109 109),Z7103,(R Z461 u12 12)⟩,⟨(R u87 Z1212 87),Z5124,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5480 u127 127),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2957 121),Z6024,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z653,Z4531,Z7517,Z653⟩,⟨(R (R Z1471 u30 30) u61 61),Z5213,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2409,(R Z5580 u127 127),Z2409,Z2409⟩,⟨Z3386,Z6328,Z3386,Z3386⟩⟩,⟨⟨Z895,Z4949,Z7778,Z895⟩,⟨Z1756,(R Z5311 u127 127),Z1756,Z1756⟩,⟨Z2620,(R (R Z5672 u100 100) u109 109),Z2620,Z2620⟩,⟨Z3608,Z6656,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z247,Z3831,Z6894,Z247⟩,⟨Z1079,Z5068,Z1079,Z1079⟩,⟨Z1969,(R Z5423 u109 109),Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R Z5815 u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z485,Z4299,Z7225,Z485⟩,⟨(R u121 Z1265 121),Z5144,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z5499,Z2224,Z2224⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6100,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4623 u109 109),Z7584,(R u7 Z714 7)⟩,⟨Z1572,(R Z5235 u100 100),Z1572,Z1572⟩,⟨Z2454,Z5601,Z2454,Z2454⟩,⟨Z3467,Z6416,Z3467,Z3467⟩⟩,⟨⟨Z915,(R Z4967 u100 100),Z7825,Z915⟩,⟨Z1805,Z5343,Z1805,Z1805⟩,⟨Z2648,(R (R Z5697 u100 100) u127 127),Z2648,Z2648⟩,⟨Z3647,Z6741,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z6807,(R u1 Z18 1)⟩,⟨(R u28 Z975 28),(R Z4997 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1833,(R Z5365 u109 109),Z1833,Z1833⟩,⟨Z2678,(R (R Z5731 u109 109) u127 127),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z315 7),Z4063,Z6968,(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),Z5091,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,(R Z5445 u100 100),Z2044,Z2044⟩,⟨Z2878,Z5843,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z583 76),(R Z4391 u109 109),Z7339,(R u76 Z583 76)⟩,⟨(R u28 Z1346 28),(R (R Z5171 u109 109) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u124 Z2274 124),(R Z5525 u100 100),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6208,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z803 76),Z4711,Z7652,(R u76 Z803 76)⟩,⟨Z1659,(R Z5269 u109 109),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z5628 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3525,Z6504,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,Z6851,(R u1 Z43 1)⟩,⟨Z999,Z5025,Z999,Z999⟩,⟨Z1895,Z5386,Z1895,Z1895⟩,⟨(R u124 Z2710 124),(R (R Z5767 u109 109) u127 127),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z404 1),Z4173,Z7016,(R u1 Z404 1)⟩,⟨Z1197,Z5111,Z1197,Z1197⟩,⟨(R u121 Z2112 121),Z5466,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u128 128),Z5972,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z620,(R Z4471 u100 100),Z7457,Z620⟩,⟨(R u28 Z1396 28),Z5194,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5559 u109 109),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3352,Z6276,Z3352,Z3352⟩⟩,⟨⟨Z864,Z4930,Z7708,Z864⟩,⟨Z1712,(R (R Z5291 u109 109) u127 127),Z1712,Z1712⟩,⟨Z2590,(R Z5654 u100 100),Z2590,Z2590⟩,⟨Z3570,Z6604,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z6879,Z141⟩,⟨Z1041,(R Z5050 u127 127),Z1041,Z1041⟩,⟨(R u46 Z1935 46),(R Z5407 u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2769,(R Z5790 u109 109),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z469 76),(R Z4249 u127 127),Z7145,(R u76 Z469 76)⟩,⟨Z1219,(R Z5129 u100 100),Z1219,Z1219⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5484 u109 109),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z6040,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,(R Z4551 u127 127),Z7535,Z663⟩,⟨(R Z1496 u94 94),Z5217,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2415,(R Z5587 u100 100),Z2415,Z2415⟩,⟨Z3413,Z6344,Z3413,Z3413⟩⟩,⟨⟨Z903,(R Z4954 u100 100),Z7793,Z903⟩,⟨(R Z1761 u100 100),Z5320,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2632,(R Z5676 u100 100),Z2632,Z2632⟩,⟨Z3612,Z6672,Z3612,Z3612⟩⟩⟩,⟨⟨⟨Z269,Z3837,Z6898,Z269⟩,⟨(R Z1099 u54 54),Z5073,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1975 u110 110),Z5427,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2827,(R Z5820 u109 109),Z2827,Z2827⟩⟩,⟨⟨(R Z514 u12 12),Z4315,Z7246,(R Z514 u12 12)⟩,⟨(R u121 Z1274 121),Z5150,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2235,(R Z5505 u127 127),Z2235,Z2235⟩,⟨(R u121 Z3060 121),Z6120,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4635 u109 109),Z7601,(R u7 Z722 7)⟩,⟨(R Z1579 u23 23),Z5242,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2463,Z5610,Z2463,Z2463⟩,⟨Z3472,Z6432,Z3472,Z3472⟩⟩,⟨⟨(R Z938 u23 23),Z4975,Z7829,(R Z938 u23 23)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5347,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2656,(R Z5702 u100 100),Z2656,Z2656⟩,⟨Z3661,Z6759,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,Z6775,(R u1 Z5 1)⟩,⟨(R u87 Z948 87),Z4981,Z7847,(R u87 Z948 87)⟩,⟨Z1822,(R Z5353 u100 100),Z1822,Z1822⟩,⟨Z2662,Z5711,Z2662,Z2662⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3868,Z6920,(R (R Z295 u69 69) u72 72)⟩,⟨Z1105,Z5079,Z1105,Z1105⟩,⟨(R u7 Z1987 7),Z5433,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,(R (R Z5827 u109 109) u127 127),Z2837,Z2837⟩⟩,⟨⟨(R u76 Z522 76),(R Z4339 u109 109),Z7264,(R u76 Z522 76)⟩,⟨(R u28 Z1290 28),Z5158,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2240,Z5512,Z2240,Z2240⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6152,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z762,Z4659,Z7607,Z762⟩,⟨(R u28 Z1611 28),(R (R Z5250 u100 100) u109 109),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2487,(R Z5616 u127 127),Z2487,Z2487⟩,⟨Z3498,Z6452,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,Z6814,(R u65 Z32 65)⟩,⟨Z980,Z5006,Z980,Z980⟩,⟨Z1838,(R Z5374 u109 109),Z1838,Z1838⟩,⟨(R Z2690 u60 60),(R Z5737 u127 127),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u7 Z338 7),Z4095,Z6976,(R u7 Z338 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5096,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2055,(R Z5450 u100 100),Z2055,Z2055⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z5851 u127 127),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4431,Z7371,(R u76 Z594 76)⟩,⟨Z1359,(R Z5177 u127 127),Z1359,Z1359⟩,⟨(R u124 (R u76 Z2284 76) 124),Z5538,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3322,Z6228,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z823 1),Z4908,Z7657,(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),(R Z5276 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),Z5635,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,Z6524,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,Z6858,(R u65 Z65 65)⟩,⟨Z1008,(R Z5032 u109 109),Z1008,Z1008⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5392 u109 109),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5773 u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4191,Z7024,(R u65 Z427 65)⟩,⟨(R Z1203 u23 23),Z5117,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2136,(R Z5472 u127 127),Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z5996,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z631,(R Z4485 u100 100),Z7493,Z631⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u60 60),(R Z5200 u109 109),(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5566,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3372,Z6296,Z3372,Z3372⟩⟩,⟨⟨Z882,Z4937,Z7729,Z882⟩,⟨Z1729,Z5299,Z1729,Z1729⟩,⟨(R Z2607 u122 122),(R (R Z5664 u100 100) u109 109),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3585,Z6628,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3824,Z6886,(R Z165 u12 12)⟩,⟨Z1056,Z5058,Z1056,Z1056⟩,⟨Z1954,(R Z5414 u127 127),Z1954,Z1954⟩,⟨(R u126 Z2806 126),Z5798,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4267 u100 100),Z7172,(R u76 Z477 76)⟩,⟨Z1235,(R Z5134 u100 100),Z1235,Z1235⟩,⟨Z2196,Z5490,Z2196,Z2196⟩,⟨(R u57 Z3029 57),Z6060,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4579,Z7549,(R (R Z701 u94 94) u110 110)⟩,⟨Z1556,(R Z5223 u100 100),Z1556,Z1556⟩,⟨Z2426,(R Z5592 u100 100),Z2426,Z2426⟩,⟨Z3427,Z6368,Z3427,Z3427⟩⟩,⟨⟨Z908,Z4959,Z7802,Z908⟩,⟨Z1773,Z5327,Z1773,Z1773⟩,⟨Z2639,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2639,Z2639⟩,⟨Z3632,Z6704,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,Z6795,(R u1 Z11 1)⟩,⟨(R u87 Z961 87),Z4987,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1826,(R Z5357 u100 100),Z1826,Z1826⟩,⟨Z2666,(R Z5717 u109 109),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z302 7),Z3882,Z6940,(R u7 Z302 7)⟩,⟨Z1112,Z5083,Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z5437,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u23 23),(R Z5832 u109 109),(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4367 u127 127),Z7283,(R (R Z545 u67 67) u79 79)⟩,⟨Z1322,Z5162,Z1322,Z1322⟩,⟨Z2244,Z5516,Z2244,Z2244⟩,⟨(R u126 Z3197 126),Z6176,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z781 u12 12),Z4683,Z7616,(R Z781 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5257 u100 100) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5620,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3505,Z6472,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,Z6825,(R u1 Z36 1)⟩,⟨(R u28 Z984 28),(R Z5013 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1871,Z5378,Z1871,Z1871⟩,⟨(R u124 Z2694 124),Z5758,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4119 u127 127),Z6986,(R u7 Z342 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5101 u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5456 u109 109),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2910,(R Z5865 u127 127),Z2910,Z2910⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4441,Z7421,(R (R u76 Z598 76) u92 92)⟩,⟨Z1384,Z5183,Z1384,Z1384⟩,⟨(R u46 Z2304 46),Z5545,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3326,Z6244,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z847 65),Z4914,Z7669,(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5282,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,Z5643,Z2560,Z2560⟩,⟨Z3548,Z6576,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,Z6864,(R u65 Z69 65)⟩,⟨(R Z1017 u92 92),Z5037,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1924,Z5397,Z1924,Z1924⟩,⟨(R Z2745 u61 61),Z5779,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z436,Z4201,Z7049,Z436⟩,⟨(R Z1207 u23 23),Z5121,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R Z2160 u58 58),Z5476,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2954 121),Z6012,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z4519,Z7498,(R (R Z650 u69 69) u109 109)⟩,⟨Z1464,Z5208,Z1464,Z1464⟩,⟨Z2404,(R Z5576 u127 127),Z2404,Z2404⟩,⟨Z3382,Z6316,Z3382,Z3382⟩⟩,⟨⟨Z888,Z4945,Z7772,Z888⟩,⟨Z1744,(R Z5306 u127 127),Z1744,Z1744⟩,⟨(R Z2612 u122 122),(R Z5668 u100 100),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3594,Z6644,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,Z6890,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u69 69),(R Z5065 u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1962,Z5420,Z1962,Z1962⟩,⟨(R u126 Z2813 126),(R Z5806 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4287,Z7216,(R u76 Z481 76)⟩,⟨(R u57 Z1248 57),(R Z5140 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z5495,Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z6084,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4603,Z7579,(R u7 Z707 7)⟩,⟨Z1565,Z5230,Z1565,Z1565⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z5598,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3445,Z6400,Z3445,Z3445⟩⟩,⟨⟨Z912,Z4963,Z7813,Z912⟩,⟨Z1789,Z5336,Z1789,Z1789⟩,⟨Z2644,(R Z5690 u100 100),Z2644,Z2644⟩,⟨Z3642,Z6719,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3718,Z6803,(R u1 Z15 1)⟩,⟨(R u28 Z972 28),(R (R Z4994 u100 100) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1830,(R (R Z5362 u100 100) u127 127),Z1830,Z1830⟩,⟨Z2672,(R Z5727 u109 109),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z308 7),Z3886,Z6962,(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),Z5088,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,(R Z5442 u127 127),Z2038,Z2038⟩,⟨(R u87 Z2858 87),Z5839,(R u87 Z2858 87),(R u87 Z2858 87)⟩⟩,⟨⟨(R u76 Z577 76),Z4379,Z7335,(R u76 Z577 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5167 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2269,(R Z5522 u100 100),Z2269,Z2269⟩,⟨(R (R Z3232 u61 61) u64 64),Z6192,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z796 76),Z4699,Z7629,(R u76 Z796 76)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5264,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z5625 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,Z6488,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z6837,(R u1 Z40 1)⟩,⟨Z989,Z5018,Z989,Z989⟩,⟨Z1888,Z5383,Z1888,Z1888⟩,⟨(R u124 Z2703 124),(R Z5763 u109 109),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4141 u100 100),Z7005,(R u1 Z389 1)⟩,⟨Z1193,(R Z5107 u109 109),Z1193,Z1193⟩,⟨(R u57 Z2093 57),(R Z5463 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2920,Z5960,Z2920,Z2920⟩⟩,⟨⟨Z606,Z4457,Z7437,Z606⟩,⟨(R Z1391 u92 92),(R Z5189 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5551 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3339,Z6264,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z854 65),Z4923,Z7700,(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5287 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2584 u58 58),(R Z5649 u127 127),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3564,Z6592,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,Z6874,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1022 u92 92),(R Z5046 u127 127),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u46 Z1929 46),(R Z5402 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2764,(R Z5785 u127 127),Z2764,Z2764⟩⟩,⟨⟨(R Z462 u12 12),(R Z4223 u109 109),Z7105,(R Z462 u12 12)⟩,⟨(R u87 Z1213 87),(R Z5126 u127 127),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5481 u109 109),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u121 Z2958 121),Z6028,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z654,Z4535,Z7518,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5214 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2411,Z5581,Z2411,Z2411⟩,⟨Z3388,Z6332,Z3388,Z3388⟩⟩,⟨⟨Z897,(R Z4951 u127 127),Z7781,Z897⟩,⟨Z1757,(R Z5315 u100 100),Z1757,Z1757⟩,⟨Z2623,(R Z5673 u100 100),Z2623,Z2623⟩,⟨Z3609,Z6660,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z259,Z3832,Z6895,Z259⟩,⟨Z1082,Z5069,Z1082,Z1082⟩,⟨(R Z1971 u110 110),Z5424,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2821,(R Z5817 u109 109),Z2821,Z2821⟩⟩,⟨⟨Z486,Z4303,Z7226,Z486⟩,⟨(R u121 Z1268 121),Z5145,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,Z5500,Z2226,Z2226⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6104,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4627 u109 109),Z7585,(R u7 Z716 7)⟩,⟨(R Z1574 u23 23),Z5237,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u46 Z2456 46),(R Z5607 u127 127),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3469,Z6420,Z3469,Z3469⟩⟩,⟨⟨Z916,Z4968,Z7826,Z916⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5344 u109 109),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2649,(R Z5698 u100 100),Z2649,Z2649⟩,⟨Z3649,Z6751,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,Z6809,(R u65 Z21 65)⟩,⟨Z976,(R Z4999 u100 100),Z976,Z976⟩,⟨Z1834,Z5366,Z1834,Z1834⟩,⟨Z2679,Z5732,Z2679,Z2679⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4071,Z6969,(R (R u7 Z317 7) u23 23)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5092,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2047,(R (R Z5446 u100 100) u109 109),Z2047,Z2047⟩,⟨Z2884,Z5844,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z585 76),Z4411,Z7340,(R u76 Z585 76)⟩,⟨(R u28 Z1347 28),Z5172,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u76 Z2275 76),(R Z5527 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3317,Z6212,Z3317,Z3317⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z4719 u127 127),Z7653,(R (R Z808 u72 72) u79 79)⟩,⟨(R u1 Z1663 1),Z5270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2538 121),(R Z5629 u109 109),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3527,Z6508,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,Z6852,(R u1 Z45 1)⟩,⟨Z1000,(R Z5028 u127 127),Z1000,Z1000⟩,⟨Z1897,Z5387,Z1897,Z1897⟩,⟨(R Z2715 u100 100),Z5768,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u1 Z405 1),Z4177,Z7019,(R u1 Z405 1)⟩,⟨Z1198,Z5112,Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z5467,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2928 u128 128),Z5976,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z621,(R Z4475 u100 100),Z7470,Z621⟩,⟨(R u28 Z1399 28),Z5195,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5561 u109 109),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3353,Z6280,Z3353,Z3353⟩⟩,⟨⟨Z873,Z4932,Z7714,Z873⟩,⟨Z1720,Z5292,Z1720,Z1720⟩,⟨Z2598,(R (R Z5655 u100 100) u109 109),Z2598,Z2598⟩,⟨Z3575,Z6608,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,Z3818,Z6880,Z160⟩,⟨(R Z1044 u23 23),Z5051,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1937,Z5408,Z1937,Z1937⟩,⟨Z2770,(R Z5792 u109 109),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z470 76),(R Z4251 u127 127),Z7148,(R u76 Z470 76)⟩,⟨Z1221,(R (R Z5130 u100 100) u109 109),Z1221,Z1221⟩,⟨Z2189,(R Z5485 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z6044,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,(R Z4559 u109 109),Z7539,Z679⟩,⟨(R Z1498 u94 94),Z5218,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2417,(R Z5588 u100 100),Z2417,Z2417⟩,⟨Z3415,Z6348,Z3415,Z3415⟩⟩,⟨⟨Z904,Z4955,Z7795,Z904⟩,⟨(R Z1762 u100 100),Z5321,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2634,(R Z5677 u100 100),Z2634,Z2634⟩,⟨Z3613,Z6680,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z270,Z3841,Z6899,Z270⟩,⟨(R (R Z1100 u30 30) u54 54),Z5075,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1976 u110 110),Z5428,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2828,(R (R Z5822 u109 109) u127 127),Z2828,Z2828⟩⟩,⟨⟨(R Z515 u12 12),Z4319,Z7247,(R Z515 u12 12)⟩,⟨(R u121 Z1276 121),Z5151,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,(R Z5507 u127 127),Z2236,Z2236⟩,⟨(R u124 Z3105 124),Z6124,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4639 u109 109),Z7602,(R u7 Z723 7)⟩,⟨Z1580,Z5243,Z1580,Z1580⟩,⟨(R u46 Z2469 46),Z5611,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3473,Z6436,Z3473,Z3473⟩⟩,⟨⟨(R Z940 u23 23),Z4976,Z7832,(R Z940 u23 23)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5348,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2658,(R (R Z5704 u100 100) u127 127),Z2658,Z2658⟩,⟨Z3663,Z6760,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3671,Z6786,(R u1 Z6 1)⟩,⟨(R u87 Z950 87),(R Z4983 u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1823,(R Z5354 u100 100),Z1823,Z1823⟩,⟨Z2663,Z5712,Z2663,Z2663⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3875,Z6923,(R (R Z296 u69 69) u72 72)⟩,⟨Z1106,(R Z5080 u109 109),Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z5434,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,(R Z5828 u109 109),Z2839,Z2839⟩⟩,⟨⟨(R u76 Z523 76),Z4343,Z7265,(R u76 Z523 76)⟩,⟨(R u28 Z1291 28),Z5159,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2241,(R Z5513 u109 109),Z2241,Z2241⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6160,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z774,Z4663,Z7608,Z774⟩,⟨(R u28 Z1612 28),(R Z5251 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2489,(R Z5617 u109 109),Z2489,Z2489⟩,⟨Z3500,Z6460,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,Z6815,(R u65 Z33 65)⟩,⟨(R u28 Z981 28),Z5007,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1839,Z5375,Z1839,Z1839⟩,⟨(R Z2691 u60 60),(R Z5753 u109 109),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u7 Z339 7),Z4099,Z6978,(R u7 Z339 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5097,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2070,(R Z5451 u100 100),Z2070,Z2070⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z5859 u127 127),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4433,Z7384,(R (R u76 Z595 76) u92 92)⟩,⟨Z1367,Z5178,Z1367,Z1367⟩,⟨(R u124 (R u76 Z2287 76) 124),(R Z5541 u127 127),(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3323,Z6232,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z840 65),(R Z4909 u100 100),Z7659,(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5277 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),(R Z5637 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z6528,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,Z6859,(R u65 Z66 65)⟩,⟨Z1009,(R Z5033 u109 109),Z1009,Z1009⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z5393 u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5775,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4195,Z7025,(R u65 Z428 65)⟩,⟨(R Z1204 u23 23),Z5118,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u46 Z2141 46),(R Z5473 u109 109),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2941 57),Z6000,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4487 u100 100),Z7494,(R (R Z646 u69 69) u79 79)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),Z5201,(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5567,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3373,Z6300,Z3373,Z3373⟩⟩,⟨⟨Z884,(R Z4940 u100 100),Z7730,Z884⟩,⟨Z1734,(R Z5302 u127 127),Z1734,Z1734⟩,⟨(R Z2608 u122 122),(R Z5665 u100 100),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3589,Z6632,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3825,Z6887,(R Z166 u12 12)⟩,⟨Z1058,Z5060,Z1058,Z1058⟩,⟨Z1956,(R Z5416 u127 127),Z1956,Z1956⟩,⟨(R u126 Z2807 126),Z5799,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4271,Z7193,(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),(R Z5135 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z5491,Z2198,Z2198⟩,⟨(R u57 Z3030 57),Z6068,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4591 u109 109),Z7557,(R (R Z702 u94 94) u110 110)⟩,⟨Z1557,Z5224,Z1557,Z1557⟩,⟨Z2427,(R Z5593 u100 100),Z2427,Z2427⟩,⟨Z3428,Z6376,Z3428,Z3428⟩⟩,⟨⟨Z909,Z4960,Z7808,Z909⟩,⟨Z1779,Z5331,Z1779,Z1779⟩,⟨Z2640,(R Z5687 u100 100),Z2640,Z2640⟩,⟨Z3633,Z6708,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,Z6799,(R u1 Z12 1)⟩,⟨(R Z967 u67 67),Z4988,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1827,(R Z5358 u100 100),Z1827,Z1827⟩,⟨Z2667,Z5718,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z303 7),Z3883,Z6953,(R u7 Z303 7)⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z5438,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2851 u23 23),(R (R Z5834 u109 109) u127 127),(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u76 Z573 76),Z4369,Z7328,(R u76 Z573 76)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5164 u127 127),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2247,Z5517,Z2247,Z2247⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),Z6180,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨Z782,(R Z4691 u127 127),Z7623,Z782⟩,⟨Z1640,Z5258,Z1640,Z1640⟩,⟨(R (R Z2504 u110 110) u128 128),Z5621,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3506,Z6476,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z6831,(R u1 Z37 1)⟩,⟨(R u28 Z985 28),Z5014,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1873,Z5379,Z1873,Z1873⟩,⟨(R u124 Z2697 124),(R Z5760 u127 127),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u7 Z343 7),Z4123,Z6988,(R u7 Z343 7)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5102,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z5457,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2911,(R Z5867 u127 127),Z2911,Z2911⟩⟩,⟨⟨Z599,Z4443,Z7422,Z599⟩,⟨Z1386,Z5184,Z1386,Z1386⟩,⟨Z2310,Z5546,Z2310,Z2310⟩,⟨Z3328,Z6248,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z849 65),Z4917,Z7678,(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),(R Z5284 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z5644,Z2576,Z2576⟩,⟨Z3550,Z6580,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,Z6865,(R u65 Z70 65)⟩,⟨(R Z1018 u92 92),Z5038,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1925,Z5398,Z1925,Z1925⟩,⟨Z2748,Z5780,Z2748,Z2748⟩⟩,⟨⟨Z440,Z4211,Z7062,Z440⟩,⟨Z1208,Z5122,Z1208,Z1208⟩,⟨Z2164,Z5477,Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z6016,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z4523 u109 109),Z7499,(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5209,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2407,Z5577,Z2407,Z2407⟩,⟨Z3384,Z6320,Z3384,Z3384⟩⟩,⟨⟨Z892,Z4947,Z7775,Z892⟩,⟨Z1746,Z5307,Z1746,Z1746⟩,⟨Z2613,(R Z5669 u100 100),Z2613,Z2613⟩,⟨Z3596,Z6648,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,Z6892,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z5066,Z1076,Z1076⟩,⟨Z1963,Z5421,Z1963,Z1963⟩,⟨(R u126 Z2815 126),(R Z5810 u127 127),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4291,Z7223,(R u76 Z482 76)⟩,⟨(R u57 Z1253 57),Z5141,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2220,Z5496,Z2220,Z2220⟩,⟨(R u57 Z3034 57),Z6092,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4611,Z7580,(R u7 Z710 7)⟩,⟨Z1566,Z5231,Z1566,Z1566⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z5599,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3446,Z6404,Z3446,Z3446⟩⟩,⟨⟨Z913,(R Z4965 u127 127),Z7814,Z913⟩,⟨Z1790,(R Z5340 u100 100),Z1790,Z1790⟩,⟨Z2645,(R (R Z5692 u100 100) u127 127),Z2645,Z2645⟩,⟨Z3644,Z6725,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3719,Z6804,(R u1 Z16 1)⟩,⟨Z973,(R Z4995 u100 100),Z973,Z973⟩,⟨Z1831,Z5363,Z1831,Z1831⟩,⟨Z2673,(R Z5728 u109 109),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z310 7),Z4051,Z6965,(R u7 Z310 7)⟩,⟨(R Z1126 u94 94),Z5089,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,(R Z5443 u100 100),Z2041,Z2041⟩,⟨(R u87 Z2864 87),Z5840,(R u87 Z2864 87),(R u87 Z2864 87)⟩⟩,⟨⟨(R u76 Z579 76),Z4383,Z7337,(R u76 Z579 76)⟩,⟨Z1341,(R Z5168 u109 109),Z1341,Z1341⟩,⟨(R u124 Z2271 124),(R Z5523 u100 100),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6200,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4707 u127 127),Z7630,(R u76 Z797 76)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5267 u127 127),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),(R Z5626 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z6492,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z6848,(R u1 Z41 1)⟩,⟨(R u28 Z990 28),(R Z5020 u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1893,Z5384,Z1893,Z1893⟩,⟨Z2705,(R Z5764 u109 109),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z392 1),(R Z4159 u109 109),Z7006,(R u1 Z392 1)⟩,⟨Z1194,Z5108,Z1194,Z1194⟩,⟨(R u57 Z2095 57),Z5464,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2923,Z5964,Z2923,Z2923⟩⟩,⟨⟨Z609,(R Z4467 u127 127),Z7440,Z609⟩,⟨Z1393,(R Z5191 u127 127),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5552,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3341,Z6268,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z856 65),(R Z4925 u100 100),Z7701,(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5288 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5651 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3566,Z6596,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,Z6876,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5047,Z1023,Z1023⟩,⟨Z1931,Z5403,Z1931,Z1931⟩,⟨Z2766,(R Z5787 u127 127),Z2766,Z2766⟩⟩,⟨⟨(R Z464 u12 12),Z4227,Z7141,(R Z464 u12 12)⟩,⟨(R u87 Z1215 87),(R Z5127 u100 100),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2186 u122 122),(R Z5482 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2959 121),Z6032,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z657,Z4539,Z7519,Z657⟩,⟨Z1485,Z5215,Z1485,Z1485⟩,⟨Z2412,(R Z5583 u127 127),Z2412,Z2412⟩,⟨Z3390,Z6336,Z3390,Z3390⟩⟩,⟨⟨Z899,Z4952,Z7787,Z899⟩,⟨Z1758,Z5318,Z1758,Z1758⟩,⟨Z2626,(R Z5674 u100 100),Z2626,Z2626⟩,⟨Z3610,Z6664,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z267,Z3833,Z6896,Z267⟩,⟨Z1088,Z5070,Z1088,Z1088⟩,⟨(R Z1972 u110 110),Z5425,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2825,(R Z5818 u109 109),Z2825,Z2825⟩⟩,⟨⟨Z491,(R Z4311 u127 127),Z7241,Z491⟩,⟨(R u121 Z1270 121),Z5148,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z5502 u127 127),Z2230,Z2230⟩,⟨(R u121 Z3058 121),Z6108,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4631 u109 109),Z7586,(R u7 Z719 7)⟩,⟨(R Z1577 u23 23),(R Z5239 u109 109),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2459,Z5608,Z2459,Z2459⟩,⟨Z3470,Z6424,Z3470,Z3470⟩⟩,⟨⟨Z917,(R Z4971 u109 109),Z7827,Z917⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5345,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2651,(R Z5699 u100 100),Z2651,Z2651⟩,⟨Z3651,Z6753,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z6810,(R u65 Z22 65)⟩,⟨Z977,(R (R Z5001 u100 100) u127 127),Z977,Z977⟩,⟨Z1835,Z5368,Z1835,Z1835⟩,⟨Z2682,Z5733,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z335 7),Z4083,Z6973,(R u7 Z335 7)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5093,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2050,(R Z5447 u100 100),Z2050,Z2050⟩,⟨Z2885,(R Z5846 u127 127),Z2885,Z2885⟩⟩,⟨⟨(R u76 Z587 76),(R Z4419 u127 127),Z7342,(R u76 Z587 76)⟩,⟨(R u28 Z1349 28),Z5173,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z5529 u100 100),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3318,Z6216,Z3318,Z3318⟩⟩,⟨⟨Z811,(R Z4727 u127 127),Z7654,Z811⟩,⟨(R u1 Z1666 1),Z5271,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),(R (R Z5631 u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,Z6512,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,Z6854,(R u65 Z62 65)⟩,⟨Z1002,(R Z5029 u109 109),Z1002,Z1002⟩,⟨Z1903,(R Z5389 u127 127),Z1903,Z1903⟩,⟨Z2719,Z5769,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z415 65),Z4179,Z7021,(R u65 Z415 65)⟩,⟨Z1200,(R Z5114 u127 127),Z1200,Z1200⟩,⟨(R u121 Z2119 121),Z5468,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2929 u128 128),Z5980,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z623,(R Z4477 u100 100),Z7481,Z623⟩,⟨(R u28 Z1405 28),(R Z5196 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5562 u109 109),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3355,Z6284,Z3355,Z3355⟩⟩,⟨⟨Z875,Z4933,Z7715,Z875⟩,⟨Z1723,Z5293,Z1723,Z1723⟩,⟨Z2599,(R Z5656 u100 100),Z2599,Z2599⟩,⟨Z3579,Z6612,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3821,Z6881,(R Z162 u12 12)⟩,⟨(R Z1046 u23 23),(R Z5053 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1947 u54 54),Z5409,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2771,(R Z5793 u109 109),Z2771,Z2771⟩⟩,⟨⟨Z472,Z4255,Z7154,Z472⟩,⟨Z1223,(R Z5131 u100 100),Z1223,Z1223⟩,⟨Z2190,(R (R Z5487 u109 109) u127 127),Z2190,Z2190⟩,⟨(R u121 Z2963 121),Z6048,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,Z4567,Z7542,Z680⟩,⟨Z1499,Z5219,Z1499,Z1499⟩,⟨Z2420,(R Z5589 u100 100),Z2420,Z2420⟩,⟨Z3422,Z6352,Z3422,Z3422⟩⟩,⟨⟨Z905,Z4956,Z7798,Z905⟩,⟨(R Z1764 u100 100),Z5322,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2635,(R (R Z5679 u100 100) u127 127),Z2635,Z2635⟩,⟨Z3616,Z6684,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z291,Z3854,Z6900,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5076 u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R Z5430 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2830,(R Z5823 u109 109),Z2830,Z2830⟩⟩,⟨⟨(R Z517 u12 12),(R Z4321 u100 100),Z7261,(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),Z5152,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2237,(R Z5509 u100 100),Z2237,Z2237⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z6128,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4647 u109 109) u127 127),Z7603,(R u7 Z725 7)⟩,⟨(R u87 Z1584 87),(R Z5246 u127 127),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2472,Z5612,Z2472,Z2472⟩,⟨Z3488,Z6440,Z3488,Z3488⟩⟩,⟨⟨Z941,(R Z4978 u127 127),Z7843,Z941⟩,⟨Z1819,Z5349,Z1819,Z1819⟩,⟨Z2659,(R (R Z5706 u100 100) u127 127),Z2659,Z2659⟩,⟨Z3665,Z6763,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,Z6789,(R u1 Z7 1)⟩,⟨Z952,Z4984,Z952,Z952⟩,⟨Z1824,(R (R Z5355 u100 100) u109 109),Z1824,Z1824⟩,⟨Z2664,Z5714,Z2664,Z2664⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3880,Z6929,(R (R Z297 u69 69) u72 72)⟩,⟨Z1108,Z5081,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z5435 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2848 u23 23),(R Z5829 u109 109),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u76 Z529 76),Z4349,Z7273,(R u76 Z529 76)⟩,⟨(R u28 Z1302 28),Z5160,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,Z5514,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6168,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4671 u127 127),Z7613,(R Z779 u12 12)⟩,⟨Z1614,(R Z5253 u100 100),Z1614,Z1614⟩,⟨Z2498,Z5618,Z2498,Z2498⟩,⟨Z3501,Z6464,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3754,Z6816,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z982,Z5009,Z982,Z982⟩,⟨Z1843,Z5376,Z1843,Z1843⟩,⟨(R Z2692 u60 60),Z5754,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u7 Z340 7),Z4107,Z6979,(R u7 Z340 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5098,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R Z5453 u100 100) u127 127),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5861 u127 127),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4435,Z7414,(R (R u76 Z596 76) u92 92)⟩,⟨Z1379,Z5179,Z1379,Z1379⟩,⟨(R u46 Z2297 46),(R Z5543 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3324,Z6236,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z843 65),Z4911,Z7660,(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5278,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z5638,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,Z6532,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3792,Z6861,(R u65 Z67 65)⟩,⟨Z1012,(R (R Z5035 u109 109) u127 127),Z1012,Z1012⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z5394 u109 109),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5776,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4197,Z7026,(R u65 Z430 65)⟩,⟨(R Z1205 u23 23),(R Z5119 u109 109),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2151,Z5474,Z2151,Z2151⟩,⟨(R u57 Z2946 57),Z6004,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z4495 u100 100),Z7496,(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1447,Z5204,Z1447,Z1447⟩,⟨Z2401,Z5569,Z2401,Z2401⟩,⟨Z3375,Z6304,Z3375,Z3375⟩⟩,⟨⟨Z885,Z4941,Z7769,Z885⟩,⟨Z1735,Z5303,Z1735,Z1735⟩,⟨(R Z2610 u122 122),(R Z5666 u100 100),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3591,Z6636,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z3826,Z6888,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u87 Z1060 87),(R Z5061 u100 100),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z1957,Z5418,Z1957,Z1957⟩,⟨(R u126 Z2809 126),(R Z5801 u127 127),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4275,Z7202,(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),(R (R Z5137 u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5493 u127 127),Z2207,Z2207⟩,⟨(R u57 Z3031 57),Z6076,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4595,Z7561,(R (R Z703 u94 94) u110 110)⟩,⟨Z1560,Z5226,Z1560,Z1560⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z5595 u100 100),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,⟨Z3430,Z6380,Z3430,Z3430⟩⟩,⟨⟨Z910,Z4961,Z7810,Z910⟩,⟨Z1787,(R Z5332 u109 109),Z1787,Z1787⟩,⟨Z2642,(R Z5688 u100 100),Z2642,Z2642⟩,⟨Z3635,Z6712,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z6801,(R u1 Z13 1)⟩,⟨Z970,(R Z4990 u127 127),Z970,Z970⟩,⟨Z1828,(R Z5359 u100 100),Z1828,Z1828⟩,⟨Z2669,(R Z5725 u109 109),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z304 7),Z3884,Z6955,(R u7 Z304 7)⟩,⟨Z1115,Z5085,Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z5439,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,(R (R Z5836 u109 109) u127 127),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z574 76),Z4371,Z7330,(R u76 Z574 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5165 u109 109),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2253,Z5518,Z2253,Z2253⟩,⟨Z3228,Z6184,Z3228,Z3228⟩⟩,⟨⟨(R Z783 u12 12),Z4693,Z7625,(R Z783 u12 12)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5260 u109 109),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R Z2505 u128 128),Z5622,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3517,Z6480,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z6832,(R u1 Z38 1)⟩,⟨(R u28 Z987 28),Z5015,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1879,(R Z5381 u127 127),Z1879,Z1879⟩,⟨Z2699,(R Z5761 u109 109),Z2699,Z2699⟩⟩,⟨⟨(R u7 Z344 7),Z4127,Z7002,(R u7 Z344 7)⟩,⟨(R u87 Z1177 87),(R Z5103 u100 100),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2083,Z5459,Z2083,Z2083⟩,⟨Z2916,(R Z5870 u127 127),Z2916,Z2916⟩⟩,⟨⟨Z602,Z4447,Z7425,Z602⟩,⟨(R Z1389 u92 92),(R Z5186 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2313,Z5548,Z2313,Z2313⟩,⟨Z3333,Z6252,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z851 65),Z4918,Z7697,(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R Z5285 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z5646 u127 127),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3551,Z6584,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,Z6867,(R u65 Z71 65)⟩,⟨(R Z1020 u92 92),Z5039,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u46 Z1926 46),Z5399,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2755,(R Z5782 u127 127),Z2755,Z2755⟩⟩,⟨⟨Z459,Z4215,Z7098,Z459⟩,⟨(R u87 Z1209 87),Z5123,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2177,Z5478,Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z6020,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z652,Z4527,Z7508,Z652⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5210 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2408,Z5578,Z2408,Z2408⟩,⟨Z3385,Z6324,Z3385,Z3385⟩⟩,⟨⟨Z894,Z4948,Z7777,Z894⟩,⟨Z1755,(R Z5309 u127 127),Z1755,Z1755⟩,⟨Z2619,(R (R Z5671 u100 100) u127 127),Z2619,Z2619⟩,⟨Z3606,Z6652,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,Z6893,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z5067,Z1077,Z1077⟩,⟨Z1966,Z5422,Z1966,Z1966⟩,⟨(R u126 Z2816 126),(R Z5813 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z483,Z4295,Z7224,Z483⟩,⟨(R u57 Z1254 57),Z5142,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2222,(R Z5498 u127 127),Z2222,Z2222⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6096,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4619 u127 127),Z7581,(R u7 Z713 7)⟩,⟨Z1569,(R Z5234 u127 127),Z1569,Z1569⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z5600 u109 109),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3447,Z6408,Z3447,Z3447⟩⟩,⟨⟨Z914,Z4966,Z7823,Z914⟩,⟨Z1791,Z5342,Z1791,Z1791⟩,⟨Z2647,(R Z5695 u100 100),Z2647,Z2647⟩,⟨Z3645,Z6727,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3721,Z6805,(R u1 Z17 1)⟩,⟨Z974,(R Z4996 u100 100),Z974,Z974⟩,⟨Z1832,Z5364,Z1832,Z1832⟩,⟨Z2676,(R Z5729 u109 109),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z311 7),Z4059,Z6967,(R u7 Z311 7)⟩,⟨(R Z1127 u94 94),(R Z5090 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2042,(R Z5444 u100 100),Z2042,Z2042⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z5842 u127 127),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4387,Z7338,(R u76 Z581 76)⟩,⟨(R u28 Z1343 28),(R Z5169 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u76 Z2272 76),(R (R Z5524 u100 100) u109 109),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6204,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z800,Z4709,Z7639,Z800⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5268,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2518 57),(R Z5627 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z6500,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z6849,(R u1 Z42 1)⟩,⟨Z997,Z5022,Z997,Z997⟩,⟨Z1894,Z5385,Z1894,Z1894⟩,⟨(R u124 Z2707 124),(R Z5765 u109 109),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z398 1),Z4171,Z7015,(R u1 Z398 1)⟩,⟨Z1195,Z5110,Z1195,Z1195⟩,⟨(R u57 Z2099 57),(R Z5465 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2925 u128 128),Z5968,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z615,(R Z4469 u100 100),Z7455,Z615⟩,⟨(R u28 Z1395 28),Z5193,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5558 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3351,Z6272,Z3351,Z3351⟩⟩,⟨⟨Z859,(R Z4929 u109 109),Z7705,Z859⟩,⟨Z1706,(R Z5289 u109 109),Z1706,Z1706⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5653 u100 100),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3568,Z6600,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,Z6878,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5048,Z1032,Z1032⟩,⟨(R u46 Z1933 46),Z5404,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨Z2767,(R Z5789 u109 109),Z2767,Z2767⟩⟩,⟨⟨(R u76 Z467 76),Z4235,Z7144,(R u76 Z467 76)⟩,⟨(R u87 Z1217 87),(R Z5128 u100 100),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5483 u109 109),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2960 121),Z6036,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u46 Z661 46),Z4543,Z7520,(R u46 Z661 46)⟩,⟨(R Z1495 u94 94),Z5216,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2413,(R Z5585 u127 127),Z2413,Z2413⟩,⟨Z3412,Z6340,Z3412,Z3412⟩⟩,⟨⟨Z901,Z4953,Z7790,Z901⟩,⟨(R Z1759 u100 100),(R Z5319 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2631,(R Z5675 u100 100),Z2631,Z2631⟩,⟨Z3611,Z6668,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z268,Z3835,Z6897,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5072 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),Z5426,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2826,(R Z5819 u109 109),Z2826,Z2826⟩⟩,⟨⟨Z493,Z4313,Z7245,Z493⟩,⟨(R u121 Z1271 121),(R Z5149 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2233,Z5503,Z2233,Z2233⟩,⟨(R u121 Z3059 121),Z6112,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4633 u109 109),Z7587,(R u7 Z720 7)⟩,⟨(R Z1578 u23 23),Z5240,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨Z2461,(R Z5609 u109 109),Z2461,Z2461⟩,⟨Z3471,Z6428,Z3471,Z3471⟩⟩,⟨⟨Z926,Z4972,Z7828,Z926⟩,⟨(R (R Z1815 u67 67) u100 100),Z5346,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2655,(R (R Z5701 u100 100) u127 127),Z2655,Z2655⟩,⟨Z3658,Z6757,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z6811,(R u65 Z23 65)⟩,⟨(R u28 Z978 28),(R Z5004 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1836,Z5369,Z1836,Z1836⟩,⟨Z2685,Z5734,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z336 7),Z4087,Z6974,(R u7 Z336 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5094 u109 109),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2052,(R Z5448 u100 100),Z2052,Z2052⟩,⟨Z2888,Z5847,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z590 76),(R Z4423 u100 100),Z7364,(R u76 Z590 76)⟩,⟨Z1352,Z5174,Z1352,Z1352⟩,⟨(R u124 Z2280 124),(R (R Z5531 u100 100) u127 127),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3319,Z6220,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),Z4905,Z7655,(R u1 Z814 1)⟩,⟨(R u1 Z1668 1),Z5272,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z5632,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,Z6516,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,Z6855,(R u65 Z63 65)⟩,⟨Z1003,(R Z5030 u109 109),Z1003,Z1003⟩,⟨(R (R Z1918 u103 103) u109 109),(R Z5390 u109 109),(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,⟨Z2735,Z5770,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z418 65),(R Z4185 u127 127),Z7022,(R u65 Z418 65)⟩,⟨Z1201,(R Z5115 u100 100),Z1201,Z1201⟩,⟨(R u121 Z2123 121),Z5469,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2930 u128 128),Z5984,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z624,(R Z4479 u100 100),Z7490,Z624⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5198,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5563 u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3357,Z6288,Z3357,Z3357⟩⟩,⟨⟨Z877,Z4934,Z7717,Z877⟩,⟨Z1724,Z5295,Z1724,Z1724⟩,⟨Z2602,(R Z5660 u100 100),Z2602,Z2602⟩,⟨Z3581,Z6616,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3822,Z6884,(R Z163 u12 12)⟩,⟨(R Z1047 u23 23),(R Z5055 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1951,(R Z5411 u127 127),Z1951,Z1951⟩,⟨(R u126 Z2800 126),(R (R Z5795 u109 109) u127 127),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z473,Z4263,Z7158,Z473⟩,⟨Z1226,(R Z5132 u100 100),Z1226,Z1226⟩,⟨Z2193,Z5488,Z2193,Z2193⟩,⟨(R (R u121 Z2964 121) u122 122),Z6052,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z683,Z4571,Z7547,Z683⟩,⟨Z1553,(R Z5221 u127 127),Z1553,Z1553⟩,⟨Z2423,(R (R Z5590 u100 100) u109 109),Z2423,Z2423⟩,⟨Z3424,Z6356,Z3424,Z3424⟩⟩,⟨⟨Z906,Z4957,Z7799,Z906⟩,⟨Z1765,Z5323,Z1765,Z1765⟩,⟨Z2637,(R (R Z5680 u100 100) u109 109),Z2637,Z2637⟩,⟨Z3619,Z6688,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z293,Z3861,Z6908,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),Z5077,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R Z5431 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2833,(R Z5824 u109 109),Z2833,Z2833⟩⟩,⟨⟨(R Z518 u12 12),(R Z4323 u100 100),Z7262,(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),Z5154,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2238,Z5510,Z2238,Z2238⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6136,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨Z728,Z4651,Z7604,Z728⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5248 u100 100),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R Z2479 u64 64),Z5613,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3489,Z6444,Z3489,Z3489⟩⟩,⟨⟨(R Z942 u23 23),(R Z4979 u100 100),Z7844,(R Z942 u23 23)⟩,⟨Z1820,(R Z5351 u127 127),Z1820,Z1820⟩,⟨Z2660,(R Z5709 u109 109),Z2660,Z2660⟩,⟨Z3666,Z6767,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41190 ok41190)
