import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s22977 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857688331354156) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 13690912844) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 891817186803892286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177933)) (node (node (lf 1400971) (lf 1026937272601968724) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 134704671424600) (lf 1417261) (lf 1417261)) (lf 132506252353743) (lf 7986798679)) (node (node (lf 12013707411) (lf 98966515908636) (lf 12013707411) (lf 12013707411)) (node (lf 3557072917) (lf 7305766411889671651336) (lf 3557072917) (lf 3557072917)) (lf 1558297154224275530) (lf 3195163)) (node (node (lf 14564139161) (lf 12080070708) (lf 14564139161) (lf 14564139161)) (node (lf 368669) (lf 8781415875692177211418) (lf 368669) (lf 368669)) (lf 15369789635) (lf 3514795))) (node (node (node (lf 1335431) (lf 1035926879670681652) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 14630469718) (lf 12148121765) (lf 12148121765)) (node (lf 13758980291) (lf 972888577166475338) (lf 13758980291) (lf 13758980291)) (lf 132507192058063)) (node (node (lf 7527046286980976582794) (lf 1117019160754192486) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 7969624018563054534664) (lf 3288719399) (lf 3288719399)) (lf 14295916691) (lf 1121531563521802424)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 7010429357724455305228) (lf 105015777091735) (lf 105015777091735)) (lf 14832853149) (lf 3211569)) (node (node (lf 15944730714125) (lf 8855392017465150701620) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656622) (lf 972878685588357156) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1099004218327990436) (lf 3359091))) (node (node (node (lf 10000343173) (lf 119856096297018) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 139653010145376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8707800064226900869260) (lf 132507124990160)) (node (node (lf 1433739) (lf 9371756720948718764056) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 7231817306008113594376) (lf 12819226791) (lf 12819226791)) (lf 9003002018649834291348) (lf 140204243271870)) (node (node (lf 1237015) (lf 8043591158634331406380) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 7010555458514021908492) (lf 101717107974297) (lf 101717107974297)) (lf 105785658228184424395685918) (lf 3211591)) (node (node (lf 1302683) (lf 139650191573046) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 101166479114282) (lf 13356277955) (lf 13356277955)) (lf 135805189808295) (lf 3383707))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 1035947767908483158) (lf 12416491657) (lf 12416491657)) (lf 14027448519) (lf 1859795)) (node (node (lf 9731940489) (lf 139648178307096) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 7010528434717234380808) (lf 132504104607917) (lf 132504104607917)) (lf 66526963769429) (lf 3195149)) (node (node (lf 48929945346057) (lf 119858310889516) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341787) (lf 828747003898052630) (lf 4228341787) (lf 4228341787)) (lf 1585320401457315920) (lf 3391829)) (node (node (lf 12953297049) (lf 1026943867054456890) (lf 12953297049) (lf 12953297049)) (node (lf 125908377182403) (lf 972886383511928902) (lf 125908377182403) (lf 125908377182403)) (lf 15906660555) (lf 1116976279800709144)))) (node (node (node (node (lf 155659) (lf 1026915282369413164) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 126457528238156) (lf 11476967587) (lf 11476967587)) (node (lf 126457193447558) (lf 891820485338775620) (lf 126457193447558) (lf 126457193447558)) (lf 15906480301)) (node (node (lf 42334217805837) (lf 126453166162006) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 134703731245130) (lf 26941055082509) (lf 26941055082509)) (lf 132506252353681) (lf 16712130791)) (node (node (lf 14161207443) (lf 9150395794262824747036) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 7453367386077380771848) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 122610379350171) (lf 3227941)) (node (node (lf 50031738740763) (lf 8043645206227906461748) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 101165405372442) (lf 35738356211759) (lf 35738356211759)) (lf 15504007331) (lf 3506533))) (node (node (node (lf 1335443) (lf 864791193341919286) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 16643981398) (lf 15369412773) (lf 15369412773)) (node (lf 8043708269824413548682) (lf 999917871512141912) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114718439)) (node (node (lf 647185) (lf 8486204919017992585240) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 5682272789415183171592) (lf 4228243499) (lf 4228243499)) (lf 1531272257522516036) (lf 1941725)) (node (node (lf 99516071190661) (lf 136349911810076) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841255) (lf 7674512144379207122956) (lf 105015642841255) (lf 105015642841255)) (lf 14832804045) (lf 3522869)) (node (node (lf 10537312397) (lf 8855464075059188760628) (lf 10537312397) (lf 10537312397)) (node (lf 1144019320927797406) (lf 972878685722574886) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 61029942616135) (lf 3252619))) (node (node (node (lf 11074117765) (lf 136348770959418) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 139653278580836) (lf 15503581351) (lf 15503581351)) (lf 1695823) (lf 132506990543024)) (node (node (lf 1695879) (lf 83568655548440) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 8191047997842755108872) (lf 62126769446957) (lf 62126769446957)) (lf 52232641372183) (lf 3195139)) (node (node (lf 84022336846697872777953286) (lf 100067101294636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 909828289194442764) (lf 12416639129) (lf 12416639129)) (lf 123710025195679) (lf 3342663)) (node (node (lf 10671579287) (lf 14227767354) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 101166881767472) (lf 13624729795) (lf 13624729795)) (lf 1108012517094375590) (lf 702645114081869848))) (node (node (node (lf 1188959098322862084) (lf 15033491552) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768164659336) (lf 1080989262411497558) (lf 96768164659336) (lf 96768164659336)) (lf 14966972619) (lf 2040053)) (node (node (lf 1187977) (lf 9371900836136794882072) (lf 1187977) (lf 1187977)) (node (lf 16174686353) (lf 8191120055436793167880) (lf 16174686353) (lf 16174686353)) (lf 136904298930389) (lf 3244303)) (node (node (lf 119307280507029) (lf 131952938975276) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576050203) (lf 8191120063133374562326) (lf 34638576050203) (lf 34638576050203)) (lf 15101321437) (lf 3359063)) (node (node (lf 15101075613) (lf 112163071557696) (lf 15101075613) (lf 15101075613)) (node (lf 125908377182341) (lf 936859785516154954) (lf 125908377182341) (lf 125908377182341)) (lf 16040681643) (lf 85771235573788)))) (node (node (node (node (lf 548883) (lf 1144008872681259052) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 14227783764) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 8191327254005001420868) (lf 50033081294923) (lf 50033081294923)) (lf 13503521126143398363182)) (node (node (lf 95118293082253) (lf 1008926172627337306) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 5534653800828964536328) (lf 97318390243469) (lf 97318390243469)) (lf 1080987069898670224) (lf 16577781943)) (node (node (lf 1220629) (lf 10469457948) (lf 1220629) (lf 1220629)) (node (lf 1098979476296204436) (lf 7969930263337716285448) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 999920078253867210) (lf 3260711)) (node (node (lf 85232590957989897410068490) (lf 119858847760436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96111964126363120197550110) (lf 8781541976481743814682) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 55531981545509) (lf 3162479))) (node (node (node (lf 1089541) (lf 1035927979182309430) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 126458467762266) (lf 125906229436549) (lf 125906229436549)) (lf 42336231399437) (lf 9372026984762097385646)) (node (node (lf 647215) (lf 94568200896536) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 7231799291609604079624) (lf 7449600047) (lf 7449600047)) (lf 119311307530437) (lf 1720444884563640414)) (node (node (lf 117108525670533) (lf 8855392004271011168284) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 8781316788803793485836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826911) (lf 3162431)) (node (node (lf 990878240020267148) (lf 116560447045686) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575609) (lf 882796793409601574) (lf 12953575609) (lf 12953575609)) (lf 61029808136231) (lf 3449251))) (node (node (node (lf 13221798021) (lf 105562445103168) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 136355548954736) (lf 11879637157) (lf 11879637157)) (lf 7449747535) (lf 811059)) (node (node (lf 7600842271574581133446) (lf 112160387203096) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124835161333661712) (lf 8191093033839028895752) (lf 11216124835161333661712) (lf 11216124835161333661712)) (lf 103367511432038939215052822) (lf 3547567)) (node (node (lf 100615985504407) (lf 1080958476085575724) (lf 100615985504407) (lf 100615985504407)) (node (lf 136902151184565) (lf 855760901994168332) (lf 136902151184565) (lf 136902151184565)) (lf 1144037465621479630) (lf 3293515)) (node (node (lf 14966579351) (lf 15301640250) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 909831590682116158) (lf 15235375299) (lf 15235375299)) (lf 66527500755045) (lf 83572212318232))) (node (node (node (lf 684626317392527492) (lf 15436177510) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 9372063002007264231514) (lf 1400875) (lf 1400875)) (lf 16040845519) (lf 2023543)) (node (node (lf 1712273) (lf 7084324429206577840156) (lf 1712273) (lf 1712273)) (node (lf 3959873587) (lf 882806691161735176) (lf 3959873587) (lf 3959873587)) (lf 136354476007636) (lf 3162391)) (node (node (lf 101715094462601) (lf 8265096202707324796972) (lf 101715094462601) (lf 101715094462601)) (node (lf 483381) (lf 999900282413105174) (lf 483381) (lf 483381)) (lf 15101305049) (lf 3391835)) (node (node (lf 15101075601) (lf 123158187999296) (lf 15101075601) (lf 15101075601)) (node (lf 1026937276495052932) (lf 114361558171728) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 130857723052202) (lf 1035913685531148316)))) (node (node (node (node (lf 1204357) (lf 12080734260) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 126458065109076) (lf 15369281699) (lf 15369281699)) (node (lf 12175256455500821782538) (lf 936857581124190278) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 17114734831)) (node (node (lf 112711552966797) (lf 1026943869671735392) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 828739306377019400) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6107603027) (lf 206716307161176)) (node (node (lf 46732801187861) (lf 112160655638556) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 6124985642184786214924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 999919527894007962) (lf 3195179)) (node (node (lf 981871590655615114) (lf 131953475846196) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140200686117047) (lf 828755800930730020) (lf 140200686117047) (lf 140200686117047)) (lf 1603338648727093284) (lf 3309935))) (node (node (node (lf 2483134469) (lf 1105978) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 125359358771296) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 121510062301387) (lf 62129856716849)) (node (node (lf 1302673) (lf 98966247473176) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 6125012661583527231496) (lf 16040468655) (lf 16040468655)) (lf 121510330671253) (lf 140204310388927)) (node (node (lf 7822122132367603810436) (lf 9371972895929856196636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 7010501415318493364236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 69825498701855) (lf 3547567)) (node (node (lf 6375596059) (lf 125356540198966) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 792726999885283370) (lf 1597507) (lf 1597507)) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 581639) (lf 1080969473014235200) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 9150593983432754987092) (lf 11879637129) (lf 11879637129)) (lf 6375989319) (lf 2007251)) (node (node (lf 5435957261) (lf 125354526933016) (lf 5435957261) (lf 5435957261)) (node (lf 16174686383) (lf 7305658325498614562824) (lf 16174686383) (lf 16174686383)) (lf 48934106603545) (lf 3227913)) (node (node (lf 819742003801809030) (lf 9371810775139363586092) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953526425) (lf 7453160227091591118868) (lf 12953526425) (lf 12953526425)) (lf 1144037465621381278) (lf 3211601)) (node (node (lf 15100797085) (lf 17046683706) (lf 15100797085) (lf 15100797085)) (node (lf 11953868503918561476612) (lf 909834889216999492) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1621361844068098150) (lf 83572212547608))) (node (node (node (lf 352267) (lf 17046757502) (lf 352267) (lf 352267)) (node (lf 10994520702000933650442) (lf 9372063008604333998182) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 12396716465226540220432) (lf 8121147447)) (node (node (lf 1812111379) (lf 8412490002516081475612) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 999900281473581064) (lf 12282388643) (lf 12282388643)) (lf 1117015867454554264) (lf 3293463)) (node (node (lf 14563877013) (lf 9150566939844758159404) (lf 14563877013) (lf 14563877013)) (node (lf 532525) (lf 855766399552307222) (lf 532525) (lf 532525)) (lf 1859683) (lf 3342687)) (node (node (lf 1008911880251736208) (lf 136352327729216) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12027664488512300269574) (lf 122058139566174) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1941733) (lf 864785695783780396))))) (node (node (node (node (node (lf 155653) (lf 94567328825388) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 119860458373196) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 936853183077679166) (lf 127007486173379) (lf 127007486173379)) (lf 16175177901)) (node (node (lf 1663115) (lf 1080980468130512980) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 134702925938750) (lf 26941055131685) (lf 26941055131685)) (lf 132506252353741) (lf 7986798647)) (node (node (lf 14161191059) (lf 810733700605444124) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 7453340364479616499720) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1558297154224275482) (lf 3244315)) (node (node (lf 7969822186296669536392) (lf 98961818337332) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 855785094605422618) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3375461))) (node (node (node (lf 1204363) (lf 1080962875944468532) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 15033172054) (lf 11611185285) (lf 11611185285)) (node (lf 14698520779) (lf 8191327260602071187536) (lf 14698520779) (lf 14698520779)) (lf 132507192058031)) (node (node (lf 7527046286980775231620) (lf 1144046256076603504) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 8190984947447971807240) (lf 4228259887) (lf 4228259887)) (lf 14698569923) (lf 136905573990584)) (node (node (lf 117110136283283) (lf 125354795368476) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 7231790286609372577804) (lf 101717107859607) (lf 101717107859607)) (lf 15101305045) (lf 3244337)) (node (node (lf 1946378261) (lf 9150539922645040398388) (lf 1946378261) (lf 1946378261)) (node (lf 1144019871287656606) (lf 101166076461092) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 9003074083391570215076) (lf 3391859))) (node (node (node (lf 11074084997) (lf 123154631229498) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 126459138850916) (lf 12282290339) (lf 12282290339)) (lf 8707854109071898132620) (lf 132507124990128)) (node (node (lf 1695883) (lf 100065759117336) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 7305604282303086018568) (lf 16040452263) (lf 16040452263)) (lf 52232775721031) (lf 140204243140798)) (node (node (lf 30238650343447) (lf 9150395803058917769260) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953526455) (lf 792710507210866700) (lf 12953526455) (lf 12953526455)) (lf 105785658223678075989245982) (lf 3227975)) (node (node (lf 1302679) (lf 1144014369366655030) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 882798992432857130) (lf 13624713411) (lf 13624713411)) (lf 1108016365720846534) (lf 3408255))) (node (node (node (lf 1122313) (lf 14228217940) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 1117012562409111638) (lf 12416589961) (lf 12416589961)) (lf 14966989007) (lf 1859763)) (node (node (lf 1187981) (lf 8486457120597125791768) (lf 1187981) (lf 1187981)) (node (lf 132503030833297) (lf 7231889363602151653384) (lf 132503030833297) (lf 132503030833297)) (lf 53332287332377) (lf 3326221)) (node (node (lf 1261056275853262868) (lf 123156845821996) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 3959840795) (lf 7010456384819777716246) (lf 3959840795) (lf 3959840795)) (lf 193520556818520) (lf 3424597)) (node (node (lf 15100780697) (lf 1080989262411497530) (lf 15100780697) (lf 15100780697)) (node (lf 125908377247941) (lf 999907981276201030) (lf 125908377247941) (lf 125908377247941)) (lf 15906463915) (lf 1143997877564981272)))) (node (node (node (node (lf 286731) (lf 1035922481624170540) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 131955086458956) (lf 11476983971) (lf 11476983971)) (node (lf 126457663250566) (lf 909834883848290372) (lf 126457663250566) (lf 126457663250566)) (lf 1957999)) (node (node (lf 80999653353768227677749252) (lf 136348770959446) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702989) (lf 134704133898320) (lf 3288702989) (lf 3288702989)) (lf 1080987069898670284) (lf 16712130743)) (node (node (lf 12013756563) (lf 9371756723147742019612) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319124) (lf 7969876220142187741192) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 122610245066955) (lf 3162407)) (node (node (lf 85231410240267290920763402) (lf 112162266251316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 8191210137324945391642) (lf 69823350956087) (lf 69823350956087)) (lf 1859779) (lf 3359079))) (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 17046683734) (lf 15369281669) (lf 15369281669)) (lf 1679437) (lf 16040911055)) (node (node (lf 253963) (lf 8855139800492854706200) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 6124994647185017716744) (lf 7449468971) (lf 7449468971)) (lf 1531272257522515988) (lf 16376496348)) (node (node (lf 117108257235077) (lf 139648446742556) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 7969660049559096819724) (lf 105015642742935) (lf 105015642742935)) (lf 14832803997) (lf 3359031)) (node (node (lf 14832345237) (lf 12214288438) (lf 14832345237) (lf 14832345237)) (node (lf 1581121) (lf 999900283486847014) (lf 1581121) (lf 1581121)) (lf 61029942616103) (lf 3375481))) (node (node (node (lf 13221601413) (lf 139647305891898) (lf 13221601413) (lf 13221601413)) (node (lf 15503646887) (lf 131956831289446) (lf 15503646887) (lf 15503646887)) (lf 5436465227) (lf 974947)) (node (node (lf 1433759) (lf 105563317338136) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 7010501413119470108680) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 103367511432038939215151174) (lf 3252619)) (node (node (lf 84023517438318590189256710) (lf 9371765739143089799212) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622839) (lf 936849886958714892) (lf 16711622839) (lf 16711622839)) (lf 140202833862863) (lf 3162443)) (node (node (lf 12819095707) (lf 704570) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 8191327243009885143088) (lf 14161600707) (lf 14161600707)) (lf 1108016365720617126) (lf 774702708119928856))) (node (node (node (lf 1188963496369373188) (lf 15301959780) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101166211170440) (lf 1144040757645852758) (lf 101166211170440) (lf 101166211170440)) (lf 16040714443) (lf 2007269)) (node (node (lf 11879456905) (lf 8486529178191163850776) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 7305703361494888349704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123709622493337) (lf 3260687)) (node (node (lf 10268893321) (lf 136350985551916) (lf 10268893321) (lf 10268893321)) (node (lf 32439015923739) (lf 855785094336987158) (lf 32439015923739) (lf 32439015923739)) (lf 123710025179345) (lf 3408215)) (node (node (lf 12953264273) (lf 116561118134336) (lf 12953264273) (lf 12953264273)) (node (lf 1026937276964839618) (lf 972888582535184458) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 15235375275) (lf 10470088732)))) (node (node (node (node (lf 548899) (lf 98965375107124) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 119860995244116) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50032947060803) (lf 972885278631592004) (lf 50032947060803) (lf 50032947060803)) (lf 110621361578709332299202606)) (node (node (lf 112711552868493) (lf 1026940571136852058) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 5682227753418909384712) (lf 792728653582860428) (lf 792728653582860428)) (lf 1080987069898653840) (lf 2039929)) (node (node (lf 29139004497941) (lf 85767678803996) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 5534689831825006821388) (lf 1499191) (lf 1499191)) (lf 999920078253867162) (lf 3309863)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (node (lf 96114251527134608588390430) (lf 8781559990880253329434) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 57731139018789) (lf 3244399))) (node (node (node (lf 872488965) (lf 1116992772475125814) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 131956025983066) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 44535388872717) (lf 1974385)) (node (node (lf 81605370723245044590002182) (lf 7822194189957278826520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 7305586267904576503816) (lf 11879702699) (lf 11879702699)) (lf 117112149942421) (lf 1720444884563640382)) (node (node (lf 117110136348821) (lf 9150539909450900865052) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 828744804203675660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690034775) (lf 3244351)) (node (node (lf 1302559) (lf 12214517814) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 936839988938145830) (lf 12953575601) (lf 12953575601)) (lf 108203214782563847118798886) (lf 3473785))) (node (node (node (lf 73735) (lf 981890281211904064) (lf 73735) (lf 73735)) (node (lf 12416508069) (lf 139654083887216) (lf 12416508069) (lf 12416508069)) (lf 5302214727) (lf 1666396739890462770)) (node (node (lf 1187857) (lf 116558433779736) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 6272640657369000624136) (lf 11879702701) (lf 11879702701)) (lf 1777753) (lf 3383707)) (node (node (lf 6715326495144419672198) (lf 1116987273641410604) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416622745) (lf 7969903243938975268876) (lf 12416622745) (lf 12416622745)) (lf 1008928926708908190) (lf 3342667)) (node (node (lf 14966841503) (lf 15435874362) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 972881985465417790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66528037642343) (lf 864774700399067160))) (node (node (node (lf 1138699) (lf 16107266160) (lf 1138699) (lf 1138699)) (node (lf 32438747488291) (lf 8486529217773582450784) (lf 32438747488291) (lf 32438747488291)) (lf 1712209) (lf 8523817079)) (node (node (lf 14027202705) (lf 94568469331996) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 891813890416492552) (lf 12282405043) (lf 12282405043)) (lf 123159866671256) (lf 3211543)) (node (node (lf 119309428007063) (lf 8486457131592242069548) (lf 119309428007063) (lf 119309428007063)) (node (lf 483373) (lf 101165136936982) (lf 483373) (lf 483373)) (lf 15101305041) (lf 3244383)) (node (node (lf 864778000343957648) (lf 125357211287616) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 8412670172895966150788) (lf 999917876880851032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 129757540335786) (lf 810742500255236140)))) (node (node (node (node (lf 1335429) (lf 954862086377865268) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 131955623329876) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175256455500754599946) (lf 8191327255104513048646) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16175194319)) (node (node (lf 6346382602072256233604) (lf 1080987065200279648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 7010393326728413020168) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6107619411) (lf 206716307046488)) (node (node (lf 99516071190675) (lf 116558702215196) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 6272559594774731063308) (lf 101717107957927) (lf 101717107957927)) (lf 15101305051) (lf 3244331)) (node (node (lf 981870491076804746) (lf 136351522422836) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200686117039) (lf 765702103586127908) (lf 140200686117039) (lf 140200686117039)) (lf 125909316706469) (lf 3342703))) (node (node (node (lf 4630618117) (lf 1138746) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 126458870415456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912724033677) (lf 62129454063665)) (node (node (lf 1433745) (lf 8486313005409049673752) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 6272586614173472079880) (lf 11745452199) (lf 11745452199)) (lf 9003002018649834406084) (lf 140204310257855)) (node (node (lf 7822230220957885309074) (lf 9371981903129110954012) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 738667311682322444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 52232909938767) (lf 3195205)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 855785095679164458) (lf 4765294659) (lf 4765294659)) (lf 135805726941383) (lf 3219847))) (node (node (node (lf 1122439) (lf 1116998270033264704) (lf 1122439) (lf 1122439)) (node (lf 12416508041) (lf 8486529211176512684116) (lf 12416508041) (lf 12416508041)) (lf 7449731143) (lf 2023651)) (node (node (lf 3288473609) (lf 126454038577176) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 7453232278088559411208) (lf 12953460909) (lf 12953460909)) (lf 66526963769431) (lf 3260681)) (node (node (lf 819742003734659206) (lf 112161729380396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 6493992585651732906004) (lf 16711688377) (lf 16711688377)) (lf 1144036915530023070) (lf 3244369)) (node (node (lf 12953313433) (lf 116554004594746) (lf 12953313433) (lf 12953313433)) (node (lf 11953940561512599404548) (lf 936856486981271620) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16040960227) (lf 1026904287253135384))) (node (node (node (lf 614411) (lf 17046790270) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 1103463281961631756) (lf 11745468587) (lf 11745468587)) (lf 12396716473473078771728) (lf 8523800679)) (node (node (lf 1812127763) (lf 9150359765465805717532) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 101164197412872) (lf 12282388627) (lf 12282388627)) (lf 1794139) (lf 3326231)) (node (node (lf 119307280490633) (lf 9372062976718496792620) (lf 119307280490633) (lf 119307280490633)) (node (lf 532509) (lf 882787997316579350) (lf 532509) (lf 532509)) (lf 6913040483) (lf 3408225)) (node (node (lf 1008911880251703440) (lf 139650862661696) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12027736546106338197510) (lf 1071978769453793374) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1941709) (lf 11543830572))))) (node (node (node (node (node (lf 286725) (lf 981879286095626284) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 123158993305676) (lf 2886000675) (lf 2886000675)) (node (lf 113263053914246) (lf 972881980096708670) (lf 113263053914246) (lf 113263053914246)) (lf 15906676941)) (node (node (lf 24740957921293) (lf 119856096297046) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 1103500669115629636) (lf 26941055131661) (lf 26941055131661)) (lf 123709085556881) (lf 7986667575)) (node (node (lf 10403111059) (lf 8486313007608072929308) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 8191210127429340741640) (lf 99517816152213) (lf 99517816152213)) (lf 1558295504352788506) (lf 3277083)) (node (node (lf 1269787) (lf 1116991671687921716) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 972878684917268506) (lf 35738356244535) (lf 35738356244535)) (lf 1892579) (lf 3391845))) (node (node (node (lf 1335435) (lf 1116991672963498036) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 15301640278) (lf 15369347237) (lf 15369347237)) (node (lf 13893198019) (lf 972891875701358672) (lf 13893198019) (lf 13893198019)) (lf 140203907735759)) (node (node (lf 253969) (lf 1144050654123114616) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 6124985639985762959368) (lf 7449485359) (lf 7449485359)) (lf 14698569875) (lf 2007277)) (node (node (lf 99516339658901) (lf 126454307012636) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 7305577262904345001996) (lf 135802102669479) (lf 135802102669479)) (lf 15101305037) (lf 3309873)) (node (node (lf 10537361557) (lf 9371900851529957670964) (lf 10537361557) (lf 10537361557)) (node (lf 1144019871287591070) (lf 855785095410728998) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1099008066820014244) (lf 3424627))) (node (node (node (lf 13221568645) (lf 126453166161978) (lf 13221568645) (lf 13221568645)) (node (lf 15503515811) (lf 131956697071716) (lf 15503515811) (lf 15503515811)) (lf 8707854107422429315212) (lf 1085498367919390896)) (node (node (lf 1302663) (lf 10201022488) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 7453178234893030866952) (lf 16040583343) (lf 16040583343)) (lf 52232775720983) (lf 140203706269886)) (node (node (lf 47830836387863) (lf 819749694074175532) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719513) (lf 855785093665898508) (lf 106115288719513) (lf 106115288719513)) (lf 123710025195727) (lf 3260743)) (node (node (lf 1564831) (lf 12885426234) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 936842187961401386) (lf 14161584323) (lf 14161584323)) (lf 1108016365720846502) (lf 3441023))) (node (node (node (lf 9739988966106397196292) (lf 1106006) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 828759099600830600) (lf 1117015860944044118) (lf 828759099600830600) (lf 828759099600830600)) (lf 16040730831) (lf 1728691)) (node (node (lf 11879456909) (lf 8855392002071987912728) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 7305676339897124077576) (lf 12953460881) (lf 12953460881)) (lf 66526426865689) (lf 3162383)) (node (node (lf 10268893333) (lf 125355869110316) (lf 10268893333) (lf 10268893333)) (node (lf 3959775259) (lf 8191048005539336503318) (lf 3959775259) (lf 3959775259)) (lf 193520556818512) (lf 3473749)) (node (node (lf 12953297041) (lf 1144039658134208570) (lf 12953297041) (lf 12953297041)) (node (lf 117111747289221) (lf 108864000032838) (lf 117111747289221) (lf 117111747289221)) (lf 16040878283) (lf 774704907143184412)))) (node (node (node (node (lf 548875) (lf 1080958477897957420) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 136353133035596) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 7969930296323065118788) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574823)) (node (node (lf 81000833945388945089052676) (lf 139646433148939) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 134705073422430) (lf 97318390292645) (lf 97318390292645)) (lf 1008921229322190992) (lf 17114783975)) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (node (lf 9002839869819446395028) (lf 7453376393276635529224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122610245066907) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 116560312827956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 8781505947684724785178) (lf 69823350956063) (lf 69823350956063)) (lf 1859747) (lf 3309929))) (node (node (node (lf 1597603) (lf 12214951990) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 123159932829786) (lf 99517413499013) (lf 99517413499013)) (lf 44535388921925) (lf 17114718415)) (node (node (lf 385055) (lf 9150287705672744402968) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 6272568599774962565128) (lf 4228243495) (lf 4228243495)) (lf 1531270608053633044) (lf 2089087)) (node (node (lf 117110136316053) (lf 8412670146501176623132) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322663) (lf 8191020978444014092300) (lf 135802505322663) (lf 135802505322663)) (lf 14832738461) (lf 3522871)) (node (node (lf 14832345229) (lf 105565330604086) (lf 14832345229) (lf 14832345229)) (node (lf 4362592305) (lf 101166210678822) (lf 4362592305) (lf 4362592305)) (lf 57731273252903) (lf 3408249))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 136354877866086) (lf 127005875298467) (lf 127005875298467)) (lf 5436465223) (lf 974931)) (node (node (lf 1695903) (lf 7822284261949826400280) (lf 1695903) (lf 1695903)) (node (lf 11216124826914795126800) (lf 7305649318299359805448) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 103367511432038939215151126) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 864785690750566444) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526453) (lf 972878683977744396) (lf 12953526453) (lf 12953526453)) (lf 140202833862815) (lf 3195211)) (node (node (lf 14966579355) (lf 14630469690) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 972874283515314224) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694) (lf 810731504870522904))) (node (node (node (lf 1188963496839159814) (lf 15436144742) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 101166882275464) (lf 1144050653250650198) (lf 101166882275464) (lf 101166882275464)) (lf 14966972615) (lf 2007253)) (node (node (lf 14026940553) (lf 8855464059666025971736) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 7453277314084833198088) (lf 1466419) (lf 1466419)) (lf 136903762026649) (lf 3293455)) (node (node (lf 12416393367) (lf 139649520484396) (lf 12416393367) (lf 12416393367)) (node (lf 11584834533905444192282) (lf 891813891356016662) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15101321433) (lf 3490135)) (node (node (lf 15100747921) (lf 12885606464) (lf 15100747921) (lf 15100747921)) (node (lf 954875284410613892) (lf 972891881070067792) (lf 954875284410613892) (lf 954875284410613892)) (lf 130857723248842) (lf 954848892238331932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864790093830291508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 123159530176596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 999906876395864132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503584176538181550126)) (node (node (lf 95118293049477) (lf 1080983766665396314) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 6124949611188743929864) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1728595) (lf 1693419988264484952)) (node (node (lf 46731190542357) (lf 1116978477548388380) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307581975) (lf 5682263784414951669772) (lf 34638307581975) (lf 34638307581975)) (lf 999920078253801626) (lf 3326247)) (node (node (lf 120407060603027) (lf 125356405981236) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 936833391868379162) (lf 106115691372719) (lf 106115691372719)) (lf 1603338648727339076) (lf 3260783))) (node (node (node (lf 2483101701) (lf 1144014370239397942) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 1495239061920104516) (lf 62129856913489)) (node (node (lf 1187979) (lf 774702704563159064) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 7453160220494521352200) (lf 11879702695) (lf 11879702695)) (lf 121510599237781) (lf 1720444884563509310)) (node (node (lf 117110136283269) (lf 9371900838335818137628) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 6272586616372495335436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 69825498701915) (lf 3309887)) (node (node (lf 2080595991) (lf 119858981978166) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 8191327237512327004198) (lf 12953526449) (lf 12953526449)) (lf 131407143526599) (lf 3506553))) (node (node (node (lf 188423) (lf 1026926277485690944) (lf 188423) (lf 188423)) (node (lf 11208532105) (lf 139654620758136) (lf 11208532105) (lf 11208532105)) (lf 6375989323) (lf 2023669)) (node (node (lf 1140957193) (lf 10201251864) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 828753600028393480) (lf 132503030849709) (lf 132503030849709)) (lf 53332287348821) (lf 3178761)) (node (node (lf 711652314142883974) (lf 1144008871808286764) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622837) (lf 972854492306014220) (lf 16711622837) (lf 16711622837)) (lf 1144037465621479582) (lf 3457357)) (node (node (lf 10671595673) (lf 16107044922) (lf 10671595673) (lf 10671595673)) (node (lf 1613893) (lf 999903583229689918) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 10201653272))) (node (node (node (lf 106507) (lf 16644104312) (lf 106507) (lf 106507)) (node (lf 90067113590792198824411146) (lf 8855464099248444571744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 62128917192781) (lf 8121147495)) (node (node (lf 1204243) (lf 7527046286976412385308) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 936849886690279432) (lf 12148170915) (lf 12148170915)) (lf 136354006204568) (lf 3227927)) (node (node (lf 10268876937) (lf 9150539918246993887276) (lf 10268876937) (lf 10268876937)) (node (lf 483357) (lf 1071957876451164182) (lf 483357) (lf 483357)) (lf 15101272273) (lf 3277151)) (node (node (lf 1008893188419813520) (lf 126456722931776) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 1026937276964839556) (lf 118759604682840) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 130857051963562) (lf 819749699509993516)))) (node (node (node (node (lf 1597573) (lf 98965375336500) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 136353669906516) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416455883) (lf 972886378143219782) (lf 120410416455883) (lf 120410416455883)) (lf 16175194287)) (node (node (lf 7526974222789667537028) (lf 1144037459983581280) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 7305541231908302716936) (lf 1433647) (lf 1433647)) (lf 14698586323) (lf 136905708437720)) (node (node (lf 117108257235091) (lf 10469687324) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107957911) (lf 6493920523659648335884) (lf 101717107957911) (lf 101717107957911)) (lf 14832853205) (lf 3309867)) (node (node (lf 981871590588432522) (lf 139650057355316) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117023) (lf 7010555471708161441828) (lf 140200686117023) (lf 140200686117023)) (lf 1099008066820260036) (lf 3408241))) (node (node (node (lf 4630814725) (lf 116557561364538) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 131956428636256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 8707854109071898132676) (lf 1657386792662138928)) (node (node (lf 1695889) (lf 8855247886883911794712) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 6493947543058389352456) (lf 12819226795) (lf 12819226795)) (lf 9003002018649834406036) (lf 140203773386943)) (node (node (lf 7822230218758660702340) (lf 7084360466799689891884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115288719541) (lf 828755799320117260) (lf 106115288719541) (lf 106115288719541)) (lf 69825364451415) (lf 3342661)) (node (node (lf 6375596055) (lf 131953610063926) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 972878685991010346) (lf 5033730115) (lf 5033730115)) (lf 135805726941351) (lf 3416479))) (node (node (node (lf 1237127) (lf 1144019867797536832) (lf 1237127) (lf 1237127)) (node (lf 12416589989) (lf 8855464092651374805076) (lf 12416589989) (lf 12416589989)) (lf 7449862223) (lf 2023635)) (node (node (lf 5435957257) (lf 131951596797976) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 8191102041038283653128) (lf 11879686289) (lf 11879686289)) (lf 53332287348761) (lf 3293449)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 972878684514615316) (lf 136902151184537) (lf 136902151184537)) (lf 1843297) (lf 3342673)) (node (node (lf 15101075615) (lf 1026937269984591930) (lf 15101075615) (lf 15101075615)) (node (lf 117111747289283) (lf 972885284000301124) (lf 117111747289283) (lf 117111747289283)) (lf 16040960203) (lf 1035911486507892760))) (node (node (node (lf 1155211) (lf 1035940073810214988) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 134699570495500) (lf 11611234467) (lf 11611234467)) (lf 123709085573325) (lf 8523800663)) (node (node (lf 10134659219) (lf 810733698726395932) (lf 10134659219) (lf 10134659219)) (node (lf 819754100241744018) (lf 1071957875511640072) (lf 819754100241744018) (lf 819754100241744018)) (lf 52232909840411) (lf 3490073)) (node (node (lf 12416393353) (lf 100067638165556) (lf 12416393353) (lf 12416393353)) (node (lf 434221) (lf 7969930271034297679894) (lf 434221) (lf 434221)) (lf 15504023779) (lf 3440993)) (node (node (lf 1008911880117485712) (lf 954868679890862144) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 12027736550504384708614) (lf 130854232637544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1941677) (lf 11543863340))))) (node (node (node (node (node (lf 548869) (lf 1008900883859898412) (lf 548869) (lf 548869)) (node (lf 11208532131) (lf 125358016593996) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 999903577860980798) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906676909)) (node (node (lf 42334217707533) (lf 123154631229526) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 134703328591940) (lf 24741897609229) (lf 24741897609229)) (lf 132505178579089) (lf 17114800375)) (node (node (lf 12013723795) (lf 8855247889082935050268) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 7305793433487435923464) (lf 101716973625493) (lf 101716973625493)) (lf 122610379350219) (lf 3195173)) (node (node (lf 50031738724379) (lf 105565196386356) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 999900282681540634) (lf 69823350956091) (lf 69823350956091)) (lf 15504007363) (lf 3457381))) (node (node (node (lf 1597579) (lf 100064886734902) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 15435874390) (lf 12148056197) (lf 12148056197)) (node (lf 14698504387) (lf 1071971067906293840) (lf 14698504387) (lf 14698504387)) (lf 140203907735727)) (node (node (lf 385041) (lf 85772107743256) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 8191020976244990836744) (lf 3154468903) (lf 3154468903)) (lf 1744981) (lf 2007261)) (node (node (lf 117108525703317) (lf 131951865233436) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 7453151215494289850380) (lf 135802102669463) (lf 135802102669463)) (lf 15101304989) (lf 3391797)) (node (node (lf 14832345243) (lf 8412724202890844700724) (lf 14832345243) (lf 14832345243)) (node (lf 9371810785588483047582) (lf 891813892429758502) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1892455) (lf 3506547))) (node (node (node (lf 10000375941) (lf 131950724382778) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 136354743648356) (lf 12282355879) (lf 12282355879)) (lf 8707854109071898083468) (lf 132507124760752)) (node (node (lf 1433735) (lf 954846689523875864) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 7674539163777948139528) (lf 1450033) (lf 1450033)) (lf 48934106488855) (lf 3187075)) (node (node (lf 47832447000599) (lf 7084369473998944649260) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184567) (lf 882806691430170636) (lf 136902151184567) (lf 136902151184567)) (lf 140202833862875) (lf 3293511)) (node (node (lf 1826975) (lf 13690830906) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 972878686393663536) (lf 15235326147) (lf 15235326147)) (lf 1071983720075411622) (lf 3506559))) (node (node (node (lf 9739988966106397196292) (lf 1138774) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166882275492) (lf 1035953265466703958) (lf 101166882275492) (lf 101166882275492)) (lf 13893198023) (lf 1108019663920054450)) (node (node (lf 14026940557) (lf 9150539907251877609496) (lf 14026940557) (lf 14026940557)) (node (lf 16174817457) (lf 7453250292487068925960) (lf 16174817457) (lf 16174817457)) (lf 66526963769369) (lf 3211535)) (node (node (lf 84122774184073) (lf 126455380754476) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576115739) (lf 828753600967917590) (lf 34638576115739) (lf 34638576115739)) (lf 193520556769360) (lf 3490133)) (node (node (lf 15100780689) (lf 1144040757645852730) (lf 15100780689) (lf 15100780689)) (node (lf 125907840311429) (lf 1071965575314260038) (lf 125907840311429) (lf 125907840311429)) (lf 16040878251) (lf 810733704162213916)))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 139651667968076) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 936856481612562500) (lf 1663051) (lf 1663051)) (lf 69826572574767)) (node (node (lf 81000834017446539126980612) (lf 139647305891926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 5460866824533992112136) (lf 130303739125925) (lf 130303739125925)) (lf 1080978823360118928) (lf 17114783927)) (node (node (lf 7748434236364146507923) (lf 864776894657544220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 8191264170624869285896) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 122610245001371) (lf 3227943)) (node (node (lf 85232590957989897477251082) (lf 12080300084) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823216705591) (lf 882790196339834906) (lf 69823216705591) (lf 69823216705591)) (lf 1876069) (lf 3342697))) (node (node (node (lf 7158066364012550996100) (lf 1035927978913873974) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 125358956118106) (lf 125906229502117) (lf 125906229502117)) (lf 44535388921869) (lf 17114718383)) (node (node (lf 647199) (lf 9371648634557661675544) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 7010438362724686807048) (lf 7449468967) (lf 7449468967)) (lf 1531272257522401300) (lf 69826438225983)) (node (node (lf 99516339626117) (lf 8486457122796149047324) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322647) (lf 666609717644263436) (lf 135802505322647) (lf 135802505322647)) (lf 8265136760400524181660) (lf 3391803)) (node (node (lf 121506572181645) (lf 112162400469046) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 1071957877524906022) (lf 106115691389105) (lf 106115691389105)) (lf 65428391780423) (lf 3424633))) (node (node (node (lf 13221666949) (lf 12886040640) (lf 13221666949) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 139653412798566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6376005711) (lf 811091)) (node (node (lf 1695919) (lf 864774697110732824) (lf 1695919) (lf 1695919)) (node (lf 11216124835161333678096) (lf 7453223270889304653832) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 103367511405016791359471638) (lf 3514795)) (node (node (lf 100615582834835) (lf 11543199788) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288703129) (lf 101164465848332) (lf 106115288703129) (lf 106115288703129)) (lf 140202699612367) (lf 3260747)) (node (node (lf 12819095703) (lf 15033172026) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 891817192172601406) (lf 14161633475) (lf 14161633475)) (lf 62129454243941) (lf 810731505138958360))) (node (node (node (lf 10268844169) (lf 15435874315) (lf 10268844169) (lf 10268844169)) (node (lf 101166882259080) (lf 9150593986731289870426) (lf 101166882259080) (lf 101166882259080)) (lf 16040714439) (lf 2007221)) (node (node (lf 1450129) (lf 6641602571436743295004) (lf 1450129) (lf 1450129)) (node (lf 3691421747) (lf 855785093397463048) (lf 3691421747) (lf 3691421747)) (lf 136904298930329) (lf 3326223)) (node (node (lf 14563877015) (lf 954857684774584364) (lf 14563877015) (lf 14563877015)) (node (lf 532539) (lf 972878684648833046) (lf 532539) (lf 532539)) (lf 15101321425) (lf 3359067)) (node (node (lf 15101075609) (lf 119859653066816) (lf 15101075609) (lf 15101075609)) (node (lf 1026932878448541828) (lf 999913478834339920) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 130857723248810) (lf 1026906486276390940)))) (node (node (node (node (lf 1138821) (lf 12080701492) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 125358553464916) (lf 12148056227) (lf 12148056227)) (node (lf 12175202411205714526218) (lf 1071964470836527172) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16175194343)) (node (node (lf 112711552835717) (lf 1144034161448697946) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 6272523563778688778248) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 5839167571) (lf 206716307161192)) (node (node (lf 46732801155093) (lf 105563585773596) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 6051198665889813790732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 990912328639266970) (lf 3162411)) (node (node (lf 711654513434574986) (lf 126455917625396) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372703) (lf 972862188887408666) (lf 106115691372703) (lf 106115691372703)) (lf 1603338648727339044) (lf 3285391))) (node (node (node (lf 4630585349) (lf 105562444922938) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 139652607492186) (lf 56628540203047) (lf 56628540203047)) (lf 114912724082885) (lf 62129856913457)) (node (node (lf 1187975) (lf 9150359763266782461976) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 8191029983444245594120) (lf 12819243183) (lf 12819243183)) (lf 119311307415701) (lf 140204310388959)) (node (node (lf 6641530511650192507012) (lf 8855464061865049227292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 8781343810401557757964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 69825498701911) (lf 3350935)) (node (node (lf 4228112411) (lf 123157516910646) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 828759099868315690) (lf 106115624272048) (lf 106115624272048)) (lf 131407143526567) (lf 3539321))) (node (node (node (lf 319495) (lf 1035933476740448320) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 1117009263874195540) (lf 12416589991) (lf 12416589991)) (lf 7449731147) (lf 2007267)) (node (node (lf 3288473613) (lf 123155503644696) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 7010510420318724866056) (lf 12953460911) (lf 12953460911)) (lf 66526426882133) (lf 3211529)) (node (node (lf 819738705199775878) (lf 105564659515436) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614280857) (lf 5682272796012252938260) (lf 136901614280857) (lf 136901614280857)) (lf 9371954918371161129118) (lf 3178833)) (node (node (lf 12953313437) (lf 16643981370) (lf 12953313437) (lf 12953313437)) (node (lf 55531042086981) (lf 104465953521726) (lf 55531042086981) (lf 55531042086981)) (lf 1621357445551800420) (lf 954846693215076376))) (node (node (node (lf 221195) (lf 16644137080) (lf 221195) (lf 221195)) (node (lf 10994466657705893576714) (lf 9372063005305799114848) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 12396644407632502292496) (lf 8121147479)) (node (node (lf 1543675923) (lf 7822194192156302082076) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 972878683709308936) (lf 12148170899) (lf 12148170899)) (lf 136354476007576) (lf 3277079)) (node (node (lf 12416393365) (lf 1116987273641639980) (lf 12416393365) (lf 12416393365)) (node (lf 532533) (lf 8191210135125922136086) (lf 532533) (lf 532533)) (lf 1013431976714764496) (lf 3318163)) (node (node (lf 1008911880251736216) (lf 131954281152576) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1630279) (lf 1071975470918910040) (lf 1630279) (lf 1630279)) (lf 1974509) (lf 94567328596012)))) (node (node (node (node (lf 1204359) (lf 981883684142137396) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 139652204838996) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410282221763) (lf 936859780147445834) (lf 120410282221763) (lf 120410282221763)) (lf 140203907735783)) (node (node (lf 7527046280383705464964) (lf 1144039659006836836) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 7453115184498247565320) (lf 3288719403) (lf 3288719403)) (lf 14295916739) (lf 136905708437688)) (node (node (lf 99516339626131) (lf 119857237147676) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 828743704692031500) (lf 105015777091751) (lf 105015777091751)) (lf 14832853197) (lf 3178801)) (node (node (lf 1286173) (lf 8486457135990288580660) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 792723701350400036) (lf 864796144030826654) (lf 864796144030826654)) (lf 1099008066820260004) (lf 3482023))) (node (node (node (lf 9463472261) (lf 9328836666) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 136354475212896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 8117504253868195217548) (lf 132507191877809)) (node (node (lf 1302667) (lf 9150395792063801491480) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 7010456377123196321800) (lf 16040452267) (lf 16040452267)) (lf 9003002017000365523092) (lf 140204243271902)) (node (node (lf 7822230220957885309060) (lf 98967589650476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416639157) (lf 765688909446594572) (lf 12416639157) (lf 12416639157)) (lf 105785658228184424664121374) (lf 3162439)) (node (node (lf 6375858207) (lf 136351656640566) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 999900283755282474) (lf 5033746499) (lf 5033746499)) (lf 131407143297191) (lf 3359103))) (node (node (node (lf 1368199) (lf 13691347020) (lf 1368199) (lf 1368199)) (node (lf 11879620745) (lf 1026940568519524438) (lf 11879620745) (lf 11879620745)) (lf 14027448523) (lf 2023603)) (node (node (lf 5436219409) (lf 136349643374616) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 8781397851398063046664) (lf 16174686381) (lf 16174686381)) (lf 66526426882073) (lf 3326217)) (node (node (lf 48929945346069) (lf 11543429164) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622809) (lf 7674755343157132083220) (lf 16711622809) (lf 16711622809)) (lf 53332690018385) (lf 3375445)) (node (node (lf 10537345169) (lf 1035944469373550650) (lf 10537345169) (lf 10537345169)) (node (lf 125907840311491) (lf 107764488405060) (lf 125907840311491) (lf 125907840311491)) (lf 16040960171) (lf 1080947482781679640))) (node (node (node (lf 1269899) (lf 116557561380948) (lf 1269899) (lf 1269899)) (node (lf 783720904639398026) (lf 134700510019610) (lf 783720904639398026) (lf 783720904639398026)) (lf 132505178595533) (lf 8523800631)) (node (node (lf 10403094675) (lf 7084360458003596869660) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 7231979435594699227144) (lf 1482805) (lf 1482805)) (lf 50033349713947) (lf 3162395)) (node (node (lf 14563877001) (lf 864790088797077556) (lf 14563877001) (lf 14563877001)) (node (lf 434205) (lf 972859989864153110) (lf 434205) (lf 434205)) (lf 1876195) (lf 3490145)) (node (node (lf 1335331) (lf 116561923440716) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511622) (lf 882809987549134910) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16175177957) (lf 918828891312324652))))))
set_option maxRecDepth 524288 in
private def p22977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x130633684c0897719b425d44bf8cda12fa185c66f06150c463378310861319bc18446a18cd21a820cbc07f032d066e03f819a88130184204440b80c2102a635c3c918d5355e0228c5e985b017c6164d558c0a1aaa6a9c58b005d354607e815780ba055a6a7c5f70c91056602e81589a7b01740e18d3c99fb06dc02b831519f931962b78c64994f00fc02d8ca6880f007c01584069a9b15d42484d4b838e15b40fa4d498ada07da206c0610819351e07884909a8b15b40e385589a0731d42ac4cb38bfa0a5a39ac6190d891cce3bb87348e1f0ab402b81b71a0632cc38787a90e651d4e39b87528dff1ee437f4d438386034238cc71904f1350606b8cb08477015c11d46eb81d201c602d807081671bac0594d3f81e611840684d3d82d6054a69dc0f31a73118c0684d3785ae034216cc2d901a134d603c8cec9a671cfc36a4d318e021d02697c349066534b61df841a9997332c0594d2b854e32ca694c7410e9b1eec3a64d2781020acc0684d2581de0342691c077055a1b9602980b30dca1ee436a8069000a1ef2171c2e301a1347607781f499a31abc2a14743816633440a546e981661b9437487b90f521b543a18d1d07f1348619583a89a3f017c15a80d09a3306dc03b8d189a3b001c0344d1b862a1c4a68cc0fb1a2f0c5467643ad875a0b3a68ac3130751344e06d84530d9534462258053077e0fea687c05307f5343606d84590b5a1b2a685c0b30dca1ee43ab84789a13038c06846ef8dde02ca683c0b30dca1ee436a80688d97014c3654cb58dca02ca3deccb504751e8e3de87a30ca534164d583871381019602980649a070da41c84d018db21c8a036c05300d9019601a806499b3014c6564cbf80a600dc033471380a633643bb87130472003c0028cbe99b3014c36e86f919b1332e665823e87271abc1c9471d8eee1c7267fc05d03a205523a4c7370e911b9e37380b2998b0da40598cc50315314e059847b18a61b9267ec0fb029109d61b4827499f70adc1d24cdf80f209d2397c7bd0e5d0a4603e80e50522337a650c49909ca3282367c6cf0ecd33e624985628f8f19cc34b47718f7a1dc23d7c7b10f5d1bb637680b28edb1db43c087c68ec31ef43b04cf786860eda67ac251066532a633e85370d6932960e583a89937038c65447bf8f821efc64d4979994a25e2661c46501a11b3607086cc8e3302cc66187188e2f1ee438b4cf383a60342678c2050b620902677c7a90e1d1b663d486d899db01540598cd1029933ae078857503f533a606683a899af1c6466b82cc8dc31eec3704caf995e0b32673cc330f0532e63298cb90f05337e024809a999f1eec38c4ccb999e1c3a385c05719bd1b3603e803f01351b1e38587130d8e1b3436a87471995339637480b28d9702cc37286e90d8e1b2c36a87431997332c0344ce38f521d0a670c7130eee1d1a66fc205047533761df84c90801336e068802302a931ce0208c7299b3019400181488117022c16586e119af1eec3904cd58106334e22f80d0999b333405946f58f521bd2668c6f5199f1ea43744ccd8dd631bc0a447258d9a1c92665c00707f532a603e81a919511bc63dc86f0995b01940598cad0da91c163cb8704997732ec3854cc9836a0522663c7b90e151c063dd87008e7f1ee439f4cc58e02330e3dd86e699830ecc1d2419980fe066237bc6f70f2e1c4265fc14900ca32f63788cbb8f721b5265cc7c10f4132de3668712996b1c4c05986cd0dd9067603f819c9967081411c419d820a0672658c2cb195f02cc38f8cad8f721b92655c1c5075132a6023809a994f03840384c358ce61acc61a8694994b14f44bb4c7b845231ea61cc07f03390e8e3398c3887430e8c06583a08e5b187c36046d18da21cb2651c6870d3f19a41ad869e994312ac64fc7670d321b3e36787b4993b324c369c6d30f7d326e33986b48e4f1ef43934c998cde3262369c6d30f561a621a3c68b0cd20d1c34f4c9985e60c2a64bc6690d3d325664885628d3b19a434e477d8ce61a623b1c563092e1df43b184aa992719fc35a472b8f821caa648c7610f7a1dea647c66906b61a823d2c7a50ca51d8e3d88762991b1a1c36046fd8d9e1bf2645c75f0edf1f043b74c898ebe1da63e08768990f1a1426e8c85828e1332641c2bd04fd32062fd851f084610f2249c7af0f621df2245c48b017a124a63fc497095131f600c802b07d9313e1e48c4e98f719bc1a6830898f30b3463bc70b0f721c7a398c7b90e6131d605e80cd03e91016030840498e7016c074817500e131c63a28c6f8f2e1bda636c0c3019200ba635c06108ce1012634c6870aa1319e23880d098cb118c631c1c70aa5159629a856498c303a40e1816b03e9317e074805b02fe01c262ec0fd027107f6292844683ef07f405c81f698b7182435546a38cd21a8a62cc6690d0e1a8262bc56f18ab118c2484c538f721d5a628c2b90c61313e0418467085115ce2b986aa989b19bc11485a48ad3071c0fa85690d55312604183c31891312e230855580c20f0420345518aaa03342a84557838e15bc2318556989310dc22f8428988f11842024c458462087c0174c438cf2139c34c4c418a5a1aaa61fc20b04fd30f63d687858f7a1e1261dc5bf185930e634b8c378d6630d63d58c338f821efa618c6790d3130be24f84a1005d30b610582bb049d30ae299849b0a01) (q (ReplayFast.packedGroup 6 0x397e22983bf080234a6694841a9cbb115c1df85b10801396e03d84550f01396615681bf19c9395e1a78e5582520c42729c55f0a8139460e581969c9f19ec3594e4d81de392e0e280d09c9303bc0e380d09c8f11bc2054e4585660a34721c20904fd39062ea8a4a9c7f174c2e88a448f7f1efc3d54e3d8932140a71dc9f906f225aa71cc37912c930f62ea8599187a1a5a71bc42f085a2c8a71ac7ad0ec212aa719cb2b02c22c4a718c0f101c62ca2717c5bf049d062e0da80fb031538b63fc83770fe538ae04082bd01a138a607b80fb16291b5e0858c38802b005436b474380aa1d0a713c051005d337e101828719bd38962c386910ccd388e14f8203050609da710c45b0b520fea70fc639059d38760e4810502b5380e2338e029c37072c15e839e993b0e3c64e4e1988e2314270bc35706151d8e26a87628f1715ec2cb45b38b661e2c3c14c95892e135429b8c95095538561ad86a29c270d5c708c1250615383e11083089c1b148c3554e0b8a4612ea09fc0ff032d04ee09f801902753826330859c8ef71dc43bd85629c0f127425d4e058bee1aaa701c3c908190fd62ff864887d70fac00e83f49c030f0c1f64dff8cc6168a6fec51d093a12f26fdc7610f0a165432784a89bf319ac3554df7893a12fa6fac22f061d37ce1a783109be30b9c3214def84520c426f6c3e30b4537ae33786aa9bd315fc2f64de78a3e108c2884de58b0600ba6f1c66f1bc317f435547598e761d626aac66b1aa9377e2c18581005d377627084a907aa111c239856685c7127428842d585aa0b8a313c6270c4a07620f3c62701a107660f381d901a1376e099830e9bb3049c25e4dd784520c226eac34d0621374e16d83b68f5f1ebc34c4dd189321412652c2bd1949342602b874719c632dc672800b04752e2e03e8d0896ef147c28b4b65809602725b1cb63036a2dda5b1cb6516c606f45c54b65837606dc0df8b6496ef06e40db8b769b9f1b843a04dcd877e34ce1fd8d3300d134e60e380f11a71372e02a84c90f3631c40a64dc9806e371e06d80689b8b16142f6408f81ae10c401d808e807f00fc04e4d3d820a34f26e1c6090889370631a85a90c2136fe0858196834b03fc0e081a5032d36f606c803b0866023a6bbc5f91aed36ee0cb8199021a144266bc2830406335a6dcc4c502990c760ab831d188d36de0e781549b6b18fc2484d538b1a354a6d9c4fb0aa516ee23185588b6b16d42dd86669b5f0814153836904f21c6c6778dae9b6314a433686aa9b5f0c5469543278a561aaa18ec31d064e0f2e1e683cb0ccd331603c82a919891c6603c82a906d21c626d6ccbb047533f618a8cfd0dee08e20d6c1ad0d5536ae31286be9b5332ec11c4da785e60c226d2c56f03f5368e0b681f29b4317ec2f94d9f8c5a1afa6cec3af073d366e2bf859c9b3317dc6cbc6190be1350e02e8d429b2b074c1cf4d938c021aaa6c8c369036e062a6c7c6030531363615b81d31a75319e0e98c669b1703ac0384d89827204fc08083089b0f18c46c2c5850be5360e1dd83f89b03186c0684d7f805610126b6c4711ad935f6236840c9af70a842d586370c21319e1628c669af311b42054d778afe17ca6bac5850b9135ce07e81549ae30f046b7c46d080935b635e8d5e9ad705b40ac4d69878210126b3c02d07dd359600383f89ac719a43554c79854216ac31b8c7904753586264814c9abf0b143184d5d823e085c0174d199a320e7a6adc5290d55356636c80689a7f010c0384d2d8d7a0e9268cc2c50d7d344e1628d0f88de034266bc29f19ae09da686c6bd0ab133c62fd86aa99c31af416283a699bb00a4083830b046533461d5839e999703c40fa4cb5878e0f1433347c180ce32f4664408b8542035c01c828901150ce6078848c86630cc432f83388f7b08fc67083fa811701d404547bb80ae1ef23dcc05719951ec603d8d128f530a8468646c780b21b1a13ac07904e91e9e03d8d2c8f4b117466847a1855a34623cfc05919e11e6e22a8cdc8f33018469f4797889a343a034c05300d101ae029806a80cf014c033418b80ee062a11cc0570471023e03a808e84ef01e413b418d80ee06320c8c07703210ff602c83fc87f701641fd441780f6105a1fcc05907f1100602c840087ff01641ff418f80ee063a11ec0570479090602b8240847f015c11f414d80aa05320a5c0550295052602a8148882b01ec20a441980f61062046c075011910d623a843484f301e413c441b80f6106a3c8c7b10f491c263d487088f031ee465a474b8f721e4239cc7b90e951ca639c87288eff1e043bf47678f021d9a3aac79f0ea91e1e3cf87868d931f04364478b8f821e2a39bc7370f351e3e39b878e8ef31cdc3bc475d8e6e1d7239ec7370e791dde3bb87988f1b1ddc3c647758f2e1dd200ac7bb00291cee3dd873a8e0f1eec38346538f4e194a364c7a10ca50056364801487230da40db82a9072134ae02b8d2a999303ec02a8cc882ef0c1c0268177026d320e0408c82988f01846234c5781e2315a214c0830851028e03e80a2813f01f404f459f8cd6167a186c66f06190c3e337830e9877017c61d424f80be093a13fc08104fd30fe0408c3e897b19b425e415380ba054a0adc05d02b5027603e809c813701f404d40a180fa02820aac05d02a91676335859c8b4b19ac2d245a18cd616822d1c66b0b45) (ReplayFast.packedGroup 6 0x114c3d347a5837e1e923cfc2ab0f3d1e6e02c879a888f14b42234e658a4a39920b2c1c302c934860e78d208f17173c3c54e2f858638ba670c1d319c137be1a68dee9bd317e46f440e1839a0382740c1251d0130fe15d8c3e809301241194efb82de31d277cc5b1018d3bde23882bf01a13bd6344869e9d330e6474c4e8f8cc6172271fc57f0bf2167a53cc0db018d1b1e332833687fb0eec1fe40c7818e1b1a47cc2051d1d1f6629184bc8faf1f843eb84d70fb11a0634086770cfa29e246dc8df0ba6236a47bc5cf0baa2932286ca471c7e290a070c10d0a1900fe070803e91eb23d447c83d711ed3bce24e85129de3073409f4eef8b1200ba1edc03d0b260f6a1abc357192d3bb62fd858b084217b2775c5271d893ba6103824e8b6715ec3c5860d0b65314e15180df0c76314a773c4330076036422683bb1dce360c3a08ce30e761d6c1ec84e308ed3b9e219803b01b2136426e83d90eb211da52cc4d909ba137c52c4e8b8cea15ec74586969d7f174475f86969d3f16c474f4ee58a5212fa771c5250d553b8624c84a89dbf1b4c3584db38ad636ca76ec3131c353b6e54386aa9db306f476bc4c902953b561bc82cc9da70ec41cf4d938a4a364a768c6d500cd3b3e18987b89d9b080411c4ecb8cee1a62764c2050f751c2e153870a9d8f1c1c3904ec58c061aaa761ccef04752c061cf8b009d8318a43604ebf8d921eaa75bc57d0b3d3ac63378c408b971d3438645c78b96196c2e34eaf801a1002755c6730d6134ce21185ec888f182404c844697c7080475147d38d1a3aaa3e6c51d0d5503261a5868a818f004c0028d32818b03145f180b71d622f8c06480c7018a1f345b4868b074e21e4415884d071615645ea47cd86be2f8c3e983550f992f8e1ad8c970d123abc4368be300be3adc5d54ebd8af6165275dc51f1bd53ae61b888389d6f16b45fc423780ca1b5411b87809d6b0e0c19d4eaf819203147574eb38d0e1a72758c15d03f53abe34385589d5b090437b814c97c701845f1468b8d16325a3e6c3770f99356e3008d5a9d57018402f861f0b953aa629086aa9bff181c1178dff06113a9e343835f192d3a962be85c89d470a843dd46c78d8e08ea750c2011d3f0abc11d4d599ab21d6a74ec46f08193a6e2c285f49a430b046904e998d1e1b02286c50d18713a5e27e81909d2b06d407d814c9d2701540de86ec82cb05940aa4e918a1e313a747c2a704813a360dd814c98b719bc62d4cdb80ba336a745c7ad0f0a1652744c61f1d0f1a3435f4e858cea1a52741c68b06961a82181c65106053a061a08c989cff1a3c1cc86c29ce712742b785750a2606946fe4e01838a38aa6d6c6730d29361621184449913167c2ce80511c012e7617b8123061d2d6629a8500852f182404c829696af020c0408d84967b0edc163863c910f200c277480580fa0204303822f0531200e03e808105b60884149480184420c42277c4ef10751ffe6d680688fcb2f045a78285179113be1838e671ce6221c0f487ff06e6200c27788970d4113be3f280830046005c03f84e909de04e440087cb092e04540a38c8916ae2d6429884fd0ae2145440248978186030404180810cb61a243438b608fff1ffc40748878ffe221c407472d8d1a1cb2448c2891679223e08884aa910f22441b98802910b22144438535111d22461838b9d112e14c473d8b69112139ee041807f0a42145244bcb9d060e39cc44b8b698d0e325a44bc3071cce030c06080bf075215640f08896913b1a2464b4897810201fc5c38bd5071e0da43f1814716d1224644e88910a6e225a44ec5330a7a22725cec373173939de06180bf010601fc32e86870ab21462739c3730fe91ffe1b987fe9cd314947344e65810602046bb807d004e005c2fd8e649b2f17dc6cb46538ca639c63b384a8996717fc35544438a5a110a5b0c5f30bea17dc31847ff860e1fd45b088010ffe2e72403c51b1ce51ffe33c81e9100e1ffc24c8e710a4220123ffc4e1010601f403f86990f5a1ed43b0877f095612a40888567036214b43ff8433085a2d225b0c7f5060e399c6598e7b0f9e201403f87cb1cee1f940c38b611cfb051c4014e7780fa01fc0d881331ced39ee659807d00fe0dd43f28127036132ce2958b9d86ea1f92183cb9d060e32cc1a68e7786e21fca738c08300fe125424c8517100939a63008e769ccb0fc42224cb385b6210e03e80811965208e1b888228fd317544354729844a0a4a183cb9d0fee0d6c7348827060e1ca43f447b780fa02041708e6e8e530d34732430783d239c442182111cf60444183881305de0c0c39487b718860d643e84e7b80fa020403f81b1076a39e63548296973b0dcc1a6837d10252d06143828316812ce659c8285173939de041807d0906110a739c08300fe151c28a481b8cc60c3a3f6c4e30fcf126425547cf810601fc28e8e728f931f243f387cf02321f5a3f3c1150226206a3e4c7c90fce045c3f64e75892e13642554e699cd22122644c685028e136408a84cd191212aa407c373101d39a61a68e689ce7127428b4e7180fa02041da82929cdf180c14b4dcd88a637326cbc0830102365a368c22105310c6618c86d10f6d39b624884429cd70dbc42d4e6986e22092733c023017e056a3c8c7910f8939961bf8812970b2d745c281a11699398e106820f0ccd398603c829f0dd9))) (q (ReplayFast.packedGroup 6 0x35727d8c6630cb60cd2644c0bf0ab116f62de8666973317fc2bf8c891731325634885c894df0b9c43cc1e51f6d21961f48fb090c321e44308869192a2192532c52b1ebe049c7b1421d8b0608742cf4a63838230e24b7ca6514c629ba340c68112dd3f361188fcc9c4b0bcc7124f4393d6135c4f64bb787c2127c25f493d9fa23f5c49e82091fb12e667e88f4291232edc4488b989fdb2ef45e3828516993f760418fdc928b0e2c1c389448b7716ec28a4feb824a07ea7f4c65d1eb125de0ca89769fcf156428a4fe5856609fa7f1cba1169a0a245e34fe1839205527efc1cb18713f761e1802e9fb7273c27089c89e8737a42ff857f1f7e006c0168f429fb3033c13f40f781ee052a7ebc57f0bfe17bc2f9861b127b24f42144fd585c20a6a7e9c38f13910f3e1e784289b6f0cdc6db83329f3702e47cd4fd18afe17fc6f485f304123efa7e7c9b1136e13844df4fb78c923edc32143198ce60c643be4fcd988a3ee408f830a9f970e1c4d54f658bfe3efc6f44f619eca3d827e4c3371f8f04243334fc5817602e41d24fc3832a3dc27e0c59f0cc60c227dfc5f30c3a09fa7dec59f0cc616042c1830f1f77047c0174fb985ea0bdc0174fb187c23ec27dac2f91f693ede232848c9f6b0bec0174fb388c6123261bc673186d3b7e3398ede9f6304cc5ce4a638a6e298a5cecb9d061e0bd40174faf82660c42090c52b185e00bc09084bc9f0b29547c28a1e888702642214fad824a0c427d5c53d13953ea64fc89eb09c227c27c2c4e11481138e2718f849f4f149c6b141018202040c3334fa5817a03340fd41df85f60cca0eac1df03a93a0e2968dc294d7148428849fd871e2f5238cc2050e3125de252851292df19d453548cf8a4e1aaa45ac8b509ae22d427288ce919b134c74148b593fa137c46644d9943a237c26c8a28916722cc26b84e5116922ce4b784df116525d61be8816916f25d44bb84d9116d3e8e2ea89689f4309b469f8266899b19f42664c858a7a32127cfcf950611321624d8c849f3b0f5c506413d802e04f47af488f8ec2223a7cdc0bd0ab53d461eb8a028c4f189c35f4485890a11f40684eef8b0e3bba75acf51005d13363b48c33093614f426686b502823ad27ccc76d09993c3e3398f0e9f2f0d0c7a24f3199523cc43e24f95842e089c01745018a62103c2804f938c3e3a243218d8d0c813e461eb8a0a9eab14b47aa4f8f84220c3a276c12709da12f2687c0611a1d3e361be895c9f1726541bb89f29f130d545b44f8787ae3b8479085989f0b284426e88d29f07288c26c88d6986f30dc34c4f81845216827bfc12f04620c3a7bec4f30d453dee02581b08c7b197c64b42c9859218f27bcc0bd0ab13dde23985310ac13dd62be85a09ee717fc2d24c9f8cf2327c7704f718362038c04f4f6f803600b41f64f6d845616927b5c4e109ca235a745c9931d162632781c5b11d4539b603e8083016a030c7364c8b9ed6205a52ccf6d1e06322c50e4a579eda3c0c7b288e714b2295a7b6ca15147e135c5114f6b86ee21327b4c1550661168e2c182190b453d9e234846b11fd3d9627384db11a93d8e05a80bf03f53d8646b84df14453d7e03f807d03613d3e2958f4f09753d7622280e7092132ce3358cb29eb714f47554f598b9217147abc46f080914160c285049eab18046b14f5384b2171a7a8c6910b1316243334a658a7a14d45324f4f897e049c27b4f1d99f21a62738c5830432167a49ec5ff1e3923c6738878891df23bc1bb837f11e123be49e88ee89530f5c2544f4d8eee1d1a7a5c37713d126261eb8dfa928326241bc8940918304544604f258a4a3c927a4c4c916593d1e3c687468d6314dc3584de58b4a167c1f38de49e8b0b9c1db42e98d220cda16cc2e905b123fe34386be91e30df447848ef91de0de447f4f418cea3d02384c709042524f61bd838112793d0e1f685a29d0b17447424f1388be3c4a7a0c5d10d2d3cfe1eb8b409e7b0f5c63f4f3b88be15da79cc6890b993cde1ba89009e6b020c61784bb097a0f0c090802e938719dc33c89c29e6717544cc45638baa249a249c56309261a526aecf2d1ab93cc633987ae9e5f0d0c1984f2d86ee0dc44e24f2b83960e92794c4e11bba1a6a793c4e10d2a1eb46ee87850c9e165c1088f0a9e4b120c2bb41d583aa0342791c1850361377629687ad0f6a1d843bf8ddc9e431d9c3c44f1f8d1a173278ec3d10786167278dc5d31d093c6630685d318693c5e3d6869a851b09b4146826a9e031a242e148af8232045c45744e389c63c02645c4db14212d6624c8b58895312646e88c8b09513c5629e8bd49a17037c6854f1388d61912788cc9f095d3c3e3df86989e1b10142e64f0b85b60a6a784c57703de13d2727c60d1c9d3c1e0e080d0921f1eb434a48fd921e23f2782c6870d853c0e27084d514513c0626a88d49dff0d7c27941f9838207e24bfc2dd0535243e1bb837f06e2243a47ec97f06f60dbc47e4e8b89c2266a4bfc8ff06ea25fa6aec98706de260264ec67f19390c761138d5c82e705cc18e4cc5836e331238cc1b70e31337607e8cdc8b67173c2d94b418ba23a2a59ccb411671387e06f8e1e9cb3015c72c4e53889e394a6e5c1bd1b95370622d8dc099fb0ab467e4e9783723a5a6c2c51f1b0939ce2918e729b7306f46dc4e418ba23902726c2b71c9909d615482749dfb) (q (ReplayFast.packedGroup 6 0xda407d8e968c7f1e6c3a2877518de132422c81bb010201fc55d80fb09fa3a5454e838f0a850d2e2d3879b19c611640dd805901860304039807f05520d2c67280d701b22af456382570b8e18fc6ba485f8b4e020c03f8b03157e217c557834b1609217e0418b0300fa2a6c3448027002e1f84825869d07e215ac57f8833887e10c442f47e1818632221a5c4c909fa397a109c68906962b3201cc0c3018202fc05a8ae500721a441258349192a198c66d833a80732b9441888a50b4e1f2c4198ac310b60e2c01c8377104900e60418b03077e114c0408ae100fa2a6c41982ff06a6399c3f08aaf028e10043a087470e0e32dc3858ad704a6095c5658b390072080c1094ae590622294572869115992b964198ae515b2216a572c38b15dd2b666e984ee959b092c2e4866306652b0e1a183068f7b0c543de4ab399c60fea54ec08100fe2aec5568ae90f3634c474b48318d1a161483447cb90621f2c43b47f5818602fc2ad47cb8d12325c0408ae500fa3bd41af835506962a7412b82530fea2bac1498acd05061f2a54ec5a700fe2b0c0408ae5018202fc00b802515b20814385870d199e2a74566823305022aca54ec08115ca081403f8ac300fa2a7406080bf050e2ace13a8b008feb02fc011834b06be054c559808115ca01f412b825315d60a4c56682831cfa1fd2418c0bf016a009c00b883110ee22245838b0d06b60d7c0fd8e6907dd2c3643585cf10e52c1e03e8a9d01062c3400b8081004a2c1c218885f10d6164c566835504ba08cc73c8dc29113225c64b4831914202fc01180c910622bcc1af87dd02a62acc0a388889bcb18146f250878c0a1672842c2211f59162634685888a8b10742a285109bf3181c6fc50838102020c6bb40e58532039404e508184420a5283fc5770d5219026afc46b1abd41f60748d3ea0f71edc27750798cd219b427a81ef09e141de2878c62a0eb080411e4cb989ca22e25b2ccb90b2910ee21d8b649267082480749099266045c484507382a600a412750718d220cea648c5fd0b0a17ba321c5f70c3219046488642a0df0d347a2409181220a6a193c66d064d3f261998337039e3f240aa506d8732374a835cdfb121d41a631485c29acf006c6b35067844a181c2cf506581d207d2831c52907c612ea5d0c4711741418631488fea0bf11c42348dc4a0bb1a3431485c49f3300cc6834d019a0201923e6c66d0f99324647f8d8d19191ad633e8f990d691fb602784ba8acb1fb46488564a0b718142d2410381fe040c28950598a5612fa6d3c33f1b4d185e30b8dc4a0af020415f8ff8974b2f3c2d68ba4a0ab0ab411f47bd8b5a0ab43de4ef988b63be2829c0d500d14146230840aa09f0d0c1258266a09b0e74361504b89d21a726bacd750c6138363368e0ca093009c1f74e639cc609fa823c285053e0b2a822ce631905340668082caa0870efc22983faa08319e433b89b2a07b006481e503f805600642fd85f907dd25461b8895083a307440ac4b3580f201dc59a503d80560fba39ecb2116262c5458c8daf16350bf6016802b05fa32d2371c73d0dc540ee49589210a6a247a7f0c1051fc140e607481fa8f1f16ac75087150f1e175a81bcd0907f640d6006903380261eea818c5ff1be140be22e8614a05b329c1324b7788462dda815c51b0a8e144a79dc5451e761442814c44b08f1409e0288232a04b18842e2502386aa08a4810c63d0611407e1a9901e9e63136c798411b9f7200bc08d830aa03f17fc1148e71189a167c18683c7009e046c017501d826632623c8c7910d69406e2348428916f22cc45b4e258cde389280cc5fb1ac52cf63068b3ca02f092c1d44b998b3a3efc21b8b988c373c4c30d85eca02b186c2f74cf3890e33ca727c2292021339e2138510967b1e2c673878507061e7459e4ce79c9e339c3c55013867a3262808c33d1b4d403e0288fdc94f30a8453c43018f0a1d842cc83010959334e0e0807f01e2334a806c1c1032d33060e28cc09a0f014c68343db885a0f6a07bc1bd098a03da805c453077e0fe2107c27f041e17b26b0c1bd1ac14026076856b1f65401e30c8642a00b18642f74ef38a3a3bca801cba9062a2f4a75cc69309ed37662958dd8902f3ae440b4f1d89c23c7200ac01500d138d671a86949edb180c17086428cf73254331833a8b6719ec2d94e1f854a387a741c0991d0513b629584ec9c0f17fc7b64ded8c0a37b26c2c5fb1b0925de2908976843b181c10e4ccd8a3a381a0b2c0fd02c908de02b823688830154666443f88821aa421f4e139f72384a800c04f18fa04e27ffc5c70b8a161c20243ed809e0fb27fec15b1ff70bdc1854ff981e2330a7fbc2110b313fd60f8839c9fe707b40f347d98bfe167a312c4eb0fb1079e31281e699270e7436086c3076e2e8615c8e48873b0e741cd80d08f7f1efc6d648618a6a324a045cbc717422d340458ba8824319ac2ff812104523f042cf834d06a6198c4678f7f061e04440998f6310c23ef27f8c07f0106145a7e8c33504a60cea090cfd102413fbe0a783369faf197432f810e9fa314b465941218bfe04841128fc38afe167a645c69104963d6249ec58107c2167243cc5a50b3e16041f64121824217fc33588ce824317fc5cc8fd110f2299429585ff0afe16742cf83e107d2086449e8c8b024200bc25b8fc290f307a443c4fd185ce) (ReplayFast.packedGroup 6 0xb9c00b813d210600943db8233016a01c41a1826e827b04f405f80b5060e07cc0fd85271ebe04cc109811106be0e9c1b980fb0ff1084e09e8307017e02d40fd81f30a4e3d7c088813306be084c1b7801510aa175442c4213827a02fc05a830703e607ec2938f5f02662014088835f04260e9e09e8307017e02d40fd81f30a4e3d7c088813306de0d7e00a883d0fa221046508677107d0c1e18385f7110e0cf480888030c1a0edc1cc8383202602fc05a83a703ea04cc31f8111002a0d7c20a86730d3a150c2ea86350fb6226435984e70da51a7609e80150d3a17543ef8895113615944414307910e404c1838dea8d3b1f6c44988990aca220231fce4f110d0e9e443880320220cf43068e4f074d183605f8023076609447b443a783d202d47d0824b074e15a41c088088ad300542e888708a870dcc4234415802a228c2ea889e874f00543f885d10fdd0d7e00a880d0baa2022183c0bf016a008c00b81ab03ea148c09c413d817e02d40418023002e01fc3e7813d03ea07cc09c851b0a2e19941af9013060e0c2a1afc0bf016a04f403f808303ea146c28b86591bc204f405f80b500fe020c0fa851b0a2e196428a85690bee02fc05a813d03e62b0c05a813d017e07cc0fa851b00fe020c28a802302aa145c32e866509de1f3c3e48d4b100e005c09c8015066a0cdc1c1824b06be2d7426f84e510fd0d7e34987dd0fbe1f8c3eb8f18827b005409e81e9100e39ec03f80830a42145c33085310f9e0d7c1d3885d06de212a1d3c08301020e9c30585f4874f3b7c459837911690d7e03f80830a42145c32c8de0827b01fc04185210a2e199432e80bf004605543e780b503f60d7c09e880309de0cf41cc8334871b0b7c119435f818602fc041807f1fcd0d2e143828516b5005600a80c3004e1012043c5fd16ad00e63048c40802b00540648038802b0d2c00a80c1017e00941278887073e0d7c4248837108a0d545b4884b010e2e921afc015110e0dbc42d835511110d2e00a803904e70d5444e418b8106020474d41698cbe198c2e14039802a212401c88031cd500e64078848802b00e400a882506e2212207dc2df00e701f40408e6e802b062c00a835f0a860d2a00ac0c9002a062c06080bf00fe2da41d38073106e2174414838f170501ce44e80c10192018c00b8025049e09b4135807305be420c1194087870e0e2c413407381922da40c5806301820094127826b02d202fc1d38015018618c40398823108d01ce2e780731096227c1128373102101ce041807d00e6020403f860d17022e345c88b3717260aa41c6845301aa3e6200ac18b082a3a9c1af80150192217441b80c1017e0e940618829192e0e3c043855b10a23c544294015818202fc20a8ea703160d7c1d280c3002a0ddc4098387192e021c2ad881d1e2a207a00ac41506be3a9c0c580c1017e0e94064884b00a6020c03e80730102399c41a838517a22f3c5b58bbb168a114c1df81b501f60354019801504e6341a20ac4150a87062c2a188970d39150e05f80b503f6149c01184e9027910560c5834b817e02d40f9418b818202fc1a3869f03161a1c1d442758c0a39b201cd0830071084e1b987f8834301f4040872883172b0c56c40398072062c43b418f8cbe3a3a0c5c01703160d7c62f86a282f71a8c0bd8c970cbe385a0c5c0b5002e01c20bbc283163903e658b85931645021e041807f0cba021c73b40898ab2021e28d8516807300e40648876807300e43e581770316021c2d688a10b5a325c183885706de2112043c0c1004a093c06180bf010201fc5698ab9010e18c41d48ad720f60da441b88270716212a043c0c1004a093c0418adb08a601f454a807f157202045698059017e2b7c2d488a10be217f42fd869d101621f41d480f90112021c6628ad683170304012824f01060204356818b031e2b4c56d8adf08a60efc2d482ab0c2a2acc3c9418f8b5a21c20c5c18b0b5a22842d68b6906b60d5442b816986ee208207cc07f157202fc01180f901f62a94555816902a5062e01180bf01820094127818b02b62aaa0c5c0c1004a093c356818b15ba1af40408ad300fe2ae456b83691075062e03f8ab9036a020c56d83bf08a6132427e85430ee6338c1fc41778182009412780bf004605dc34388a102b6222c2d685a915562b7c26486b715b905de32d808581860304041808116c100e606080bf106200e40428691075102162c285c9007220c406080bf202d00e641887cb00b2020c03e8073004e005c040807f0072084c733885f03162d8c0bb8aa915222ab455b8ab509fa11641df8085082a10ac21883ef1561021615484fd06d21d443a787530e3a1c143778e97031e021400782748317084c733885f018602fc3fa87cf1076062c2ac808101062b9c03e8a970d12009c00b869d07e215ac4198ae283171fd43e78689010601f4013801700fe0da45498ac50fc21a741f8856b10662b020bbc213113a399c42f85a700fa008c040807f06962a8c5648ae906d20aa431f8741199e1c0466f818b15a2067c0d08177154d18fe0419043161d0d2e0dd86890b4e020c0138017010201fc22c84c906962b145738369055218fc20083bb16120fc43e7904b110918fe041808115ce01f454f845900b201cc3a08ce3199e339466f80d7159e0974576434b8b4e01f403f879b0e821c0431f834b1526)))) (q (q (ReplayFast.packedGroup 6 0x98c0bb478f8f1e1bae0be80450dd51e3e5978b19166220a43fb878e90532cbc31b88288f1f2c5c07c878e910b10341e08b22910711bc074805b0102380415f8b2101a2350c15681c703822c4c59683151c52220c37c8cb71d9a211a441cdb91656317c00e8f56904b0afc04080e900b6415c594882501a1220600a85ad0b562c946898b30848306ec02a8315110233946768cef001e0902440c00900163ab23fcc63901be0a7416082bd16322c6c3fc8b170e1631dc40f487f853a0ad415b8b191642081418a887d84821bdc74a48778c72342a42fcb1306562c8238bc71701d22a3a38bc0d3006a01a436a871701de388c58e485d820e3f1a42dccbb00d121665938e0316490ebe1d78ce090af054c5894855853e0a0c6688d0090a713243a046d1837a06e45898b151a7a1b4454748518e7e205461d8c2d164a169c1ff484f9b3a2c7a425cb1f04a62c5a423c7f7162d0046008801302961bdc11d48458e8a1d1c6378cb70296003c11d484180f20aa4672416d82da2c7a41fc0a9015e1134225844f08a22c945938b2d1662020c7018ba10fe22c7241ec4650d7a15ac2ac48378fde2c9241accb51c4d20ce58f832316250f6e6ab8b2302fe15b40e3903910662c940748d4b106a2ca469f8b1707b62cba41ad00918aa3d5427b48339af23bd427b482584020a8406f847108d62cb4593807b089a0164412874719c632dc6728239037a06e41898b131a7a2c52412c3bf07f61f5e2d68b2e8da3016458e80df006a01a436a8cc70da22c641508201101208e4598831308e211ac5968b271cb606f40dc87d716251b4658e80df006a01a436a873f089220942d387df166211c42358b2d164e01ec80584c909862c4c595816f20e63f841958b15164206dc36848259a222c9c23587e3166120860748e31151e00d44114759806a37323a0c15b16251cee6338f488b270ed458f43db8776113400a8833104e164c58e80df0c7620642d68b1905861cec1fc874108d62c9c31f875907b51d06074805b1a86034458981c71e911cee2c9803d07761d0439d83db164e1d2436f87470f1a208c5478833104e11ac58e863b1042175a411c0dd00d120862d48b310b5a2c64161805f0e921b7c6718015089a016406f8dc910422a3c07480d10366071467282a31641206640c83fa82fb05f458f416b802a03a402d844d00b220940068013077e2c9c419882308d605ac2d68b19058603440d981c7038a2cb4590855f18a620a20b5c0e900b611341ff84c709862c4c59681c302d63f8466d8ba118ce2c541618b1d164206dc58c80df1d452096412883396621d2c414482581d2113441183fb07f216b426384c316322c4c59682c3038605ac2388cda90470054074805b089a1d1c6718cb70eb620cc4138b1d10462092419cce30eb611342388b2d0abe2094414cb1d104f098c58f482581be18ec23d48238abe2cb40e380d1053a0afc1618b1b163208142d6823a904301ec593807916361d2c2f48b30903f0a0c166481d86462c7a40ccf470bad205618f8b1e9027015c37787bb0ea6004c20d481180f23b22407ce1b16291fe640487f8901b16c422d8ce319de0fec405c0131d3d202606f82af1df1200e00a8b2e8fbb02942d5870b0e2a1cdc00a8d7b08b6114422e8b2516522cb403087dd040a2c6c15e8d388fbb18dc2d582a118f208ec67787230fb91ffe31b85ab05421ff4005823b0e2a1cdc30847fd8542015c3dd8caf03fe08141408c831635150e2d587f30a851fe654787f784c22c7a3facc6b16491fce000800b0ffd1fc62d381c708da01842df8b19165e0a8400a87f11a72034459480e9151e1fbc372c07b08961b923f8c5bf16320a842d382bf0c462c6c03c82050f76315c594844b0fdf31ac59347e9962638cc68d47e3965e1d2e3a58e1f0e960a9431c80df1da91d2e152871f0e9637023efcb1d054a037c77c8b190fbe1f861298b1e8fbf2c74152863901be2c5c01a80690dba1c9416687dd86f20b3a3edc1b31ad51f5e70e8b148fa33a7c59247cf802a18d431b8b29163a0adc3cc47cb8b620eec22d84008f930c2464c804d02711e4e49c837513c91dce30182df21011d463a88947129a0e3c4ac4751928a252c1c289548e9f3ba41374729860e23a2369c6d316be10c459446d3886610b459346d18546341a34ec0dd1ab218fa321c1c302a918fe21690288a870abc3724509915224bc08b8904874f07342848198860f22bc460890a84270e2c7e541a186f60dbc488413d86f20dec47940fb93ea0dbc4e940c58bee3acc6cb86190c8623fc32085310ad6031200ac01501f6068409e85430ff904f600a907b01f600543db8e4f060d03ee07d87fd06fa18fc00a813d074e213c40c8213110e0d3c173824b02ea09b231fc0fb06de0de43fb44ab826612aa07dc0fb002b420c00a460d849609b22b4c7fd06e620ea2a1c379109d12ae2958f5e882b04947af43a78ad221aa00ac0150fd221ca0d0c2df03410e3624c811509550d7e19f8c988427404c44341fb80fa0204368413d83f621cc09e8819002a17542e9886b10e215f48338212860f084c3f983731025084e1b8837d0fed07ee0fd813d060e420c1af821300fa02046c7435f802e00941c64307a10604f400b8025060e01cc119430783f604f403e80810526084e716837d06f220520fdc7b709de) (q (ReplayFast.packedGroup 6 0xf4547817d029606e4596846908c62c9c59487590fbd05f622d875b1652117c2318b27165a0efc27e8d2907f5052e53d85b7007a2a3c598845b0b4e01dc36540ed94f604240838029049e16dc598801f0046003c068814b151e03e40768b288297008c00f800f01a2034c53d8109020e00a412785b71662116c2d38105162a01dc05686cb0046007c00780d103722cb47188e490fbd02b60148a7b053a1f743fb8b31103e093c0568b13020e04242db40ad80460a7400f800f0fee2cc401487dd103e093c31580d10c52169c0be8b25016202b407a86db104e052c0a383ff163e1d2412986df104b208458b414b801e3b64412814a904f003c6b0814d104b2cb426385590ada2caa36dc29d001e1fdc59880290fba207c127862b0c52169c0be8b250162029c01580190df631bc3a486db07f61cec00383bf07762cb40348b271646156c54785dd0a16143c5bb83ef04aa3ada40fc7dd0dca2c74151881e8eb32c9412782510b4e3d4c58b8759151d05f63ee817d0fee2cc20bec02b02f91fde3ee82a50dd516f60a68c71201516de2db85bc8fbb2c641508b1d00461f741568b21003e39323eecb1905422c741568b21053a3304157862d16611f0635c85e70ccd1e3e35f865b0bd91d060df87db06422c82153c5ab055e08ec38a875d0e6e0a9a010c029001e1d042d38021048a2c62010c78f004a008400787c100f201ec58d8b270566119c69247c1855e11443ad81ff0f751e3e0128021037a06ec5968b2108da3932387c2af099216c443e46ff84a22c5a225c45105623392130c5b107f5070615c8cc28367182c1fb85c682e732dc47c400f82e62ca4007844b164e1bfc3fa400f82e62ca43ad870f04c22c640d9800f038207145478b151a462c823adc0dd06451c3e2d386ff164a0334205470780ce001c1fd46ff8eb605cc594844d04c22c6400781c1038e07145478b15165a2c8406e84c90f4105ce0b983228a772c9c2d38e0282e72cbc1308b19038607040e28b13162a2c8418a81730e1e33f463780050db601aa0b9c17301b62c7406680b90f1e1f7459885751b6905ce29d8261163206cc0b98b250b5a40dc15686fe82e7098458c853b036629ec6358b2700f61c1c3c787dd1662071459087c116263d5c0158173163d1f0615683150f72169c723470798d62c9c0e38b2d0a7603343838cbf07f91c1e03d826116321b6472c86ff838a2c822a1c2af0a8514ee0e38b2d08b22c9422a87ee84c306cc13080df0382071c0e28a8f162a2cb4590878f00ee2cc458f825704a62c7458b80db054600d43fb8b290a762c9422c8d068a7716fc82842618dd609841c4c0db0647037c54742618eb62c7c12d826116420a8c54787c10dba1c940e38b2d0db2014c1918253162e209437f86f10e0e2cc40e083891c520b2c76c8283164a30ec58d4261904a1bc419181b3039e072c4138b131c522c94383814b1662098471743898366070c0e081c50e1e2c4c58a8e2916420e241c2814b00ee064429d8ce4904f06cc0e781cb03a62c4c7148ed71659209636a87c10e2d14e615285388f831bac06d806c86471f8458b83230dd51c3e0e181c11626332458a4323807a2a3c01a831301b62c7c1918b130f821c3a40fc81516411fde2278d068fc71dd43a247dd838638ca3c7c73d0f1e2cba3dec523097d1e3e0d980cd01721c1c58c82af0b56070c5898e330382071c0e28b15165a2c8403b86af062a08fc3dc871501ba1cdc59486130aea18cc248475b83862c4a39ec45b08ae20da39dc4c907fd1c1e0e287068e2f00f45474707807a1c1c03b870f83822c52383ca8f16420ac40d98b1f04ae094c0e38b1d162e2cb406d803508ba341a375cb1d0dcb095c58f45398c6e0b3a1fecd6916450f6e030801501a238ac16082b716362c6458e8079040a220406d87dd1d450a9e157844908da11842338613165a2ca459380dd0dca14e423d426381ba341a130c20b1636081c58b8025004209842df87170e762c92130c02d1d3a2c9426484c7047b2cb4595821588e21af46a2417d8b7e3a720bbc1cf02b505ae2638181165503e612c87e31639037e007803d84b62c7a007cb2f01d22c643c7803d165605fc6ab800f164a220c62f8d3f163600740188b1701f208140bb400f807a2cac1ed8b2d1aae2c8c3c78b19165e0054074805b0b5a0eec22c83fb0e8e338c65b875b0e162c6c15f800f1626070c6a18ff908d62ca45938827163a037c31d863e801f2c6459785ad007a2cac6ab8b2307760f6c596845907f61d1c65b870b16361d14637878f001e0c5458f8b2104c2098c0e28b17104a2c72007c23d001e358201ec78f16322cbc00a80e900b61bac591803d165211943838b25077605ac58d8e01057e2c8469c8d43165a2c4c22c87bc82d72c645978707164a16b43c7803d16521bac591801501d2016c0b580cb058a2c840be82150e162c4c38a874907fa130c0ac8fe1165a0c4c58a8da507561c3a10ac3151a561c543a484c707f905ae1388465042a3fe201ec6eb0f1e2c64597801501d2016c0b58b2508de220c58d803d01a208566a181c503821cf201ec78f16322cbc15c8b1d01be18ec3fb8205054e2c8c58b80f9007a0a0c40f8ec704291c1e58c878f11062c6c1028b2f0dd603a40be8d3f00e22c5c07c801d006205de74e85a70e161c343838b1f042a) (ReplayFast.packedGroup 6 0x3c3e787048e0f114437b8b190492007c011800f01a61d6c068846116511c161d486ad0d7e184c236873701a2034c37747038216043407646f7807a2c4c01586f7037a35bc59646f7807a2c4c2038315164202b422885a70b721b6c189800f163e1bdc6ce8b1c8def1bdc2378d7e8def02b41c485b908a2169c4088b1b007a2c4c203831516420c4c38187fd0dee01dc1d5880e8e072cc40158639188e2ca237bc3890ffa0b3c0058ec30e451b6e15b82bd163a2c6c1c488108b7300ac22484048b6b2c847158b1a8a7f00f4589801f0046003c6c680f31642347c18a8b188a3300dc3ad869d08f22c9c2158e90898702b46168b1b00f2341a228c02b0811101e01584091afe11b4596803d162611240de846116521d6c07a80ad08ce2c9c03d8ced00aa1bbc3ae86ed0eee11bc59885a7165e18d423d85370c250f6e6e3800504710cbe3f987b8831b1bdc47c41058dca2c6202bc70319de081418a8238807b00ac02b8b31031a130c01e805716620b0c58c82bf1636081405681050fae08ea082c03d00ae2cc41618b19020a2c541628b21057e2c6c1b48205015a1b6a0c6c03d00ae2cc41618b19057e2c6c1628b21020a2c542d3870680af00f402b8b1d05660ad458d8b19031a1c3419785a70e150cbe0c6870d007a015c58e82b516320acc58d82050fa200f40678406831b041458a803d00ae2c7415b8b2105662c6c1b482b51632081405685b880af06345928057163200f4067802b049210320c6c0571632037c5478053020a2c5401e82c116420aec58d8389031a02ec03b80ad01ea003c22d86ed198a1c940cf832f0756368c58f432f871214e459741b9871216c45f18846836700dc4424057805611441c4818d00ae041458a8077015a339401e80cf005610144068b24831b00f406780bb020a2c54056801f0046029405781b9036e2cb45908c6701be0b045988a8f1632063477c8b24831b003c044c3db165d00f601581b3007a1014592403d81122cc4011801f001e06cc068803d163202b4069810781be3be454740898046007c00781b301a2034c0448b21007a2c6402b8105162a01dc0848107015a00ac53d853f0e322c9c2da832f031a199c2f383a916360c4c1028d2b0e1a33bc667874d19ca09e40c48518865f003c044832f164116d653d800f020e04240448b210e322c9c2d385b50e0a2c9238cc5e5065e199a382c023003e003c0d980d101a600f458c80ad08a6037c0638a8e8a7f008c00f800f036603440698089164200f458c8057020a2c5403b8109020e02b40158a7b0d721af43338b2d03721794593845509fa1bbc3a985198b0a1c12197c6b9065e0ea20d9c53f007a2c640828b1502121d6c0b88b2916621184231845f164a2cb428c8b270b6213f40d98a308a7f0224590853f163e0c843ed453f889200f458c8057020a2c5403b80ad0dda33943778cb719c61d4c0ac8b310a7e119c59285b1101611241fd453f820a2c5403b80ad089200f458c80570dde1d4c0ac8b271662112403b80ad00ae1bbc3a98ce519c637a429f84fd165a11b459285b1077e0fea29fc4490056006420d8419077a10ac1f78b2282b31124237847108d62c94596853f164d022601e8b1900ae041458a8077015a06dc0ac817101121124237847108d61bbc5928b2d164e1d4c29fc4fd0f4d02260ac8171020a2c540db803d163201dc0848107015a003c53d853f0b4e16d45928707163602242f48b2d164e116427e88128e0f02b410283690e161b6e38685b9999e09e2044c5e70bd218a433380890e0d14fe011801f001e03440ac8171020a2c5401e8b190212041c015818d0a7e16e4593453f8056056436d8e9d164a05c40828b1500ee02b40db803d1632015c08381090046007c00780d1031a1bbc3a983bf00ae003c53d841b09f61c1c33385e70a7d1c1e35b855a8db705640b88105162a01dc05681b7007a2c6402b802b020e0424011801f001e03440c686ef0ea62cb436d8b2709fa1c1620d83bf09851b6e58a85b980ae17a429fc719163506360c68b2d08b2130e74e8b24831b003c53d8e9d164a1134594818d08a62c9a0c6c18d091218642ac41ed9c6203420c6c6310bca1adc3334171803e008c00780d30eb603442328b2882b3041458a81b7007a2c6405680f5003e008c0078b3102b2034c3ad80d116521184231845f164a2cb459385b10d5e13f40b884c3165606343ca902e831b1d6c5948463165a117c59384fd01521c143ba818d0a7e067c2ae8efa82e339743f187a482b32cc40ac817083a340cc2004171820a2c5403b80ad036e00f458c805703da1bb43bb802b02e22cb40e885b108122c920e8c6af015a40ba0b8c1ed005635f45928b1f007a2c642d88057020a2c5403b80ad036e339436c8ce30b7207440ae81710e0e2a3a2dcc03d163216c40828b1500ee02b40db8ece83db116c22b885882b32cc401e8b1900ae0414015800f0b72196c346869102b211442d38b31162a06dc03b80ad00521bb43bb86150d5e2cb40f6846920be17d42fe827e83db007c011800f01a207b42ac45b98212041c53d85850ccd1146228845b1652311c592403d903a00f214ec45b01f205f654786cb029716a4597403d8212041c0148a7b049e00f459280ed8b721704333403d94f604240838029049e16dc59885a7020a2c5405683f701da))) (q (ReplayFast.packedGroup 6 0x744238824f01a20c4c67681bb16421af42ac81f10749019e0b88067151e0e2c59286e50fbd001e0b8800d165a052c02b8b1507162c9401e8b13015a131c5958007028a02cc598856d02fa2c9c03d829c816700f45898007028a051c0068b2d0296015c58a810d02160e2c5928055015a03d400f80230052003c53d85b703a211c412787810166034436a8c6f104e1af43478fd11049001e003832280cf0e2c07c8b24800f0e2c592803d1626131c5958171001a2cb40a58057162a02b407a802900ce001c0dd8b210ada05f4593821516620e2c5928171001a2cb40a58029165e20543a58759163905f6234907680cf00345968057162a00ac007807b00022c9c03384690a1e10a436f855308561d742ae8476800f015422086ef19b20c4c3a48007049e169c3cb4171801a2cb400f80231a722ca20a5c01f0046003c069875b01a2118c594400d831a2c6400683890dd5003602b8b150a6205f400683130052063458c82c1049e29ec086810b0b6e052c58d80791662169c01e8b13037a0e2c5928055015a007c377829d0e922ca43cd8cd3164d052e7438ca4801b063458c817d058200f458981bd07162c942648057162a043408580ad01ea00a453d8d610df61d240a58ced00f201ec0068b1b164e10042d3824f0bd60cb4333414b87162c940b8814a82fb063458c838b164a007c011800f032206e4069875b07122ca458e81c1056a052e598814b02f906e659081b907162c9407a803d162606446b086fb0e921bd40c68b19037a132402b8b1502160154056802919da21040068b1b08020aec2d381d1049e2cc419a868f0d5e22320dcc19107162c9407a803d1626358437d8749031a2c640de84c9015a095c58e83f9071200346764191831a2c6401e8b13037a0e2c59284c9015a0c4c3728b1d163e0e2412d8253151e2c5c01a80690dbe130c68387490b4e3aba0c6c1b9163a0e2c5928391166216c40c6803d1626003c0c881ed02f906361c58b25007a2c4c07a82b3056e2c6c5908315031a35821c8c1b9163a00f458981bd07162c9426480ad01ea003c15c817103a233b40f6c3130b71074603c807b163617a4593410f8b62043a0dcc389032300f458981bd07162c9426480ad02b31f5c087cd09206a100202bc38b164a00f45898055015a01dc0da810f16320e4458e81910712169c02b8b2d09921164377874903a1015e0118391163a015c00f800f071207b4068838b164a05642268e3082b306e4598815916421af41c88b1d00ae003c68a8077021e2c6401e8b13036a0e4458e83890322169c05687b882b30e4458e810f163200f4589831502b10e460dc8b31003e008c00782b902e234940f6c1b9166200f458981b500ee0e2c5928055015a112423584710dde2c9c5968749077e13241fc4191963a00f4589810f1632064458f831516420c4c02b800f1da5064658e805707162c9400f8023001e07b458e815916420e240dc8b31007a2c4c0da807707162c9405680f5001e33b426484c7165a2cac6b6883d1a9d056602b838903722cc40878b19007a2c4c0da807707162c9402a80ad001e064437387a107221d3426484c716362cb459581590bd22c9c1df841b09f614e20c8c38b164a007c011800f03d9015e1c481b91662043c58c803d162606d41c58b25015a03d400780cf058a0afc5908b1b062a0da402b83910322116427d8b2d0c5e156a0dcc10f163200f458981b507162c9405685b108b606e42038b1d0712114418a86db1641101e0dc80cf07162c940878b190b6200f458981b501ea003c15982b716362c84102887f06d20c5438784c70f3e11445968b2b0e1a1d6c3808b291b6606420dcc38b164a043c58c85b1007a2c4c007840703720e240be8b1d0b730c544278b2083730e2c592845b021e2c642d8803d162606d403b8055015a1bb43778cb70e9211442dc8b1d03723a7c5478013000a10040a38cac8b7300f4589810f16322c7c1c58b2508b606d4056807700aa1bb465b85b104ba3a8458b445187162c9422d803d162606d40568077021e2c642d887b8880f0e2c592845b021e2c642d8803d162606d403b80ad06261ee40bec38b164a00f458980f5003e008c00780d30eb60344594846308be2cb46e58b26821f0e2c592803d162603d400f80230052003c203810f01a61d6c1c48b29163a0ad468f81c11a76093c22f8b31165a0c4c5938b2f0b52372a087c451007a2c4c0da807707162c94056810f16622c7c12d817c821f01dc01e8b13036a02b402a8185080e11440598c6f07162c9407a8029001e0b0c127831305f633b46b0810f098e2cb42528b2b08e214e62b6855288a30e2c592801f0046003c22d844d16622ca41618ff887230e2c592803d162601dc0da80f5015a33b42638b2b09922cb4220815d00aa1bb439986e70e0236441c8819f07563522203c18507162c9401e801f0046003c20382c308a207b6224844d03d9114601e838b030a101c16181710b4e00f458981b500ee0e2c59280ad163e096c3658a8e880f3f5c0b485c30cc2043a1c5c03d162601540568a7b080e11442d385b90dee2c642df8b31165e1c0c58a8077036a1c1c37687250eee170459086e5163a18dc29c838b0c25170601e8b1300aa16e453d84510dee2c643818b15036a02b403b8b2f0b7e2cc412485c10b4e101c189801f0046) (q (ReplayFast.packedGroup 6 0x4458c8b25004201ac417831516422c7c12e8b17040200d403486d50e7e331c009823b166202c41d7873b165901ae00680df151e017c58c805d00220c4c0358b1704ba2c7a035d075006a216a010cb1f001a018402f818f04ba0c3c40b400d801a2cc400a80df151e003c0108b19055e052c69380d1163602b415b870b1642331c36a806d02ba02cc58981bb062a1cf41974021829a0034598801501be2a3c003800f1a3e008459280ed1652117c59383bf1c421d2436f824b04a22c5c01a816b00d600440a9c15d02a503b63ad816b0dfd008622482b5002a001c007879908da119c2018b29165a2c9c076803118da093401040ed80f6037c54782b5002a003c3cc8b290c6a1d6c0298a7b10461a7436e86df0db22c8c3c6875d0bb2175c23d84790d26163c2ae855f08560fac59584b109ee03b40b78b13037a112c59083b306520e7a0a6c14d020905ae06f8a8f006a1124003800f1b9a01a459386d508d21cfc59683ff0e7620cc429414d801a2cc400a80df151e003c157814b1a4e034458d80ad0e16331c36a814d164a116c063414d81be2a3c0d9806882970abc00a80df151e003c06784490296031c5928799165218d41538205163639141008b168297037c54780f50021003600a80df151e003c00682b9165203443ad846f08d62c945938d110e8e32dc6e68035162e094458c870b1c8a2c6a083c3c107922c8c31f8b2680b30b1c598846b164e11c4596807b00b21d6c224820704162c5c58d829f020e1bb438e8e22820f033c00780a90da103e658e863b071203e4103820b162e335c58d40f988ce2c9c2368b2d08de2cc41c48007049e02a40538716815306f40df885e814f014c03d82a5089221dc6838e3700620f0463640a5800e003c2638b130656056a009ccc70e7e3a7c0098e2080cf2c4c0dd87e880c7312c591405782aa2c4a008c01507122c743ad8b29001e018c0568799164a2c4c083816b01f22c4c00a8389163a1d6c594800f00c602b43cc8b25015202940538057165a34ec02f8b190b5a004442283fa80af03e4589801507122c743ad8b29001e018c0568799164a02a403380570e76017c2d68b1880cf1d143a48c6f0dbe019c76c410781f22c4c00a8389163a1d6c594800f00c602b43cc8b2501a6041c6d28b2d09922352083c3890b262c7207cc389163a1d6c594800f02ba38cc2c98cea815b2a3c05680f582da02ce003800f02a902b61c48b1d0eb62ca40078b13163e0ed4056815d19d638ca056c389163a0ad458c82b716420c5415c8b310b560acc58d870b198e1b543888c6f014a0524033c00300d5015e00780d30eb62ca400a8389163a0704598879901a22c9422f8e21077e2c9a01ecc391629003607981c0800f29ec1c58b2500ae2c54085810d000e116c22c8453089a2cc45968b271652143c2f286670d6e155a003c38b164a001c58c8023003e00f4598800d165a2e8458e80df151e1f5c53c403d807a0034596838b164a001c58c814b015a041a01ec0b3000e2c641c58b25007a2c4c056806701ea03e459885b104822c8415b82bd163a2c6c3fc870b16521c543a48e5d0f962c9c6248b2281eb033c059800716320034596838b164a00f458980f5014a1d6c1c48b29163a14fc15c82b3029a2cc458d86f90b6205ca07cc0b3000e2c6401e8b13015a03d416282bf16422c6c0dd83151a69019e0598007163200345968057162a00f458980ad01ea143c593807b00ce03e459882c5164206ec68b40f980ae2c540068b2d0a1e2c9c27d80b3000e2c641c58b250b62397a033c0cf01660034596803d162603d4052875b07122ca458e853f029a1bcc3a680668167001c58c800d165a0e2c592803d1626003c2638b2b01661d6c1c4814b16522c74067856b0a7e0ae4159855316622c6c2d888f90b96019a059c38b164a00f458984c71656001c58c800d165a015c58a801f004602cc0dd8b2101be15b410a8a8f166203e469c8b2910122c7472483b31f4a05ae0b58b1e81f315b405d80cf1a8a318c1cd819503f102ce0038b1907162c940b88b2101660adc15e82c5163a2c6c5988079040a3c0a059c0b303a203e459840b3800e2c64059831302e22c841c58b250fae001c58c8057162a00f45898055015a00a440887bb163608046418e1b162e391414083ab19622c72059c38b164a001c0598b1882e30e2c592803d1626001c58c8315016702cc59881d10fae02b400387b9163102ce059800716320e2c59280ad0b621ee407cc38b164a001c58c85b10c1600345968057162a007c011800f00f201ec4378b1b164e11a428780d11f3617ac78f40b3800e2c640068b2d00ae2c541c58b25001e033c059807900f62c6c59382bf0a1e2cc42ad85eb0b623c7c43740b3800e2c6401e8b1300aa02b46728cef01662cc415f8d2b163502ce1c58b25015a16c411f406780ae2c541c58b2509f6143c77e8b26800f001c15d8b1b00f202b415a8b1d071200f4589805505822c840dd86ef0ea6033c0068b2d00ae2c541c58b2500ce131c595856d02fa318c59384fb1df9019e06f8a8f000e0ad458e8389007a2c4c1608b2103760aec58d8079019e02ec0068b2d00ae2c5405680f5001e1d0c0ae8e331a9615b40ca8552800f00345968057162a0434085803d162602b407a801f004600a40078a7b0296001c0338b310b6e) (ReplayFast.packedGroup 6 0x169c054814700262cbc59287ff0c76041c74e8b30800b037c54780051045008600080df151e03d4589800d163e0ec400180d300a6001c53d8cc700161e0405481b5047234ac58a81ff1636394464181a7051e1aaa005c07900ee002c58d8b151dba08e2006c001001a0ec458f400d80222c7400080f51626000c05d80df151e003c004800d037a2cb471880210daa1b7c663875d006e2c944048d2d166100de00180f5162638c40de8b2d036a2c5405e80b7016a037c5478007006e2c8c28c863b165d00de02883c1005e07fc11d85a70aa9008600180d301be01b4547400d8006034c06f8a8f00a61e0436a806c801303d4589800301a6037c547807900ee02ac58d8b151dba1c4a000c003001a000c06980df151e014c07a8b13164206ec0008ce519de1e0436a800916320c541ed4009801203d45898b210376037c54780530006034c00087810daa00845918037006200d458b8207000602ec05b80b501be2a3c003824f0b4e00bc7ee83c1164e1ec4592403781ea2c4c59081bb01be2a3c029800301a600043c086d500c9008600180df151e018c718400180062c8471880df151e00040698b2f0c7601a436e8725075900265908021163200dc01e8b23000e01e458d820b00f62c9c00180b7201e2c5c03b8b150012000418980f5162606ec06980bd01be2a3c02c8e3300ca1b543788d69164a3584596856d02f9019606f8a8f00c3000c069806880b3052465e8064807b000c006803700f22c6c0018e310006034c01e86dd0e4a2cbc31d82cd050230fa01ec0df00c62a3a01bc0f5162606ec00180d301be2a3c02987810daa00f401b8063164500f67188002806f03d458981bb01be2a3c00180d3016e02d40038a7b163e0c6c1928037162e00d46834037840e20d2010c31301ea2c4c59081bb0006034c05e80df151e38c40778b1d00422c8c6b48b2500b200040058da91b8d008601b80631a0e1b540058cc70471004e00180d302b100460778002801b03bc58e400380062c94053800d08da0084596400d80062c9406f8a8f014e003458981bb1642019c00781b5162a01fc03081bd165a319c0448b30801b00f4594806700062c94006801316320a8406f8a8f000e003c0ad8313015a1b546638239047e00142d38e030aaa2c9c0088b22815b00f45948003164a037c547806307f9029e0338003164a00340098b190542037c5478389014e2c8c01b8d070fe601ec29d40a780062c941e08003164a101401e8b2900ce000c592800d00262c641c4846f08ce2cc4593863900f610242d380af0ffa2c82031c037104500f60338003164a0184006801316320a8406f8a8f0712014c0078461007a2cbc00a80d1057e2c6c03c80a719ca204436c85a71b92018a053c03d00062c940308461001e2cbc00a80d1058a02b201ec003164a02cc0538b271662000c5928461001e018406380ad1c562c6c0098b19040a019c00682a1000e1c2c3868715199e1d3439b82790c2218cc247842b083213ec0c4803c818f029c593807b00062c94230806700c200340098b1905420e2400780c7102202bc2da40c780062c94059c5a720a102be033800d00262c6415080df151e0e240298007001e1eec3dc800506260c546568153162502b65908461001e06fc5968d7918ae15bc3968558814f000c3fa406780062c940338b3108ae1fba033c067014e2cb2033c00d00262c64150838901be2a3c07a80ad00ce2c840018b2500c2003c227845d08aa2ca45988b27058a3352056c44900062c94030800f0e7a2cc40568b2d089e11545948b2719aa380c3118d4c815b1cf459880a7815e000c592800d07121fc47234003800e003c05380af000605b40aa40a98626001c007815d0286215a02bc15d000e003c0a28056814f004c58c87d701be2a3c00682a10712031a035c16f02a9000e0358b29001a004c58c82a101be2a3c1c4800f16262c7c05385a701522cc423280c70f6211645938b2d0ade02b40018d0d1641000e18a90550e22331c63786d51d1a000c6e340ad80d62ca42b784c718ca05f45958507030206c46a540a981be2a3c006801316320a841c48ef8814f2c4c006801316320a8406f8a8f0712014c0538b310b62116c087886f0f761ee43c08005028e3b42053c06b165200340098b190542037c547800f165e11942d6886f0f621ea45938b2d0ade029c58d870b198e1b546e48b23086e1232053c86d20ad01ae006801316320a8406f8a8f071211343eb80c680b3014c3c08ce51a0e1ba436a8cef000a01b40a382388027004c15d8b1b05862cc40068389165e18dc3f08cd7162d004e02f800f00262ca466a8b2700d60164592406b80262ca402f800f08c201aa02cc0131652017c0078059165a118c035c80301a101660098b2900be2cbc00680df151e003c00a80d108ca2cc42d482a50f6200860108b1e8027017c00682c701be2a3c0078b2f002a034400980f9164a1d2c598805908e211ac1278b2d164e0c4c0548833099216f480580030e921b7c411401381be2a3c597800d0712001c007806b164a16fc236846716622cb4593824b048a056c00980a680d700343a5862b166100863a08013837a2c4a006cb1d001a2cba008c4730da60ef441186d50e72105a006c105001a005400785ab0b5a2cc459282b91a1d003606f8a8f001a017402f80611626))))) (q (q (q (ReplayFast.packedGroup 6 0x141e26d824c80ef026403b44fb84420992275d00316dd13a6099905909c7199418544dd909a0dbc41c44d98c0637aa26ac5230aed131e2bd85cf0b2911e60278f7a86b30d6440081e108f206e61b981b889870dcc4b244a58bda17cc15f8e6289470b9c0f58fb6891b244423dc381129d11e61a7812d1002253c0f0847787022442234c34f10010c7629584c0803f00ac00f835f063a369a233c07f1e0d118635f83a888bf142c23483ce88bb148c2604457985e12fa22ac4a5094600ba0e3c1c70aed114e2fe858d04fa17ba1a0c3411b9e36f2228c0811ded113e0e58dbe81ab035477c444b8a6a14cc515444399023ddc6f3408d92d6023427089628883162c21385f4887731ac2e644378d5217ca08cc0651156046445e434b8cc2178428b416b82d624541b988fa80030d2c000442b8cc217d220dc6c117421b0a079c0f3092110667b08a3f09ba237a046c08d12e105b673f8399067a05b220bc665093e12847ca8dda880f3d8451443a781c23bc41d384bc880b197c33185c48007108c0014401a0c619846f64213842627621ffc6291b890ff600b904887f7089416f83159ee60fd418a829a87f307140a24307860e1ca449a811313490f960038bf487b70f6c48481150226268a1edc8e7115a046445f43d99e66266a1dfc4830c910ef61c38f0e876b158c49b43b18baa27441d7c3751245058e0b18516875b0e3c65443a5874a260c1ba8902874b0dfc1b88912873f19b46ad439d92de29c208ec11d025600ba100c585040108de0788236850f06fc143439b8cfa1ac21c9c0d7208d0e462ff8fc28717146c79d43898bee186a166c66105990aee15d872c8507195c141420581e608121a0c44d1b05070e3048eba80d7070c035432f8a361512195c35321090c961a1906c8647161482e42b78066414a0afc2b7198103de0af80f6863f17dc80242a78d260a9a18dc6031fa90b8e28e82e2808f06a402343198bf2366a0e4c5f70c2d01d603a8b34833b07240ce431581ce10ea181c5f71f7d0b863448f0c859b128c7f442c78cfa321215dc7d31f250ace2958f348563006466e42a78ce61a020fcc1f909b10a965108a370a6e28b214ecc3f04d90a3e3a7826c826f04dc09d804f19990a1e1588392850b197436342838cb6198c07c42158af6174426b821484f33e3c2cc425d87ae1384835425b8c060c9a12cc343032d026e0a3809a84af051c5be4253871e3c620ffc1e5073902be7b681ff015d093667c8eca848b153c6d5424188e602ba10ac21518fd08f60e38d02847713ac6ec423984963cba033c06707dd08de232800a842b3c842ca4207858609b2102c4651b6908063148dc50bea17f461f41ff88ca3d14078800a820b0d5408241f983f2137c2728a1083f3234c26b88d483db138c7c18a1483a314a425d41c186e224fa0ddc2c1049d06e61ba88f2836713a4351406d873201b20cbc16d0d8506561b88952832317e42d2408d811a25720c6c2f10f45023626a895e807700ec1ec86e30119062600785c48303136c765417d8baa29520b9cf91143505c67028d6c82b73bd4064815b0b8d05b61db8ba10d8105ae1c0837512a5058e0cb819b039a14420aec01b005204e20adc2c11b2905664ca898b07ae26320a9c50902a6045408c88ba82a7238c089899e8143038c050414d8c323a620a5c34f0611052634686c2828b34643614143870a0e3c4fd41298bfa358a08bc3551c1d043e1798e251d69041e30187cc813b08bc5ce404781c6011c04e41058c7a0c2a07cc3cb081103d6495837513b103be2fb85fd05d503b64b78a7681bf17ec69940d3805a09fc15f8eec818f0d4c7d640b78f0a1c9c18185968167186436040b1893e322a057c60305c21922056c61d1b0102ae40d85a081530f5c2ca40a787ca3b92052c2f3068204a4186409b8d36058c37e87b481132f5c5e08369171101ee1108da680ef182414d406d85e6404419e8cf5076d01a61b789ee80cf00ac00e813680cb019408a8117120d01964988113134100260048b4316760a0c59f4063866209641db40618cba199419a4059871e0bc40a384df0631015e26b8f3c807b197c32e813320b20c3c1ea8ff6806f0e0c61b402188463682009c0e7013500463048442801f198c32d8332801b181c1128eb680170b14725400980122ee41438b9e80130a241428b9a800f143472088f714a10016318846b0be5000e2fd8dc48003000400180ef163a0a8c590829f16360a9459882a1163202c407a8b13000a2c9400386d510a20294264823c800f000c0778b1d00020a8458c88211095001600082a316420a7c58d82a516620a8458c88151875000600180b7000220fc7184001800a2c6400080030176003c58f831f1da500160008b1f0762037c547800f000a2c5c100800301a602ec00080070daa331c11c83130016004458e8855163608ec07a8b130012386c11b81b51629002e0028b170402001c36a8cc704722c7c000800301a6037c547805301521e041d8800a800f001458b80df151e00d40304005800602dc06f8a8f000e003471880210daa018c59180050e2a33bc65b8749002601e403d8b1b12662c9a009c0df151e000c07a8b131c62018c59180d300a633947498057165a35c45928d651045001600180f51626003471880210daa00143ab80ef163a0004069823b0472) (q (ReplayFast.packedGroup 6 0x16e435e8bfe879f19741e7845f1b3d0f4600d84a90cb212541f583d0841b378410643d1800e0dcc27c86ab0bfa08344b383d707a22e3a27cc36f13e627e479f89f4895327442df89c883570dcc1b7837106ea256c4f4898b03562462176c37306de0dc41ba895d13d6263448d81ab86b608840d583108037006c3438f890d3e357208bc5c306ba0dbc24c83d70d4e1aa408b85af09a63e1c2b882110a5e06b4785411793ea35742bd811700f60bb44d6868316c90d761eb89cd13aa274c2f084c705da1e243b38ee109a616bc1ae81171ab906be02d868706b6065c6498ff503ca14ba0c3c6a906e60dbc1b8837512ca27cc4ca892306a2088478581af1001006e00d86a70d52061c34685850c520ffc3338c4f02d1061e00d8007030e280c50689c7141627fc5038a09093215ec1b2c67506de0dc41ba89e9131624642938a0509c23c6c71a87ad0222063480989ae830f001c00d81871392285c50c836f13d612a46278a1914360dd448d85270916285423a8b9518320d941b08bc5180617a41cc8c27185a16c45d944a9943a284c1b1c57b0cea286c1ba891b0a4e122c50a8475183e2e5427f83631d7d061e00383eb030e2744209ca45148e001c1b9837106ea25944ca89230a4e122c51c847509c2309419584f8830f0f5c5c7815b146627545288a4b030e19d4493825d0a4e28f20adc15b139a28d4518867504ba0dd45168527123d056e1eb8b8f093216fc0c3815b07a22494293848b147611d460743d18af63af41e8878282b70f5c0ad836f13e9056e75e836f0f0e056c4fc87b31e350f461b183610d922ffc33a8683073226fa0adcfa90a4e245a00dc01b189e13f433486871ece10a41e8866705da056c2098435938e04a42da415ba0c218a40ad8c8c8827173421a89cd0252104a21ac40f093217842f283d7086a292c759857b09a6194c34180c9137910d61eb81290b1216bc26984a91dc2061c3b287870eaa131c21a892503d228ea2f2c1290985178624c89d113aa274c1eb85cf0af6131c5b287890d061d9c4d588cd1dc113f627e89c70bb30dcc4ad85fd06e21aac337898a89fb006c27e8c4f1061175e4e889d71356273c33c825c89fb006c27e85cd9392164e1b985b70bfa257227ec4fd000e0fac2c983d7171e2f0c1b285be8b2708342fe859289fb178c27e89c90b6f0dc46f5898c89fb001c1f584fd0b27274435583698cde09861b889948037006c13081290b6e04a42c98369041a0ab42e1c3d70b86172e4ea837312d1170e2c485af09a63b843b28787098e17064e9837312cd16be3438c8e8b130d741b5c37306de255a1aec94f06f22712155c05b0d0e0d740f58c9284c3006c13085b704c20da41f582ab0b250da62c286290be90aae003820d055a1ab424c83d7178616e45c78c0b082216fc1b4836b17fe1af42fa8c170af2162c1558b651afa30242d78589208516fe1eb89d70b7b274c10a89ca84c317f42f986570d5505de07389d08037006c0bb8669191a177c3554177803605dc13085b7938e16d61b9895a84c3006c0bb82610b272734209c37312c10986130868d1d8109861f58007041a0984156c9c906e62572130cc3f0d5a0f5c5ff8c0b0b722ec42088413055a3b6c2ef8c171af230242d882610b133d3430a436793aa294452583670cea15ec5b2420d898627420bbc5fd07fe001c1068177138d08362fe83ff000e0fac10685fd0b1205dc4e4458d86de27aa2c4c5fd09fb0f5c76d420d800e27440bbc6ab14fe0d8454140e786de27ca00dc01b0cd21a1c09490448037006c15e859301ce09fc10684fd02ee15ba27ec5890d4a0ffa0bbc2bd04fe163410683eb000e13f42f686a51cc61aec2dc817706ea272227ec6bd0f8229fc54484fd1519039e073859386ea271a073c5fd07d6378432b85ed0c5218b40038a89150e10c42168a7d1516039c247456f86ea27320bbc3d706ea274200dc2bd07d615bc35285fd1cc609fc338868f0d1a1a1c35d801b005200b40bb8409000e164c2da891f1236248c48c83d70b7116d67b88111024a16d44ad837d131516d62da89cd06e226422dac00707d616d42dc8f8d09320f5c2db45b9982a302c27e8b8e8b6f289452384d71c6916d64cd898d132e05644ca8215131d164e0fc84f518522dfc6108b97183a132427e8a208adf358c1f586ab0cae17b435e8629000e2a2453f8a8d150e13f45178f51142515ae7598eff16d1157e50e8f9d148d115602d845519ce00ba21aca4b086a28222abc05b1aa5155602d8f9e8aa7147c67844198b16406a203c419080d15162fb90068a77146c2a384d30aee39cc287c9cb09ae272227dc039129d13ae3148e8683fb18040fe41d187ba07421a0c4c90681137602d812f1f750abe42e815480bf16142fe85f5187e3ce202dc4dd00b6205c1a884fb055d01762e78b3c80b7137429d81e909ba016c16d805d069a25d43fd405d8a1e1f5402d84dd0766143c434887509ce017402f8331105613dc02f805d09d50abe3fd83731071035615780d4845f08bc3038fc08a1f143c29d405b80b6205a29fc5fb0a4a37aa02dc4dd00be016c1a6826c8a771fac1ba88388a17142c18745398266376c33290588a3304cc6ed86650979143e0f084dc89f7137402f805b05b613ea286c51d1bed142e33284be864f181c193409b89be026a284c1330639) (ReplayFast.packedGroup 6 0x151c4e78fdb139619dc24940e18a3e272441d867901c226041be894f0c120dfc355891101320aac79389ce8557016c32a86590a8e0cbc0f8904c81c3272407084971395069e08589d713aa06ac4e489d100360fac4e383d7034e39fc2a3848b139e3f6c278829988ea30320d3c9d713a2175c4d586790a7606664c4890e821735744e2801b0216070c0cc410b9392006c4e3810b06f201ec4a7410b93a20f5c4eb81ab0bae151c5a084eb13a5006e00d86870d3e042a0d1c20d1221045e34383f91e09025e0f08a568037045c00d80970346069c0dc42978cbe198c17a80b319060c7a0d3c01b012e045c0d186011d6207020d1c94f08ee18047588214822f006c0d3801b012e01cc08b81a284f70dd449441c786e2266a08bc11703a5068e00d8097139a275c0d181c71fb5068e13d89cf00e6068c488427b80e6244430085251bd6083212cc40f039101ce02d803905be01cc14b86570caa180430c80b3071209ec3228cf30d7d080604c8e830362103c282411789b218643008117087219020e5c3771329071e02d8e690a4a120c30084d31e4a071c2a582d503f23fcc32240978036025c0d3411586ea249a04bc0970036045410081cb03830dcc0e041cb803604540e58097040209640f081b884b30d4462c81b903d213ca10ac37d130108064a784770a5a406204bc1cb022a19a400d80390402025c0e9c3711e6d025e00d811503960d4462c81d306a219a401c86090442200478580971b110806334803912220804106c37f1301080633486091dc6273c4e6803912220d4462c84d30347272c299876303461dec71e41d382f220020e5c1150cd2006c0e5836f06d60dd401c8916839719a44e281a106f213ea08ac01b022a069e4e4812986e60dc41ba895d131a04a448d41158036069c08a41af80b60e6412c41a7834e06f44eb41a78356069c1b9837106ea17544b483d90252158a0d5c9d10baa275208ac10b003606ac08a81af037b0dcc1b8837512d6266c0948928835f006c08581ab022a0dcc1b88375035e25844c88129123d06be1ba837106e6006c24c81af127e2404304809903d23ca44c941af835e01b6347806c835f19bc24c83750bf63ac4771890d124219e427086950f5a1dc40c6857b124a0ffc28084ea822b27544eb89cd093203844c0837d06fe253c488860901323ca40f489ce81c320ec07089ab0cf219bc2fd8eb11dc624447ed89cf1c6a1a5408881150f5a231424987851be614c410884eb0f16274a0d5c01b13a2069e1b9837106ea25944ca8923025319bc01c410b803604a4085419d8c12026414c412986d61824094410b80362714085860903330de44a7418786de05320adc9bd0baa26fa0a6c9f70baa27e2094c36f06ea35747588916821727146ae8eb10341031615e820f079e411200dc10b018a006a086cd9908320c7a085c01b0216280c4e389ff021a27a4094861f1eda16d2094ca0d141219d4503857b093205344d7818d0f5a280426b8e84821b0dbc4e3410b8036042c2fb86191be1042e085858d064604341eb812913f227d410a89ec82530dbc085411780b617dc30c86410a8a365c3c785ed1b1a196c059410d81ce042e00d89d1139227344eb83d7021627240a6850f193e26aa085c9c907ae27344e4850f1dc235743b3866f0f6a3a1461889d313561a342c281c905e60f3c33340e180b61a3c0b640a986e60dc44b4805f133101a64b5805f84420b6c1a6831118e609ba00dc06901c2045c03480e100360bb42c9401b81c2006c03480a900be0f5c0858a331462131c1b7878913de1d9c2d784d31e7a2882085c05f07ae006c03486870cd2061403f8499025216bc2698ee10ebe1dbc281853111fe3c143168fdf0396042c08681990cce176c1558fa709e504a603480f79f12357202fc0e100d2061c02f40e1803601a4054835d138d02a6343866920c2161407081cd0dae199a034c01b00d218a42c2868d0d7e1b040e980e11fbe1b5c015866720361a942f64069800e01a45018a0d138e282c4ff8a07141212642bd83650bb101a600d84a900d20dd42c981a7123501a600d84a9000e06740c283eb0d5a01a41eb8b7b0356056c0948a31149a03dc054864b04ba28ec2938375124906ae1eb8a33149603dc75e415b833a0f5c5bd83d7150e04a41b986ab0bfa259a094c3d7030a1ab426387870f6603dc7a08a3481ef1e243b387830ede12646e88ee10a0612b420884c5037a03dc37d87790a82394c2ae848b181d01a6254841300bf0da4106401b8036196432e86610cca056c1e7806920c218a41ff820100be0f2c23682e080d3056c03489c7022f06ac21a406982b60d7409482ed003619840ad83cf02521aa42f980810bda18b41ae865d030e01a434f836f13ed01a60d7835d00d20d741b781170b9e27d2094c15b06ba164c0ad835d003612541e883d709f204a422f85c30b5e28c426988f1098d13e61e8815b146604a42e1445f8252170c03443d18036056c1ae865907a10d764e8835d1391056e191815a87a30dcc6f0896486cf262478b436389ae272a191c8310646313c100415b80361254003815b141a271c50589ff140e28242bd83650cb20dcc6f0895a82b7001c00d84a902b6284c50b8a1d1432164c1e7836282b7006c00384a90cc212541f583d10d52104c1eb8b8f079e056c2f68a3306ce))) (q (ReplayFast.packedGroup 6 0x4a4126892103e6063448e43238076006c10d812d035e08361ba890c82530b241918911041a0b244e7821b003604b446284e70252272a191c21b0076006c12d894f06fa260409681ae85930b24191801b0cda00ec2918ec503710c8e164801b0cda00ec2918ec509190b260f4821a842b070410a424d93a209844e8821b0076006c096824d035e0eba126c9d10076006c29184d9098508b61b9896a8437006c01d858904b6051a0f9c03b0036229c0d7c66d0a5604cc355860109ee106a086c9bf09be26ca062c0c50219063634285330936321c3b58771031a30ac0dc857b081e0ffc49241a383a6068a01dc03b06ea0dfc4c0803b06ea0e040d7894e807700ec0f981d3122107ce01d8911037206be02f81ae825b04b41ac413787aa30f2081c103026d06be01d8146834312fc28584a1093e08b410d802e828f06840d789c482632f945a78bf917e22dcc1a08bde819b02f406681f281ef14ac6fe84bd0942011a01dc03b16d203dc1ad803a824f049c098842f085a2d1a098cbd908662d22093cb4b17d210c45ed403b803614ac33686ab0bf600ea06ccfdf18721534361404794c606c201dc01b01ee108c21a81270916067c25384f7080e04c424e849f079e12cc0238323000e10246128c1d182630845aa842d0776036401d41318846006c07b8435024e101c27b81310266122c7a78d6707fa093421c8d5105921a340038c25028e2dfa21cc16d01ed10d621a841b8a5637f425e84c10942127c531841a828f30840238b55085e23445008147135d10d60f084f6884707a407b441d84c2274217ec99b1172137c4c742c98a5619b425e84bb02620bf41f740f79aba3e2400d80f714ca0b246ae43ff8bfa0ffa20dc47907dd085610a894e859303dc00d852b02660e2425e8589065613da085c10b13ad0ae61358d8b04cd06ae0d589d681ef03dc6ae42078572081a058c661016105260e389d681ef05dc00d8133095603dc20d801b02921b0c36280070cbe19c4305803d1bb61e1c3c287b30f3a088434b89f914a20b244b540f7803603dc2558133083714ac1c4856d097903de00d813306be006c295866d0d5612ac0998389097e17f4295866d0d5612ac2fd903f1ace320c07b86bf0cbe196c6ed83670be903de35c82c501ee05120aec15d061d10664ca837f12450d76172835c83031b3c0c044179252135c48e441386fe0e0449f441192020df4479405b80b6115a1fcc05b08a10f4602d84668713016c20b437b80b6106a08ec05b023908de02d8236832f016c0cb40af80b602ba16cc05b05b1027602d809c86f3016c777410f80b6043a056c05b01590dae02d8cd486d3016c41a436780b6403a005c05b00150d9602d8dde86bb016c69b432f80b6407a176c05b1c25046e02d811a83cf016c0f341d580b60752170c05b1f790b5602d8fdc857b016c7e642bb80b63ee2159c05b10c90aae02d84848533016c7da425d80b63792126c05b0565091602d8e0083ff016c5c541d980b607620dec05b18cd056602d8c4481a3016c068402f80b600ba09ec05b185d04a6299824c822f2944506855f053228fa070c67709ae1eba054c13d122e0e044ab407393f20dec494401b80e61a1c34f801b00e615ac2a380c9022d01ce00d80a90252147c3008deb01c2074c00d81290a3e02a430080731bd6070407041298152038400d8159025214841b985b70c0625720acc1bd02b202a407081b90c323db20dec01b0152056402d85211b2e381432a824503fe02ca0acc0e102b206be1b78375122d05660ac836b01c1015e4b5895b00ae257a0acc01b01c202a40d780e70a42180c26c86ab07d629642788159150906be05480e1003606bc775836a835f016c40385470caa189a0acc3d71e9605620d3c66f1c0903ce2fd84230a3e3d7464040a981e6328c054412986ea246a07bc05b019a0762079c0f70153038405480f30379042e1b789f881e702a4070801b01e60dcc1b8896903862662079c0a9034e038400d825d021603cc2988a59025105b634781ae8253016c1b9837102520aac15d868f057a19dc433816d131d0af62ea8492857741042ea86950f5a1ed46fd877f07aa15842398c8081e7296473f837306e204a407986791292070c4be40f386e60dc415585d50d2a0aec0e981c10c1203ca15dc66f0aa50aae4b181c3132503ce04c851f0f5a37743c28dfb092a193c1ea85110b2e111c20e821101e60a6a12ec05b003602a428f8547100e042c0f8825d08fa413432e8de684bb151c784410b803602a4070836b03863572054c0e1003602a41ba891b0a42164a054c3eb04ba122c0548a0d14a2157c51f847509e2296460640a984ba042c0d380e1003602a452c837306e20dd40a6895b1316246433785211bc1097608580e10152042c0d380e106e60dc41ba825d12d6017c4cd425d84ba135c0f4891c84bb05340f48918829b17541b3410b81c216340d380e104ba0dbc4f489f91f52053408589f084bb006c070851b06d6378c6ae41a781c20984070836f13e6017c26140e181c2328c07b80e1803603840d386011d7626041be894f00e60dfc48841a78036274407089d7139220ec4e381a7139e3f6c08585d113a617dc15d41a793920f5c4eb85471d1216f2085c3d704ba192c32688f10b2903864eb89d1003627540d5810b034e03844d58e7f0a62) (q (ReplayFast.packedGroup 6 0x3812018c0f30062025c001803101e603d407b806903c2327400d80b700ae148404d40578efa1eac61987ad00ae01641d680c480b3235c02c8a2280af1d8426c8deb0c020dcc02b895c80d3000c01880f301ea03dc33c89cf139201a478e40f78cf2006c4ec8f8514821a643da83730efe25b4120856681eb03cc00d89c10ce626dc4d88f1d0a6e26ca079c1e9006103161b8898e81370a9429a853d144500f625583888063006c0598031013600f41b789f11e6227b201ec03d0005026e001801b016600c401e89cf1e62272a01ecd5d0a4e069a018c01b13b20dbc4fd40038062275c13d80030062275c1b7837306e227e44b5803d133502361c484bc807b04cc08340318062068c00d803101ea051c0468679000604b401e81b906ea0bc41c789230ac61f1c3d5872b0bfa0c5c11a834d04420b6c8168f0a807b00c40d5808d0006051c09688c512220e044a7803d020d01a629b89ca807b044404d89ca806300c410a80030a5619b46f04031800614ac0468679026601a4062803d06de0dcc01884d30a320c7420d80f704220f5404c8c3d12d100c6099803113ee041c4b44031871e0bc4255813305fe17546d68c350f7e1eb430785310f0a1cbc079810d093a3bcc1719059030a0f0c1ea836d0b3209e4101827705761c6c0188708821b27bc083896081e714f40794107869a2002079c52b1bc6257a01ec003011a01a406281330cf2006c4ea81ab020e134c6d680f30f5a27343c2849d007a41641ea8ebd0b3216544e982110af21944188810d069a02ca086cdad0f561cac33c8c350f7e0c5c3058531046a10ec1714107826614ac28c831d042204da079c01b1b5a1eac3b480f3016604b446282c7139503ce7d587be818b27440bb812d016f236402c8a2480d3000c25581330a56023433c801b13b22924529836f06e627ec4b681a107aa01a461e408d800626ac0c3836f06e60dc44d6894912fa04b4461810d105a14ac09981a107aa006c4e089b902b636b43d687850b3201a61088dd4800701a40a480690036357404681d306e226744c68995133225f433983d9071e03140cc8253186a02dc4c589970c16000c4c840c583d23a2a05bc7bf0a6a07a44c9408d80d2085400d89d1139226ac4c089d9035619fc1bf82ef0f8e24443d687ab011a27341b181991bf6271c1ea817c811b1dc424c86c9060216441ea83d7016e06bc4e3406980d206340348115003601a407a8187018a02341ba83731236248c0a1867f0332246428f820c811b27444e489d51222143c0a68381138e070c4a74069811a275c1b7837300d227e2046c08d0356041c1b9805f1f462592046c0c501e60dbc1b981c11e8607a452b832b011907061b98521038236b43d6872f0402084c43189b114362574178838f04a630d43df81f31431084e339819906e61484106c66f1bd6154c2fe895a840336b43d6872f0a4221ac52289b912ca0bc41c78253186a1efc52181f38c1614c4648845312ee09c422a836d012a04bc79141c1803629245298a1f12da05340e18a0e81e7006c4e889c906c626ac33c89d91b5a06643d687b5138e37ec3bf83d5038207a44e78c81088603cc330846501bd07062c4817d81323612062c17d031a05f4062811583560ec408a40c582fa031428783750285031600d817d01ea061c33c80c5071e06e41ba87bf1236248c81d81991232149462d40c582fa061c33c86950f5a1d8406289c9122227341c0838d0fce253c462811108d1061e10689aa82fb03140c38007035605f40e0834d071e0c941008a1d146a12641b9896b03e6200444787c284030e3c17883730cfe0d3434c8c370f56182c619872b04260c5c2ea823512d210147074187818a006c0c38a55137e275c51a838f06e625ac0f987c3064a08020f9c86103e628fa100ca1d0932291c3b087711bf61f9c1ea855f035f04441004187818a006c0d787ad0f5630cc10982c9030e093419184e51fa6287a191c323071e3f6c0f788c4849b26c47e784e503de230a0c3c771030e09341c7837306c2287c51b896d1ba237ec4c4840f07aa3a0c50742c9818a0b24192c1e914b10c8e47081e31f090b26062801b035e1eac61982130f5a061c164824c840314b410042c986e60b2450989611bf60b6c11080771ea10b261648a1f10c207a450a42c9869a1d844c487e70222200410d895a849b27244c489c7043717ec75841878ee21d844d889ab136a061c6fd837309321f9c29683d5129204441004213803629244e889b9145e0e3c1b9886112ca28e40f9c5fd0a4e37aa0e0c15b137105f600d8a4902fa294a0d7c6970f8e270a0c3c9b1137a05344d740c5818a051a0a1c41712350316062801b01660e840fc84f5180a041e0d5818702ed02ce05981071359031600d835303c6296427883a1018a2f4c083c0b302862712062c9c1137e26b44d589b5136614f41de40b384260e14682401b80361a1c34f821a807718642fb80c50165006e08389d7045a041c4eb803b0036096c13d418d84f6275a094c4130821041e094818d020e0dd423d41078076006c083856e831b00ec094801b031a0854083825b123d063609482c9043600ec00d812d035e244448f8107037104a610d8129031a0c9403681c0831b04a40c681c1031a00ec094801b04b6074a0c6c2c902520c8c1ba803b0436006c164812d035e) (ReplayFast.packedGroup 6 0x3d620a6c9990ba6265a055c229015500be250802e81f708ec7a74069803e0504034814d01f6054400f4069803e01a40a7814d829a0dc42e982ff003e274c0a8c00d0429053600f857f20ce01a40a640fb8ba6007c4cb8e4f01f5053e0a08998829b0df44a84147805e0d9c1e284a4805f08ac10c802e815700542d080ab0b02160c052409d814a0272079c523196501a600f81210bfe0fec00f85ff00d204840a380f311de005417390311f2e08dc1fa41478cd6364a0a0c2291b4d03ce7388015067e0bcc1148c4d0b3e0c342c080a507d901a600f812101e601a40fb810b8bfe0b9c818864908ca0ce2079c01f00d203cc090810b11de04de2bf906682170054179832e81e717fc25140e78962199a034c01f024217fc03480e701e607dc2ff8e71002a0d0c1739031015e0fd42bf8b9881e70f8c704906281cf3ae4034c01f01ce089403483e707be00540908299065e23bc2ff82e7206219240a3814081cf0e4400f4069803e17fc00a905b0b3a198c32d8e0706920d94079814f048e094419a81c50c92121c23f80d0803f01a400f89f301ce01ec71c40e780d23e2a070c37713e9031603d80a8816f3a04054401f803e174407d8069818a007c00a813702160e0c1cc8395072e0d0c17380af03d201a40f880a101a2120407386490c8e1aa4305817108d615dc6dd851509a60854809811101c212dc05b8127140d02de2e880b681c3007c153814d0f261acc3e187c50ec203844ee8375125903863f380e114bd053615385d1029a24ec1ba89e6829b1acc3e187c50ec205344ef837312e505363f380e114c104de0628015026e042c17382371a9d051e1ca81db002a11940f580d082830b9c1a283b6826f031400f8f6d1d32042c1ca83971be20b9c354864701e211cc1b58137202604440d285bb028207d4099814711b228e45248a170aca28ba0a3c5d10b81050606281372026007c7b68125021b06e408689d0826f03147b68214821b1744492837513a5042e1a18f450189041e10785f081fb127428e816301fe145a07bc0b1066d03d605c8f7881cf1a9432440b185e60c840aa80fd0615029609a80e6806f1fb425e401f818a1a4c07a814101ee00dc052898705fa031407a814101ee00dc052898f1d961eac4ce814d003e092c34880b1080a17142e38147099a198463584810c821aa43018511128102c63058c37070e2602052c24b0d2204da01bc0f7018a03d40a0801f014a263c01b84d309ae02c44c64037818a03d40a0801f006e0d241258691080a171c0a38337090211b40b7907e806f031407a80f7014a267401b810c81ef031407a8141003e0ddc4f680f709be134c7a180b1119503de062814106ee03d44fd801f049603dc0a6810b020e182c0668146820f1df43d58769186627b43398691186e3d6c1c189ef020e146c288851318d63f8433d414d849614c476f860b0b8e11b40a3410b8efa1eac4f68691021610142e285c7099a19846358a6b13dd042e06280150c42188c0ec40f7818a05041bb89ed01ea27ec00f824b0692042c4f7851b059a03dc2e3814718d611b428840f78c46188408683490496005428d82cd029a152407b81bc829b3cac28940b18692092c34880f3002a02c20a3c24b0d223ffa0a1ccb9131905061a182e7209e183483e834305ce1834827804304961a4400a80f3021a076c0378379072a409406840f584961a4430f8e890b8a171c2c38d6e803f092c3488f2d01ea007c0a0813785e60cfc09b41419ec2263c0a08992803f267400f81f681eb3cb41258349014a26744c780f5132500de305803682831df43d58769186619cc798839b0a6e0e0c30584050b8e0fdc838814109a104de19983371f8a073c67d8fa0821b0d241258691002a34bc5668331080a11bc0a8862301a203de16c806f0c1902961a4824b0d2203cc00a80a4818b1a4c00380c50d260dd40d540a58cde0bcc052837901ed042e24d8691021614f4331810c816302c43128e0b02560de464583c11929031606285d50d2604dc1da801f07b104de3498371035504561bb89f6821b19cc3488c950b8a0fdc30584cb0eda3aaa073c123005d031608689e301ce0312086c0e70761042e29e849b06660cdc1c181410d69041e34884950cc2199464a833b07ee050426740f385f63fba073c693000e039c0f4801f1f15039e073810714ea174c539801f134e0dc44f040e781ce03cc083835f026629740888e8111da0434534401f8d223a041798015003e0cfc1258db681e7039c07989a881cf041c0858e810ba600541af801f022204cc0738a5b14ce174c475810d830239d2073c33f05e61a441258333066e039c1cb815482171a4c13081aa81eb1a4479880f50c160e0c0c440e78d26039a083c1071245039e07381aa820f0ec41ba89e281ef32541e58c8a814b089c05240f58a6e136c76f40f386e2278a062c375126d02de492838112cd025e492837f132d000e02b89d704f6000c02b8a47137e275c00d8a55012e28fc0e380b7143a14ac0d340b785e20e3c05b8a350a42136411640b78cfe218429a84990f861e443b8857b16b20964526409783d2017e02b810a80b30b9c6f886470c020ce202bc05f00ae0dd402c405f8062015c02f891080d318041df405f86e623cc02f81d280b30dfc4c0838100be253a02bc1470063000c018852b0cda)))) (q (q (ReplayFast.packedGroup 6 0x8441148227042e088408081390036052c0b081ab0146080c08a8347076e06ec02e81271abe03540f58af515e62bc47738a9883d72c2c55084331621017600d805c822b00c40488229069a058408a41ab82c2052c1148221069a00c411382170272006c29f8c8103da06662a8820c82c30d340188217009e084c27a414b8062052c1a68229044e088404881990146122c0f8848f18ae119408a804f069a0edc1148031042e088400d8091020201341a38c8f037619741c5820301aa2b545798afd15f216c410e40d5835607ac0b08b6d166603545ba41eb969a2f8406a8bf683572ea40b08b66833314fc0f5414b8aea13ca09cc3eb07e20f0c2fd8eed0b1608242f9410198d6391c14185f503560eda048c04f069a024413740dd8bfa3c2a048c0311dea16140808199044205aa027c34d00620b5c06e90110122013c0c88139049e09aa09ccef50005037606e814b01ff08a400140dd8296221c1288291044e08a416b82e5069a00c4026866f1dea325c3518b691efa197432f853f06160fac09c802b01fe10241d985711a9607742ba8b630d56144c068822d024e177406e822515f1037622480dc845b26bc50789c7043e27f206ec22517f22fbc5fd8bab01ba150a112c21d043e089411685ab0b5a2f9a116cba70b522eba112cbf117be10cc5a7405d941e282c504805d140d087e5078a030a7a280210eca4f144e14f4518414b84a208a4173834d00620d1c07b84f5022b07e41f2403180620d341378115006240440a582f505ee0b6c7f282190306000a10cc19105aa35da109c3471dea0802107ce470be905ae084816a800b00142f7420d81362fca104c2bf04fd07f60f38c51000a162c63641e78bde17c4041855683b731cc188418386a240820bcc573199501661a7825f02ea07bc1db806f19320c2c0ed88870cbe016432382c503ce0ea202cc23700b2033c23184608063060c1a783051c1e07bc0bc86a314b207f4018816a83070d3c185865f06ae076c0f784f1030502be3db80ae830732640c1417b869e05ea080c33d0201060e7fe818283fb0d345fa4159891607f40ac404d83260bcc0264167a0260bcc3488167066d03de179869106660e5c179869101ed040633781008137026c152844b1481080e45383811161080613681bb076d04d669f8071026a0c42053c3dd014d07f605a80c309210696052830a8203404c0d28691020107ce0678ce8809b0c24185804d18b907ae63a8d46809f013c18841d386a21a8a0e3c42d08662d4a034c069097905660ad81590311029e053830a823314ac0464011888e0b5400840658232019447241bd900a181c2cf86630379070e0188bf483830ad412741bd9efe0b820a3c229028d02764028607127a08742d283e90139029e33280a68313056c12e41478312051a0b1c65f02c5051e255814682fb12ac0be41b9890607f20d8c6a90695056e2c0815a835f17fc5cc41ab8412320a087c66f021d069617987c8834318146cd40ab857a02aa0ccc34d0afa08a47c08def009f013c6c440578d26163c02b41939aa23fec0ab418d80f6017a0c4c4ab0565061e0c384d709ca23220c3c8c709be276a049c609012625fa0c2c3d30cba17220b1c66502c640aa0c0c1f909ea2fd20b8c227009e0c42046c4ab0119029e17a80a5014e0aea08dc3530576046a0aec34d0cca128424f8554829b0b6c137411b823600a42aa4147826614e482c8231030905160d88fa507a104561138e5682230134260410d807e09a2070c26f04da3ba416083b6811b04cc04640978156089c10b809681570c24188812f0575025e26e82bb0615024617a815c80631a4c00a80ab012200c400381810cf2025c303821d045e419c62683530cc616041ea81711bea0444052814509ca3c4204bc0ab0062025c2e985ca812f259c1b981868063025c048801f0d2600540708030812f024408680ab012e08a43ec866318f602a2086c0910156025c08640e18bfe08a417087d90cc63dfa04bc01f0c061dcc11082df185a0a6c134826706a6329a04ac34d0151024600f8693012a000c10a8327015602440c4837f02990256055801f0d2608540488003029a08941bf8189012a0b6c04b85d30229025e05580e0812b181c04a4091842a025c048801f0d26149c65980568123051c659852d0c06024204bc2150c0602ac04b85d105be063420c409580ee025414d409185be08940488fb6831b089418a4189924a174c493418793aa174c4e94181803e26ec2e989bc828b28642e98a1a815702ac00681468157051400f8693000602ac10a8229030102ae05580a8830b087c09e4181802a0acc7ba40ab828a007c3498003015608520bec52b02662edc28c84bd094205620bbc6091b61058e2a3844f0d85031e11480c6815700540558def18f60f8417a80a4828b051c00682ad0b1208540a38229028a08540a38f7507aa07a400f834d1f5a0c447b58111095e1d9c3da816306e630c44a44163939e26ac62188c4828b06e424640d981b2064c2a38144828f007c084c69300ad039e05d82491f4101a6335859b01cd007e034868f003e19ac00a857f0bf238fc18c90671ce2051c17d86670212058c7e841478bf215fc335814682e3236c46e400f801e0aba04ac09510f105be05e82ea82c70e642c4415b87be421a0a8c62d0851053e2be8ea50782) (q (ReplayFast.packedGroup 6 0xc22013c02b01fa078c07e80090cc6021404b802b0a4e0074020807d084e0884048822905ea026c08b8027009a110462f8e450539010607e80090cc6021404b801d05ea010203ec3050442014617b804701223dc404f80b91871010607582b901a60102013c00900060142004c0091bae0232004c02b01fa078c17b82f50cca00ac13980fd0a4e000c0ab8027012e02fc06184ab1ebe3fc4182855b2106002406080b50316021c71782eb04cd002600a80c3018202d4041807d002e02041d081691b0e021c73280ef07e600240878751116e15d46024027804e0c44114808c804f0074013802b01fa0c140548403057209240ec40a9831e03f401581690586009c31581d880a302f40208114805703f4001802b012e020400b802300a2047c35481e68057014477680ab00560f341e08f81011b000c139805e805700740158027005a014407e80030b1603b42f6808d0d5217f413f80bb0196033c04f80a90ab21152076c0510b1603b478080ab81fa046c0918221065602aa091c0030b11046e016800301d60466110858881db0f0c08c405181fa014407680030236025c08f8081018211bc3548d870392103208fc4151ec5046e028811b08de09cc205411b80a20f0408cc0f7020b08a40c840ed81060f2404b4011805a00ac1e380e704420044102807680a303f410d805081533fac02340518152408c08280fd00a203b470881250cca198c27683eb07a60bb404084371ebd0146054902301fa046402883ea823313a47be40bd817602f431841178cca198c08c40a981fa045c054411987a6021404b40a9800603f427b811914ae02a208ac2070c6205bc147410581fa045408d81250209046e07e8115022f031c07b411581fa020c04b8115078613a400181ed01530e84054411581fa020c04b83c309d213ca087c3a100121d445bc8c0318022ffc603834116a103f60528e0f0cc6419c0528e0f0cbe325c07b40e581ca0a5207bc00300bd03b61138e5481d709bc0e0826a81cf17ec6d082090bd9035600181f681a702ec12740ab8082329c075804281230aec0698090815302cc5e940a78bee0c0c2f640a5800602a204dc40b1fb20452048c66301220aea002c27f000901662a88058812310846d0408d8b1617d202ccbf312de03b41ce853314d9010669f807100820c42021c5fd0535002e83e81da8007002c0f4800b008607841a8800309e6014606a84e88087000c00581e909e204b427b400383a6010c0058059011a14b41a681e900060f7c13a80aa8007002c02c808d069a026c0f081e9080e0244028804307e2009c01583c50006043c1f2409b895604cc0534091801602342968043069a07a4188811f012209d40c4408d80b2002c026822900b2002c026817d18fa07840fc80432022055c1a681e903860176245805c809b013404683ea80b301640a08059001614240f081f900860d340f48dff032613bc055802b02b605640e1805d80ba237a037c6051d61017651489bf009e095a02cc00b0436002c0f4800b0a1207840fc804300b2042400f833d17e901662458116809f29445068475147d0136295852d07d5010e0d3800b0a4e14b43548a6e80170d34005812d008603a409a4043801604b402185f7073e0b9c7068c7506721922021c043009a404471f8002809b01640058229042e013c44383fd202614fc2fd804c809f002c02c821700da01741368171025a013c1e0806f0402039c4188cab076d01be015866f05e6026c1b4406d82e2020c1e1804e80bb08a4021800305ae094410b822900b205c4021800b025a404c03680f7024612dc0038e4501fa07f42fd83fd0aae17d43188e1908ca135402e405980860c64048800b0422089c10b806f00b208041368235063201b4052901302460bcc337815d0aae199c04dc32d076d0166037831900b2010c306816a80df0c64021800300de002c10b82270106013c21282e504a20b5c0689013072e0594198406f85ca0b5c1288217044e0164021800b00de221c0ae804f0b160f4c04d8fe50229026e2c583d3025a100c068809b0d5212ec0ee84f681373f942f9406f825a404c03680f71c8a05941798337050a196c042811507a6013a02cc2210299010e005812d0cde060c0d98c97113a0d1c5b480d500b21aac11382170cba196c44b81930086084c027812304a201bc2f1842718d2026c0cd83b317aa2dc45df8b871b5e2eaa037c06f07a50456635820e80b3325c02c86a28203405421440d5992e1a8c32f84b706150296435887310f616cc43840a392f225ea048d011000501be63a840a80bb006c203809b0aa230a202cc65f096a0c2a027c2bb0349013625c83dd1cda0292021c4e3097d00c6294844480170d3401881db006241f401882210d9a085c114825504be010c0bd81ef00b213c452c801b0016122c1f5804d010631ac08d83b9084e026c2a88bcb184630445da8c29183618ec2d6844d02e62062026c1ef091605ec0268007179a2d546128c13038e0a2c4ad404d80de0d340b38887009a046a005c05904be0d340f7806f0442085c1148043009e017421f83f1076e009c2c581750016404c0f9405d8106108408d404f8922030c2328eed023501362c2818508060edc005cc83001617d2018c66f0062013c02685f720de07140bc8648809b013c1a6826f0122013c1a68031009a) (ReplayFast.packedGroup 6 0xa24098400f8486003401483b303d20d1c1a1800f006a02bc01481e9025100d61f281f904de148c020822302ee012a007c00d1a420cb4194802903d20d1c1a185710ada41e407c8e05000e2fe45b98be509920e92006c029068607740068691049608e40ef8154801b00a40ee81f106860034038801902aa018a006c02903ba003c1a18dd303d207c41a38cf705ce0f9400381f917ae00e41ae8523001a112416b8c3f006a0aac1b5842b006d00d62918577006a0e9c0db8b8880830f940fc826f0466409c088403b8892102c3188be508b62ff2007c34709ea19b401481f1068607742b6857500760104348824b001e08e201dcc7300e2355c00c803a808300a40ee83431ba60d1c67b82e706ba001c2248bd717f206fc01a8039866209ac1588154806b2bec5f88c3f04a22f045d18079055200d41314033977e22440514029868e0d0c27b84070066067c020803907ca169c348824b00520d0c5d4839507560c4c1d98bc7054208fc67787230086329c83e808a80872ea45e382a115ee099406d82cb0502390c0248fec80730e5c1ca834305ce0794068803915ee329c83e831b00b900e65e3863315020eac06d805d0502096c301803905a20fac0d68f130e422f745a68beb0dc2023a020c34300863d141f24033868e00cc020839720c901061a1840709ee329c5a6804307ca18cc1738bc701ae3184030805516dd00ce1a3840709ee0d0c1d58af700a601341f2863305ce2f1c06d806107060e541cb84f7080e2bdc63a823d03ea07fc0788b4d17da06640198041104604ec36e8b5d0e4a0f6c1838e1f003e0e8a030cbc707560c4c5e982a318ea08f4167840b17e61c7c3928be1037e1cc472d8459050e2fac7308bf70bd22ef2026c3430d22092c0148043009a2ef41468c82809b010c1cb834304962ea41d583131a5633bc3918d1d03ea038c5e383931699010e1a1804c807701ac03087bc8063032401840138bfe39c4173903107ea010c00985ff127a40c4738803b00de15fc04840138026042a021c57f035d00ee2f385e91ec9004e24e8605005e0f8c27b85a30a1a010c01d812b002501be1f181a08027107c00940478d22092c0a78318805f011c200802f20c501760eb83b703ca0e5402e406d819201b4089892880db0dfc4564067801203244cd405f81d23e8202ec5f701a202b4789810680a319843328fc8806300c44a18373130900c61be8194802714a400980308043379c06f802116ee03d40e683f8809b092c348823903be190a025c13d006d00a601482f9048636da01fc00911fa012c01f804b202204a201fc34305b609bc01f80dc809738fc0844037897a00dc03384ba808f127c0e8404389da03ea020c51d020637f201ec0091ab900ee666850d023a13da016c1df19fe0cc2015c3990d1e065a008c00904290036232804c8017122c5f64009801209cc005804b0006011c1958e3a80170034004800b00560bcc042400b8016006a006c009067e00ac039800d0035002600483550d1600241aa8b690055002602380090cde014403980030a5a047c110832b01260042004c0430096000c004804100ee010c337803d0bee365c7548097005a01bc14b803b061100f600d8041007a01dc021804b204608a40a080c714ae13dc1888d5100b90106021804b00060104004c00900f61a2c71d404180ee19bc46785f9003500f603b8043000619bc80e8faf026613a4255803d028e14ac01582170442089c185806d207a021c1f780410cbe017c17184a50a9e01f4220862f16d201dc01e852b026612f425581d509ed01de021800300ee031400440918202029a046c243048e0012043c6610b160fbc25f407780862da4023403b80760244046406f85be1512021c33f005601dc1108043037a006a02fc54712ee199432f808680870cfc1a9802b012a010c00d82210c0e02748008c4c80870254110830f067e00ac021816306a60352021c09504420cfc1a9830f0cc600ac00185fd00de07ec61680430cbe017a021c10d0085017e16e805e811b196c18f40478096011a043c0d9205501ce001807280fb177c03e407780060d54039c04b1c75004604c8077033a0b4c13e8073025e1374776842100223a0a039c52d028901be2fe80e50be617bc00e815080bf0334122837a8097000c0258693031a012c1108e3e8097017c0a0805f009601bc052404b80be08a4082802b014a051c7b78c7d009604bc039404b820a08a40a38f6f0bf215fc841830f0cbe012c2f78c830d81012e337830f0cbe199425283c30bd218b4754804a80e7086416a827f0c5e37a202fc073010e017a039c08d00be007c039869303010236046805f80061a4c02f40918c3217dc3208e43190602ec7d98734810f01cc043408d800602da043d01d01490216348824b05d20ccc0e780b08027004c21e407da08a1b0201dc61900761afa039c33f021101462fd8ee2809b11c42bb402b801600aa025c2f7008210a421b4047800601ca020c0510096011a015c00906aa03da013cd3f04be1224324400b845238fa004c0030232000c07e802b0a4e0024184865f1966325c02f400980060e84004802b01fa009c184830b045204cc0208fa70bf60fac059800b012e01fc0418085112e06c402686a0801703f401380091c22002c08d404d835215b42ba8bd5024e087a020c02701fe))) (q (ReplayFast.packedGroup 4 0x2e003801f06860d1c0174007868600043358005000e00740058347005213d40fc81e902760f6c5ae400b868e0d0c27b8407001602bc009400b868e0d0c006800a803b1a3c1cc802d1cfd003602c857f00410016000800504aa38fa002c0050002003409d816d024204dc125857f0bf20232006c3470686007400f802f03d20d0c00083470496007400f802f0a4637e461f802b000a091c71f8251001a03cc01d400d95f6014c5e083ab03ba2f246b9813f053e2dcc5c481b519360032017c4f7080e2fd200ec001003a00a62918df9006100761a3834309ee101c017810b0017013c005400580020d1c1a1802909ea07e45ae801d068e092c123824307b605b4090857f0bf204dc0024029868600040148523048600cc67b8329065a09bc115813d00d2016a019c2511c7d00a61a3834309ee101c6fe816d00b2007600f8bf48033374c094400f96ba061c1b88142801b2f2403a87e51a822d3a003c65d00a100061a1802b001a0004125802906860ecc0f88fa080030034014834303e20ecc7d0800d076600a40f881e9068e0d0c0078ca720fa31cc0388045003200748068409000211740fc83e51fc62f745c281b9063623d2000cd21076607a41a184f50ada15d42868035003e001c18d8c3f006625ac033806d000100d65e48ba3169e) (q (ReplayFast.packedGroup 3 0xd1c44e8dd305b6329c02f81bb04160954149400f9c2a05fc006c347113a0b6c070400b801627cc001841c801700240e54001801207bc000800b001a210c2b4400d8732057a005c34303d2374c0f783430012000403f80250102005c0118083017e0054841823302aa3ec4073803f068e02244244007800e00244c7400786e2272a002c99d06e22762000c343000a00740008347000e002c0098047001a13d40fc81e90276003c0a9830700ca3c641c18018802717fc1c882e7004e09b2006c0011c7e41f41a18005000e007c000800b0a4637e471f8bad062609b457d8e45178234ac66386d51aaa07a405082b7169d) (ReplayFast.packedGroup 2 0x1e800106b600340018214800300f400980050a4e00440078df90016000402b40058012001c0028992800f0dc44e78005800e003c00285370a0d001600a858f0036002400240158012085409b800a802700240d1400f80120522006c00d001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22977 : (runProg 6 (evenMask 217) (s22977,get4 s22977 0) p22977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h93 h100 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22977 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4216,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5654 u36 36) u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z7780 u116 116),Z1791,Z1791⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4568,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z6554 u28 28),Z1076,Z1076⟩,Z2064,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4940 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1305 30),Z6849,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R Z2316 u46 46) u61 61),Z3443⟩,⟨⟨(R u80 Z591 80),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7342,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u121 Z2541 121),Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4296,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 Z1903 117),(R Z7838 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2857⟩,⟨⟨Z297,Z4704,Z297,Z297⟩,⟨(R u7 Z1135 7),Z6727,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2119 121),(R Z3120 u128 128)⟩,⟨⟨Z473,(R (R Z4995 u36 36) u100 100),Z473,Z473⟩,⟨Z1373,Z6892,Z1373,Z1373⟩,(R u126 Z2384 126),Z3546⟩,⟨⟨Z657,Z5379,Z657,Z657⟩,⟨(R Z1601 u93 93),(R Z7527 u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2610 u116 116),Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4392 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R Z5692 u36 36) u100 100),Z943,Z943⟩,Z1973,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u71 Z325 71),Z4798,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z6771,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2188,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z493,Z5200,Z493,Z493⟩,⟨Z1423,Z6983,Z1423,Z1423⟩,Z2426,Z3644⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5453 u36 36) u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1689 65),(R (R Z7650 u28 28) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2659,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4474 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5791 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2010 71),(R u121 Z2961 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4848 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,Z6820,Z1223,Z1223⟩,Z2254,Z3373⟩,⟨⟨Z555,(R (R Z5250 u36 36) u100 100),Z555,Z555⟩,⟨(R u30 Z1450 30),(R Z7178 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R (R Z2475 u46 46) u64 64),Z3708⟩,⟨⟨(R u80 Z796 80),(R Z5566 u93 93),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1746,(R Z7750 u28 28),Z1746,Z1746⟩,(R u117 Z2751 117),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4232,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z5658 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7801 u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u126 Z2818 126)⟩,⟨⟨Z267,(R Z4604 u107 107),Z267,Z267⟩,⟨Z1088,(R Z6666 u116 116),Z1088,Z1088⟩,Z2076,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z428 65),Z4950,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1336 u94 94),Z6857,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2325,Z3491⟩,⟨⟨Z615,Z5344,Z615,Z615⟩,⟨Z1558,(R (R Z7360 u28 28) u116 116),Z1558,Z1558⟩,(R u121 Z2548 121),Z3782⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4320,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1919,(R Z7849 u116 116),Z1919,Z1919⟩,(R u117 Z2862 117)⟩,⟨⟨(R u7 Z306 7),Z4746,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z6748,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2157 u46 46) u58 58),(R u126 Z3207 126)⟩,⟨⟨Z480,(R (R Z5000 u36 36) u100 100),Z480,Z480⟩,⟨Z1378,Z6896,Z1378,Z1378⟩,(R u126 Z2391 126),Z3570⟩,⟨⟨(R u80 Z689 80),Z5405,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1605 u93 93),(R Z7593 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2619,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4416 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R (R Z5697 u36 36) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,Z1977,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z329 71),(R (R Z4817 u93 93) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,Z6776,Z1197,Z1197⟩,Z2207,Z3319⟩,⟨⟨Z514,(R (R Z5210 u36 36) u100 100),Z514,Z514⟩,⟨(R u84 Z1428 84),(R Z6995 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2431,Z3651⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R (R Z7695 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2663 u116 116),Z3976⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4486 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5804 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2018 71),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4867,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1227 84),Z6826,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2280,Z3385⟩,⟨⟨Z576,(R (R Z5255 u36 36) u100 100),Z576,Z576⟩,⟨Z1461,Z7235,Z1461,Z1461⟩,(R u80 Z2484 80),Z3716⟩,⟨⟨(R u80 Z800 80),(R (R Z5587 u36 36) u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1758,(R Z7754 u28 28),Z1758,Z1758⟩,(R u117 Z2761 117),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4252,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,(R (R (R Z5663 u36 36) u100 100) u107 107),Z864,Z864⟩,⟨Z1873,Z7812,Z1873,Z1873⟩,(R Z2848 u53 53)⟩,⟨⟨Z287,Z4624,Z287,Z287⟩,⟨Z1114,Z6714,Z1114,Z1114⟩,(R Z2081 u100 100),(R u121 Z3059 121)⟩,⟨⟨Z440,(R (R (R Z4967 u36 36) u93 93) u100 100),Z440,Z440⟩,⟨(R Z1340 u94 94),Z6874,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R Z2342 u125 125),Z3503⟩,⟨⟨Z625,(R (R Z5355 u36 36) u100 100),Z625,Z625⟩,⟨Z1574,Z7382,Z1574,Z1574⟩,Z2570,Z3818⟩⟩,⟨⟨⟨Z35,Z4352,Z35,Z35⟩,⟨Z910,(R (R Z5682 u36 36) u100 100),Z910,Z910⟩,Z1931,Z2876⟩,⟨⟨(R u7 Z316 7),(R (R Z4772 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),Z6756,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2164,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z484,Z5018,Z484,Z484⟩,⟨Z1388,Z6900,Z1388,Z1388⟩,Z2401,Z3606⟩,⟨⟨(R Z703 u94 94),(R (R Z5444 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u80 Z1638 80),(R Z7610 u116 116),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2632,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4436 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),(R (R Z5705 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1987 7),(R u57 Z2946 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4838 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1208 u20 20),Z6803,(R Z1208 u20 20),(R Z1208 u20 20)⟩,Z2214,Z3339⟩,⟨⟨Z525,(R Z5232 u93 93),Z525,Z525⟩,⟨Z1433,(R Z7007 u116 116),Z1433,Z1433⟩,(R Z2448 u107 107),Z3668⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5526 u36 36) u93 93) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z7735 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2668,(R Z3996 u93 93)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4496 u36 36) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1023,Z5837,Z1023,Z1023⟩,(R u71 Z2023 71),Z3018⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4924,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1248 57),(R Z6840 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2289 u100 100) u107 107),Z3422⟩,⟨⟨Z580,Z5270,Z580,Z580⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z7254 u28 28),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u80 Z2493 80),Z3735⟩,⟨⟨(R u80 Z804 80),(R (R Z5591 u36 36) u100 100),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1762 u100 100),(R (R Z7761 u28 28) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R u117 Z2769 117) u125 125),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4268 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R (R Z5667 u36 36) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1895 u53 53),(R Z7825 u116 116),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u117 Z2853 117)⟩,⟨⟨Z293,Z4652,Z293,Z293⟩,⟨(R Z1127 u94 94),(R Z6721 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u57 Z2089 57),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z459,(R (R Z4991 u36 36) u100 100),Z459,Z459⟩,⟨(R Z1364 u28 28),Z6888,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2347 u125 125),Z3519⟩,⟨⟨(R Z649 u93 93),(R (R Z5360 u36 36) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1586,(R Z7502 u28 28),Z1586,Z1586⟩,(R (R Z2586 u54 54) u58 58),Z3824⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4374 u36 36) u93 93) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R (R Z5687 u36 36) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1952,Z2888⟩,⟨⟨(R u71 Z320 71),(R (R Z4787 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z6766,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2180,Z3255⟩,⟨⟨Z488,Z5046,Z488,Z488⟩,⟨Z1392,Z6950,Z1392,Z1392⟩,Z2411,Z3620⟩,⟨⟨(R u7 Z720 7),(R (R Z5448 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z7641 u116 116),Z1659,Z1659⟩,Z2655,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4460,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),Z5772,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1995 7),(R u121 Z2952 121)⟩,⟨⟨(R u7 Z338 7),(R (R Z4843 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1215 84),Z6811,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2246,Z3353⟩,⟨⟨(R Z544 u107 107),Z5246,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1437 84),Z7047,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2452 u107 107),Z3690⟩,⟨⟨(R u80 Z788 80),(R (R (R Z5531 u36 36) u93 93) u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R Z1734 u36 36),(R Z7742 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2691 u20 20) u36 36),(R Z4016 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4510 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),Z5868,(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R Z2053 u36 36),(R u57 Z3022 57)⟩,⟨⟨(R u1 Z392 1),Z4931,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z6845 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2294 u100 100),Z3428⟩,⟨⟨(R u80 Z585 80),Z5290,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7263 u116 116),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2507,Z3757⟩,⟨⟨(R u80 Z808 80),(R (R Z5596 u36 36) u100 100),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1787 u36 36),(R (R Z7766 u28 28) u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u126 (R u117 Z2803 117) 126),Z4204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4220 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5655 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R Z7789 u116 116),Z1803,Z1803⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4580,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z6594 u116 116),Z1077,Z1077⟩,Z2070,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z422 65),(R Z4943 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6850,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R Z2318 u46 46) u61 61),Z3445⟩,⟨⟨Z596,(R (R Z5331 u93 93) u107 107),Z596,Z596⟩,⟨Z1553,(R Z7353 u28 28),Z1553,Z1553⟩,(R u121 Z2542 121),Z3775⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4304,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1905 117),Z7843,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2858⟩,⟨⟨Z298,Z4728,Z298,Z298⟩,⟨(R u7 Z1137 7),Z6728,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2126 121),(R (R Z3123 u116 116) u128 128)⟩,⟨⟨Z476,(R (R Z4996 u36 36) u100 100),Z476,Z476⟩,⟨Z1375,Z6893,Z1375,Z1375⟩,(R u126 Z2386 126),Z3547⟩,⟨⟨(R u30 Z658 30),Z5380,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1602 u93 93),(R (R Z7529 u28 28) u116 116),(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2611,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4396 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R (R Z5693 u36 36) u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1974,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u71 Z326 71),(R (R Z4801 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),Z6772,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2194,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z499,Z5206,Z499,Z499⟩,⟨(R u84 Z1425 84),(R Z6990 u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2427,Z3645⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5480 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1692 65),(R Z7665 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2660 u116 116),Z3882⟩⟩,⟨⟨⟨Z141,(R (R Z4476 u36 36) u100 100),Z141,Z141⟩,⟨(R u84 Z1013 84),(R Z5794 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2012 71),(R u121 Z2962 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4863,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1224,Z6821,Z1224,Z1224⟩,Z2255,Z3380⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5251 u36 36) u100 100),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u30 Z1453 30),Z7179,(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3710⟩,⟨⟨(R u80 Z797 80),(R Z5574 u93 93),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1755,(R Z7751 u28 28),Z1755,Z1755⟩,(R u117 Z2755 117),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4236,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z5660 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7806 u116 116),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2825⟩,⟨⟨Z268,(R Z4616 u107 107),Z268,Z268⟩,⟨(R u30 Z1090 30),(R Z6682 u116 116),(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R Z2077 u100 100),(R u121 Z3048 121)⟩,⟨⟨(R u65 Z430 65),Z4951,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1337 u94 94),Z6859,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2332,Z3498⟩,⟨⟨Z620,(R (R Z5352 u36 36) u100 100),Z620,Z620⟩,⟨Z1560,Z7367,Z1560,Z1560⟩,(R u121 (R u117 Z2550 117) 121),Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4322 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R (R Z5679 u36 36) u100 100) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,Z1924,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z308 7),Z4748,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),Z6751,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2159 u46 46) u58 58),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z481,(R (R Z5001 u36 36) u100 100),Z481,Z481⟩,⟨Z1384,Z6897,Z1384,Z1384⟩,(R u126 Z2393 126),Z3572⟩,⟨⟨(R u80 Z691 80),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1606,(R Z7594 u28 28),Z1606,Z1606⟩,Z2620,Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4420 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R (R Z5699 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1981 7),(R u57 Z2939 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4826 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),Z6797,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2210,Z3322⟩,⟨⟨Z515,Z5221,Z515,Z515⟩,⟨(R u84 Z1429 84),(R Z6996 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2435,Z3661⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z7727,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2664 u116 116),Z3984⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4492 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5810 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u71 Z2019 71),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z366 71),Z4889,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1232,Z6832,Z1232,Z1232⟩,Z2281,Z3386⟩,⟨⟨(R u80 Z577 80),(R (R Z5256 u36 36) u100 100),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1464,(R Z7248 u28 28),Z1464,Z1464⟩,Z2485,Z3718⟩,⟨⟨(R u80 Z801 80),(R (R Z5588 u36 36) u100 100),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1759 u100 100),(R Z7755 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u117 Z2764 117),(R (R Z4074 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4260 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R (R Z5664 u36 36) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1876,(R Z7813 u116 116),Z1876,Z1876⟩,Z2850⟩,⟨⟨Z289,Z4628,Z289,Z289⟩,⟨(R Z1123 u94 94),Z6715,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2082 u100 100),Z3071⟩,⟨⟨Z452,(R (R Z4970 u93 93) u107 107),Z452,Z452⟩,⟨Z1341,Z6884,Z1341,Z1341⟩,(R Z2344 u125 125),Z3505⟩,⟨⟨Z629,(R (R Z5356 u36 36) u100 100),Z629,Z629⟩,⟨Z1578,Z7387,Z1578,Z1578⟩,Z2576,Z3821⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R (R Z5684 u36 36) u100 100),Z915,Z915⟩,Z1937,Z2878⟩,⟨⟨(R u7 Z317 7),Z4774,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z6757,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2171,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z485,Z5019,Z485,Z485⟩,⟨Z1389,(R Z6907 u28 28),Z1389,Z1389⟩,Z2402,Z3609⟩,⟨⟨Z705,(R (R (R Z5445 u36 36) u100 100) u107 107),Z705,Z705⟩,⟨(R u80 Z1640 80),(R Z7625 u116 116),(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2635,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4440,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5706 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1990 7),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z334,(R (R Z4839 u36 36) u100 100),Z334,Z334⟩,⟨(R u84 Z1209 84),Z6806,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2242,Z3341⟩,⟨⟨Z540,(R Z5233 u93 93),Z540,Z540⟩,⟨(R u84 Z1434 84),Z7023,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2449 u107 107),Z3670⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,(R Z7737 u28 28),Z1706,Z1706⟩,Z2671,Z3998⟩⟩,⟨⟨⟨Z194,(R (R Z4504 u36 36) u100 100),Z194,Z194⟩,⟨Z1034,Z5838,Z1034,Z1034⟩,Z2030,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4925 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),(R Z6841 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2290 u100 100) u107 107),Z3424⟩,⟨⟨Z582,Z5272,Z582,Z582⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z7255 u28 28) u116 116),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u80 Z2495 80),Z3753⟩,⟨⟨(R u80 Z805 80),(R (R Z5592 u36 36) u100 100),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1763,(R Z7763 u28 28),Z1763,Z1763⟩,(R (R u117 Z2770 117) u125 125),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4276,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R (R Z5669 u36 36) u100 100),Z895,Z895⟩,⟨(R Z1897 u53 53),Z7827,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2854 117)⟩,⟨⟨Z294,Z4664,Z294,Z294⟩,⟨(R Z1128 u94 94),Z6722,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u57 Z2095 57),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z469,(R (R Z4992 u36 36) u100 100),Z469,Z469⟩,⟨Z1369,Z6889,Z1369,Z1369⟩,(R u126 Z2377 126),Z3521⟩,⟨⟨(R Z650 u93 93),(R (R Z5361 u36 36) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1588,(R Z7510 u116 116),Z1588,Z1588⟩,Z2596,Z3825⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z5688 u36 36) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1963,Z2897⟩,⟨⟨(R u71 Z321 71),Z4794,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z6767,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2183,Z3256⟩,⟨⟨Z489,Z5050,Z489,Z489⟩,⟨Z1393,(R Z6957 u116 116),Z1393,Z1393⟩,Z2412,Z3633⟩,⟨⟨(R u7 Z722 7),(R (R Z5449 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z7643 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2656,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4464,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1004 84),Z5774,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1996 7),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4844 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),Z6812,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2248,Z3355⟩,⟨⟨(R Z545 u107 107),(R (R Z5247 u36 36) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1438 84),Z7084,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2453 u107 107),Z3691⟩,⟨⟨(R u80 Z790 80),(R (R Z5542 u93 93) u107 107),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R Z1735 u36 36),(R Z7743 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u117 Z2746 117),Z4028⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4512 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1053 117),Z6030,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2055 u36 36),(R u57 Z3029 57)⟩,⟨⟨(R u1 Z398 1),Z4935,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z6846 u28 28) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2295,Z3430⟩,⟨⟨Z587,Z5312,Z587,Z587⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7270 u116 116),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u57 Z2509 57),Z3759⟩,⟨⟨(R u80 Z809 80),(R (R Z5597 u36 36) u100 100),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1788 u36 36),(R Z7767 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4206 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4224,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5656 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7792 u116 116),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u126 Z2815 126)⟩,⟨⟨Z261,(R Z4592 u107 107),Z261,Z261⟩,⟨Z1079,Z6614,Z1079,Z1079⟩,Z2071,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z424 65),Z4947,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z6853,Z1322,Z1322⟩,(R (R Z2320 u46 46) u61 61),Z3446⟩,⟨⟨Z599,(R Z5338 u93 93),Z599,Z599⟩,⟨Z1554,(R Z7358 u28 28),Z1554,Z1554⟩,(R u121 (R u117 Z2544 117) 121),Z3776⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4308,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1909 117),(R Z7844 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2859⟩,⟨⟨(R u7 Z304 7),Z4732,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z6735,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2128 121),(R u126 Z3204 126)⟩,⟨⟨Z478,(R (R Z4997 u36 36) u100 100),Z478,Z478⟩,⟨Z1376,Z6894,Z1376,Z1376⟩,(R u126 Z2388 126),Z3550⟩,⟨⟨(R u80 Z679 80),Z5381,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1603 u93 93),(R Z7588 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R Z2612 u116 116),Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4404 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),(R (R Z5695 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1975,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4814 u36 36) u93 93) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z6773,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2196,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z500,(R Z5208 u93 93),Z500,Z500⟩,⟨Z1426,(R Z6992 u28 28),Z1426,Z1426⟩,Z2429,Z3647⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5509 u36 36) u93 93) u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1694 65),(R Z7680 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2661 u116 116),Z3883⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4478 u36 36) u100 100) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5800 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2013 71),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z363 71),Z4865,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z6822,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2258,Z3382⟩,⟨⟨(R u80 Z573 80),(R (R Z5252 u36 36) u100 100),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u30 Z1455 30),Z7185,(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3712⟩,⟨⟨(R u80 Z798 80),(R Z5576 u93 93),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1756,(R (R Z7752 u28 28) u116 116),Z1756,Z1756⟩,(R u117 Z2757 117),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4244,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5661 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z7808,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2830⟩,⟨⟨Z269,(R Z4619 u107 107),Z269,Z269⟩,⟨Z1103,(R Z6702 u116 116),Z1103,Z1103⟩,(R Z2078 u100 100),(R u121 Z3055 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4954 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1338,Z6863,Z1338,Z1338⟩,Z2334,Z3500⟩,⟨⟨Z621,(R (R Z5353 u36 36) u100 100),Z621,Z621⟩,⟨Z1563,Z7369,Z1563,Z1563⟩,(R u121 (R u117 Z2551 117) 121),Z3799⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4324 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R (R Z5680 u36 36) u100 100),Z907,Z907⟩,Z1925,(R u117 Z2865 117)⟩,⟨⟨(R u7 Z314 7),Z4749,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z6752,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2161 u46 46) u58 58),Z3211⟩,⟨⟨Z482,Z5015,Z482,Z482⟩,⟨Z1385,Z6898,Z1385,Z1385⟩,(R u126 Z2394 126),Z3579⟩,⟨⟨(R u80 Z693 80),(R (R Z5431 u36 36) u100 100),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u30 Z1608 30),(R (R Z7595 u28 28) u116 116),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2623,Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4422 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R Z5700 u36 36) u100 100),Z958,Z958⟩,(R u7 Z1984 7),(R u57 Z2940 57)⟩,⟨⟨(R u71 Z331 71),Z4828,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1205 u20 20),Z6799,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2212,Z3326⟩,⟨⟨Z519,(R Z5222 u93 93),Z519,Z519⟩,⟨(R u84 Z1431 84),(R Z6997 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2437,Z3663⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z7728 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665,Z3986⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4494 u36 36) u100 100),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5816 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u71 Z2021 71),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z367 71),Z4891,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z6833,Z1235,Z1235⟩,Z2284,Z3388⟩,⟨⟨(R u80 Z578 80),(R (R Z5257 u36 36) u100 100),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1473 u61 61),(R Z7250 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u80 Z2487 80),Z3722⟩,⟨⟨(R u80 Z802 80),(R (R (R Z5589 u36 36) u100 100) u107 107),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R Z1760 u100 100),(R Z7759 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R u117 Z2766 117) u125 125),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4264,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z5665 u36 36) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,(R Z7815 u116 116),Z1893,Z1893⟩,(R Z2851 u53 53)⟩,⟨⟨Z290,Z4640,Z290,Z290⟩,⟨(R Z1124 u94 94),Z6718,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2083,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z453,(R Z4977 u93 93),Z453,Z453⟩,⟨Z1358,Z6885,Z1358,Z1358⟩,(R Z2345 u125 125),Z3506⟩,⟨⟨Z632,(R (R Z5357 u36 36) u100 100),Z632,Z632⟩,⟨Z1584,(R Z7390 u116 116),Z1584,Z1584⟩,(R (R Z2581 u54 54) u58 58),Z3822⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4368,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R (R Z5685 u36 36) u100 100),Z917,Z917⟩,(R (R Z1945 u46 46) u54 54),Z2884⟩,⟨⟨(R u71 Z318 71),(R Z4775 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z6758,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2175,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z486,Z5020,Z486,Z486⟩,⟨Z1390,Z6920,Z1390,Z1390⟩,Z2404,Z3611⟩,⟨⟨(R u7 Z716 7),(R (R Z5446 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1649 80),Z7627,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2651,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4448,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5707 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1992 7),(R u121 Z2949 121)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4840 u36 36) u100 100) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R Z6808 u28 28),Z1212,Z1212⟩,Z2243,Z3351⟩,⟨⟨(R Z541 u107 107),(R Z5234 u93 93),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1435 84),(R Z7032 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2450 u107 107),Z3675⟩,⟨⟨(R u80 Z785 80),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1712,(R Z7738 u28 28),Z1712,Z1712⟩,Z2677,(R (R Z4002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4506 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,Z5840,Z1044,Z1044⟩,Z2044,(R u57 Z3020 57)⟩,⟨⟨Z387,Z4926,Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z6843 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2292 u100 100) u107 107),Z3425⟩,⟨⟨(R u80 Z583 80),Z5275,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z7256 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u80 Z2498 80),Z3754⟩,⟨⟨(R u80 Z806 80),(R (R Z5593 u36 36) u100 100),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1764 u100 100),(R (R Z7764 u28 28) u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R u117 Z2771 117) u125 125),Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4280 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R (R Z5670 u36 36) u100 100),Z897,Z897⟩,⟨Z1899,(R Z7828 u116 116),Z1899,Z1899⟩,(R u117 Z2855 117)⟩,⟨⟨Z295,Z4672,Z295,Z295⟩,⟨Z1129,Z6724,Z1129,Z1129⟩,(R u121 Z2115 121),(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z470,(R (R (R Z4993 u36 36) u100 100) u107 107),Z470,Z470⟩,⟨Z1370,Z6890,Z1370,Z1370⟩,(R u126 Z2380 126),Z3524⟩,⟨⟨(R Z651 u93 93),(R (R Z5362 u36 36) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1589,Z7513,Z1589,Z1589⟩,(R Z2607 u116 116),Z3827⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4384 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R (R Z5690 u36 36) u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,Z1971,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4796,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z6768,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2185,Z3257⟩,⟨⟨Z490,Z5195,Z490,Z490⟩,⟨Z1421,(R Z6972 u28 28),Z1421,Z1421⟩,Z2413,Z3641⟩,⟨⟨(R u7 Z723 7),(R (R Z5451 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z7648 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2657,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4468,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1007 84),Z5776,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1997 7),(R u121 Z2956 121)⟩,⟨⟨(R u7 Z341 7),(R (R Z4846 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z6815,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2249,Z3357⟩,⟨⟨Z546,(R (R Z5248 u36 36) u100 100),Z546,Z546⟩,⟨Z1439,(R Z7133 u28 28),Z1439,Z1439⟩,Z2454,Z3696⟩,⟨⟨(R u80 Z794 80),(R Z5545 u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1743,(R Z7744 u28 28),Z1743,Z1743⟩,(R u117 Z2748 117),Z4032⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4536,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R Z6094 u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2058,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z415 65),(R Z4938 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u93 93),(R Z6847 u28 28),(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2310,Z3437⟩,⟨⟨(R u80 Z589 80),(R (R Z5315 u36 36) u100 100),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7283,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u121 Z2535 121),Z3760⟩,⟨⟨(R u80 Z810 80),(R Z5608 u107 107),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1789 u36 36),(R (R Z7768 u28 28) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 (R u117 Z2807 117) 126),(R (R Z4208 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4228,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5657 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1814 u100 100),(R Z7794 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2816 126)⟩,⟨⟨Z263,(R Z4596 u107 107),Z263,Z263⟩,⟨Z1082,(R Z6622 u116 116),Z1082,Z1082⟩,Z2072,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z427 65),Z4949,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1328,Z6856,Z1328,Z1328⟩,Z2323,Z3489⟩,⟨⟨Z609,(R (R Z5340 u36 36) u100 100),Z609,Z609⟩,⟨Z1557,(R Z7359 u28 28),Z1557,Z1557⟩,(R u121 Z2547 121),Z3780⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4316 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u117 Z1914 117),(R Z7848 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2860⟩,⟨⟨(R u7 Z305 7),(R (R Z4739 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z6745,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2136,(R u126 Z3205 126)⟩,⟨⟨Z479,(R (R Z4999 u36 36) u100 100),Z479,Z479⟩,⟨Z1377,Z6895,Z1377,Z1377⟩,(R u126 Z2390 126),Z3564⟩,⟨⟨(R u80 Z682 80),Z5397,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1604,(R Z7590 u28 28),Z1604,Z1604⟩,Z2613,Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4412 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R (R Z5696 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1976,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u71 Z328 71),(R Z4816 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,Z6774,Z1182,Z1182⟩,Z2198,Z3318⟩,⟨⟨Z503,Z5209,Z503,Z503⟩,⟨Z1427,(R Z6993 u28 28),Z1427,Z1427⟩,Z2430,Z3649⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1695 65),(R Z7693 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2662 u116 116),Z3885⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4480 u36 36) u100 100) u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5802 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2016 71),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z364 71),Z4866,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1226 84),Z6823,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2261,Z3384⟩,⟨⟨Z574,(R (R Z5253 u36 36) u100 100),Z574,Z574⟩,⟨Z1459,(R Z7217 u28 28),Z1459,Z1459⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3713⟩,⟨⟨(R u80 Z799 80),(R Z5580 u93 93),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1757,(R Z7753 u28 28),Z1757,Z1757⟩,(R u117 Z2758 117),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5662 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z7810 u116 116),Z1871,Z1871⟩,Z2834⟩,⟨⟨Z270,(R Z4620 u107 107),Z270,Z270⟩,⟨Z1109,Z6713,Z1109,Z1109⟩,(R Z2079 u100 100),(R u121 Z3057 121)⟩,⟨⟨Z436,(R Z4966 u93 93),Z436,Z436⟩,⟨(R Z1339 u94 94),Z6871,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2336,Z3501⟩,⟨⟨Z623,(R (R (R Z5354 u36 36) u100 100) u107 107),Z623,Z623⟩,⟨Z1566,(R Z7375 u116 116),Z1566,Z1566⟩,Z2560,Z3800⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4350,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R (R Z5681 u36 36) u100 100),Z908,Z908⟩,Z1928,(R u117 Z2866 117)⟩,⟨⟨(R u7 Z315 7),Z4750,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z6755,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2162 u46 46) u58 58),Z3231⟩,⟨⟨Z483,Z5016,Z483,Z483⟩,⟨Z1386,(R Z6899 u116 116),Z1386,Z1386⟩,Z2396,Z3591⟩,⟨⟨Z696,(R (R Z5443 u36 36) u100 100),Z696,Z696⟩,⟨Z1637,(R Z7596 u28 28),Z1637,Z1637⟩,Z2630,Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4424 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R (R Z5701 u36 36) u100 100),Z969,Z969⟩,(R u7 Z1986 7),(R u57 Z2945 57)⟩,⟨⟨(R u71 Z332 71),(R Z4829 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u20 20),Z6800,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2213,Z3337⟩,⟨⟨Z522,(R (R (R Z5223 u36 36) u93 93) u100 100),Z522,Z522⟩,⟨Z1432,(R (R Z6999 u28 28) u116 116),Z1432,Z1432⟩,Z2441,Z3666⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z7734 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2667,Z3988⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4495 u36 36) u100 100),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5821,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u71 Z2022 71),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4921,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1239 57),(R Z6839 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2287,Z3390⟩,⟨⟨(R u80 Z579 80),(R Z5268 u107 107),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z7253 u28 28),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u80 Z2489 80),Z3733⟩,⟨⟨(R u80 Z803 80),(R (R Z5590 u36 36) u100 100),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R Z1761 u100 100),(R Z7760 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R u117 Z2767 117) u125 125),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4266 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R (R Z5666 u36 36) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1894 u53 53),(R Z7817 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2852 117)⟩,⟨⟨Z292,Z4648,Z292,Z292⟩,⟨(R Z1126 u94 94),Z6719,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u57 Z2086 57),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z456,(R (R Z4979 u36 36) u100 100),Z456,Z456⟩,⟨(R Z1363 u28 28),Z6887,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2346 u125 125),Z3517⟩,⟨⟨(R Z646 u93 93),(R (R Z5358 u36 36) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1585,(R Z7393 u116 116),Z1585,Z1585⟩,(R (R Z2582 u54 54) u58 58),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4372 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z935,(R (R Z5686 u36 36) u100 100),Z935,Z935⟩,Z1951,Z2885⟩,⟨⟨(R u71 Z319 71),Z4782,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z6761,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2177,Z3254⟩,⟨⟨Z487,Z5044,Z487,Z487⟩,⟨Z1391,Z6931,Z1391,Z1391⟩,Z2407,Z3613⟩,⟨⟨(R u7 Z719 7),(R (R Z5447 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7633 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2652,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4452,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5759 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1993 7),(R u121 Z2951 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z4842 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1213 84),Z6809,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2245,Z3352⟩,⟨⟨(R Z543 u107 107),(R (R Z5235 u36 36) u100 100),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1436,Z7037,Z1436,Z1436⟩,Z2451,Z3689⟩,⟨⟨(R u80 Z787 80),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1729,(R (R Z7739 u28 28) u116 116),Z1729,Z1729⟩,(R (R Z2689 u20 20) u36 36),Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4508 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),Z5852,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R Z2052 u36 36),(R u57 Z3021 57)⟩,⟨⟨(R u1 Z389 1),Z4927,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z6844 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2293 u100 100) u107 107),Z3427⟩,⟨⟨(R u80 Z584 80),(R Z5283 u107 107),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z7262,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R Z2501 u128 128),Z3756⟩,⟨⟨(R u80 Z807 80),(R (R Z5595 u36 36) u100 100),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1765,(R Z7765 u28 28),Z1765,Z1765⟩,(R u126 (R u117 Z2800 117) 126),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4284,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R Z5671 u36 36) u100 100),Z899,Z899⟩,⟨Z1902,(R Z7835 u116 116),Z1902,Z1902⟩,Z2856⟩,⟨⟨Z296,Z4692,Z296,Z296⟩,⟨(R u7 Z1132 7),Z6725,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2117 121),(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z472,(R (R Z4994 u36 36) u100 100),Z472,Z472⟩,⟨Z1372,(R Z6891 u28 28),Z1372,Z1372⟩,(R u126 Z2382 126),Z3545⟩,⟨⟨Z652,Z5377,Z652,Z652⟩,⟨(R Z1600 u93 93),(R Z7520 u116 116),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2608 u116 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4388 u93 93) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R (R Z5691 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1972,Z2914⟩,⟨⟨(R u71 Z324 71),Z4797,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z6770,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2187,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z492,(R (R Z5196 u36 36) u100 100),Z492,Z492⟩,⟨(R u84 Z1422 84),(R Z6980 u116 116),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2425,Z3642⟩,⟨⟨(R u7 Z725 7),(R (R Z5452 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z7649 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2658,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4472 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5790 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2007 71),(R u121 Z2957 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4847 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1221 84),Z6817,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2252,Z3359⟩,⟨⟨Z550,(R (R (R Z5249 u36 36) u100 100) u107 107),Z550,Z550⟩,⟨(R u84 Z1440 84),Z7158,(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2459,Z3707⟩,⟨⟨(R u80 Z795 80),(R Z5546 u93 93),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1744,(R (R Z7746 u28 28) u116 116),Z1744,Z1744⟩,(R u117 Z2749 117),Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4556 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),(R Z6286 u116 116),(R Z1070 u93 93),(R Z1070 u93 93)⟩,Z2059,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z418 65),Z4939,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,Z6848,Z1288,Z1288⟩,Z2313,Z3441⟩,⟨⟨(R u80 Z590 80),(R Z5327 u93 93),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7288 u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u121 (R u117 Z2538 117) 121),Z3762⟩,⟨⟨Z811,(R (R Z5653 u36 36) u100 100),Z811,Z811⟩,⟨(R Z1790 u36 36),(R Z7774 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u126 Z2809 126),Z4212⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22977 ok22977)
