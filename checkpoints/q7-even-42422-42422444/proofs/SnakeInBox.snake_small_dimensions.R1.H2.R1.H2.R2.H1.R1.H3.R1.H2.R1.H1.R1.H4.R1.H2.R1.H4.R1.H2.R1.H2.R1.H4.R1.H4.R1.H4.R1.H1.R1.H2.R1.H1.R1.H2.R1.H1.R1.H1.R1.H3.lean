import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1144040757645852762) (lf 56630687899719) (lf 56630687899719)) (lf 1108016365720617126)) (node (node (lf 1138699) (lf 92368305602600) (lf 1138699) (lf 1138699)) (node (lf 3288670217) (lf 8486367057400671240232) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 8191246156226359771144) (lf 7449747535) (lf 7449747535)) (lf 140203907735727)) (node (node (lf 14026940557) (lf 94568469331996) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191848) (lf 837769591081353270) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 122610110881943) (lf 738672809240461334) (lf 122610110881943) (lf 122610110881943)) (lf 16712106200)) (node (node (lf 18143888236565) (lf 131953610063926) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405158271735988264) (lf 954875276826345544) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 140202699579599) (lf 891809487940730928) (lf 140202699579599) (lf 140202699579599)) (lf 3326257))) (node (node (node (lf 1138823) (lf 12080021515) (lf 1138823) (lf 1138823)) (node (lf 95119098552453) (lf 7527091322972686172188) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466157489704943750) (lf 7674476113383164837896) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500738601)) (node (node (lf 112711552868493) (lf 837769595577647158) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 8486511172588747358248) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 666609714825691148) (lf 16040845519) (lf 16040845519)) (lf 1657386792259289136)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 1116992771199664182) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 7969930271034297679894) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (node (lf 96114251527134608856891422) (lf 136347495645256) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 123710025113761) (lf 118754235842622) (lf 123710025113761) (lf 123710025113761)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 1106010) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 8265060165114212745244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 738665112659066888) (lf 57729259970569) (lf 57729259970569)) (lf 16040878251)) (node (node (lf 385055) (lf 1116998270033264704) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 1035922479140896812) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 7305631306099873546252) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1859795)) (node (node (lf 954848892909928580) (lf 105564659515436) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 864793387868880954) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454570708) (lf 87967910051872) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3326223)) (node (node (lf 53328528777233) (lf 13690945612) (lf 53328528777233) (lf 53328528777233)) (node (lf 5033746499) (lf 8855392030659290234956) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 8191327260602071187536) (lf 1859779) (lf 1859779)) (lf 3342681))) (node (node (node (lf 1122439) (lf 17046790270) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 9371972895929856196636) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448837) (lf 7305703361494888349704) (lf 5436448837) (lf 5436448837)) (lf 15906676909)) (node (node (lf 1695903) (lf 1026938372113596502) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 954862083089530932) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 6125012668180596998164) (lf 117112149942421) (lf 117112149942421)) (lf 17114800375)) (node (node (lf 7896026205551422750854) (lf 123157382692916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 1116998268757803072) (lf 135801968320663) (lf 135801968320663)) (node (lf 630813) (lf 972867686445547556) (lf 630813) (lf 630813)) (lf 3309861)) (node (node (lf 1008911880453079184) (lf 123159664394326) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926090784102505085681668) (lf 1117009263874228308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 61029942616103) (lf 3162479)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 131956831289446) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 9150621013826612281444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731273498697)) (node (node (lf 614411) (lf 1080956277062172683) (lf 614411) (lf 614411)) (node (lf 97318121824421) (lf 954855485617012776) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 7969930263337716285448) (lf 6375989319) (lf 6375989319)) (lf 17114718415)) (node (node (lf 11879587985) (lf 10469572636) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 864791188845625398) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631447) (lf 747680008495218710) (lf 122609976631447) (lf 122609976631447)) (lf 1720444884563640414)) (node (node (lf 1946378253) (lf 12482838586) (lf 1946378253) (lf 1946378253)) (node (lf 1414164371814629418) (lf 1117004865827602504) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144037465621446814) (lf 936845486496284720) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3277113))) (node (node (node (lf 1335435) (lf 12214951990) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 7822257242551085383708) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 675614717875765256) (lf 40136939708425) (lf 40136939708425)) (lf 62129453998121)) (node (node (lf 112711552966797) (lf 1026920779659116598) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550791339) (lf 9150611973642008690728) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 7674512144379207122956) (lf 62128917192781) (lf 62128917192781)) (lf 132507124990128)) (node (node (lf 7748434236364146507923) (lf 11274879016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 8265060179407863906358) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348809) (lf 720660606935629850) (lf 53332287348809) (lf 53332287348809)) (lf 3227913)) (node (node (lf 4228112411) (lf 13690830920) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 1144037459110920264) (lf 4362592305) (lf 4362592305)) (node (lf 123709957996704) (lf 891820485338775620) (lf 123709957996704) (lf 123709957996704)) (lf 3342663))) (node (node (node (lf 11074084997) (lf 15033171979) (lf 11074084997) (lf 11074084997)) (node (lf 100616656707747) (lf 9371864809538799108124) (lf 100616656707747) (lf 100616656707747)) (node (lf 57730333745161) (lf 7231871349203642138632) (lf 57730333745161) (lf 57730333745161)) (lf 130857723248810)) (node (node (lf 1187979) (lf 126452897726536) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 1008900880974168108) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 765688909446594572) (lf 1728595) (lf 1728595)) (lf 2040053)) (node (node (lf 10256632915856606773254) (lf 11543461932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 1144016568389795898) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354476007636) (lf 882793494874718240) (lf 136354476007636) (lf 136354476007636)) (lf 3227927)) (node (node (lf 87046201075363972919820304) (lf 131955086458956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 1008918473160212556) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727339076) (lf 8781650096957661364312) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163))) (node (node (node (lf 1122313) (lf 1035913685531148316) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 6863008542915004121128) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 909801896486092808) (lf 114912724033677) (lf 114912724033677)) (lf 69826572574799)) (node (node (lf 1140957193) (lf 125353654517850) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 8265105214304626065460) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 7674728321559367811092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783975)) (node (node (lf 50031738724379) (lf 136351522422836) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 8265060184905422045248) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701911) (lf 999890383050096678) (lf 69825498701911) (lf 69825498701911)) (lf 3260711)) (node (node (lf 2885984291) (lf 136353804124246) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 9372062998708729348180) (lf 125908377182403) (lf 125908377182403)) (lf 108203214782563847118798886) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 756690504137375772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393151171) (lf 1103463281961631756) (lf 118211393151171) (lf 118211393151171)) (lf 62129454243881)) (node (node (lf 1663115) (lf 954857688331354156) (lf 1663115) (lf 1663115)) (node (lf 792726454291169416) (lf 1116985074618269736) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14027448519) (lf 999873891047030792) (lf 14027448519) (lf 14027448519)) (lf 9372026984762097385646)) (node (node (lf 1204243) (lf 10469720092) (lf 1204243) (lf 1204243)) (node (lf 106114751766697) (lf 8412580088802280210486) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804653068439) (lf 999881586957074454) (lf 135804653068439) (lf 135804653068439)) (lf 140204243271902)) (node (node (lf 88521223348365) (lf 139650460008506) (lf 88521223348365) (lf 88521223348365)) (node (lf 12550750362) (lf 1144030862041055304) (lf 12550750362) (lf 12550750362)) (node (lf 1843297) (lf 972885277557686334) (lf 1843297) (lf 1843297)) (lf 3244351))) (node (node (node (lf 1597603) (lf 12886040640) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855906) (lf 864776896402423836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745223) (lf 7305604282303086018568) (lf 57730333745223) (lf 57730333745223)) (lf 108807456308923179341512744)) (node (node (lf 7527046286980976582794) (lf 1116992772475125814) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 9372062974519473537064) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 8781316788803793485836) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 811059)) (node (node (lf 99516339626131) (lf 11275026472) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 9150539923744552026166) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 84669375168538) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 6375858207) (lf 15033172040) (lf 6375858207) (lf 6375858207)) (node (lf 12953452704) (lf 1080990361923141704) (lf 12953452704) (lf 12953452704)) (node (lf 6913040483) (lf 972885278631592004) (lf 6913040483) (lf 6913040483)) (lf 3178833))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 8855392004271011168284) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893214411) (lf 7969741112153366380552) (lf 13893214411) (lf 13893214411)) (lf 1974509)) (node (node (lf 1695889) (lf 954875280517398604) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 8855301945472603127860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 76972793774092) (lf 14295916739) (lf 14295916739)) (lf 2023543)) (node (node (lf 84023517546408279781031942) (lf 100067638165556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 9371972912422530613306) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 745557) (lf 8191327234213792120864) (lf 745557) (lf 745557)) (lf 3162395)) (node (node (lf 123708011454623) (lf 14227816532) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 1117004865827717196) (lf 14161633475) (lf 14161633475)) (lf 130307497435301) (lf 3424613))) (node (node (node (lf 9740205152082650513412) (lf 810740301231980584) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7046766631) (lf 819747497198403624) (lf 7046766631) (lf 7046766631)) (node (lf 936861435992506508) (lf 74773770518536) (lf 936861435992506508) (lf 936861435992506508)) (lf 110621361578709332299202606)) (node (node (lf 3288473609) (lf 1117015862219309152) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1080962874132348980) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 972858890352525332) (lf 52232775721031) (lf 52232775721031)) (lf 16577781943)) (node (node (lf 102815008792731) (lf 12214403126) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120623157) (lf 9150539929242110165056) (lf 8120623157) (lf 8120623157)) (node (lf 105785658228184424664121374) (lf 8191246172719034187814) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195179)) (node (node (lf 12013838499) (lf 15435874394) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 9150593984532266614870) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941383) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 11275395112) (lf 1138821) (lf 1138821)) (node (lf 125905424130211) (lf 774704903854850076) (lf 125905424130211) (lf 125905424130211)) (node (lf 963883583311200390) (lf 6124949611188743929864) (lf 963883583311200390) (lf 963883583311200390)) (lf 66528037642341)) (node (node (lf 81000833945388945089052676) (lf 819754097556504628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96768365985928) (lf 8412634124301227360296) (lf 96768365985928) (lf 96768365985928)) (node (lf 14966972619) (lf 6051198665889813790732) (lf 14966972619) (lf 14966972619)) (lf 62129856716849)) (node (node (lf 10403094675) (lf 131951865233436) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607917) (lf 1008906378532159542) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 7969876227838769135638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 86321998758028) (lf 117660629778496) (lf 86321998758028) (lf 86321998758028)) (node (lf 69823350956087) (lf 1117010363385823304) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510223393) (lf 108858631045182) (lf 6510223393) (lf 6510223393)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 85767947354140) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 57729796874309) (lf 7305631303900850290696) (lf 57729796874309) (lf 57729796874309)) (lf 16040960203)) (node (node (lf 385041) (lf 1116994971498381370) (lf 385041) (lf 385041)) (node (lf 1351106279510458404) (lf 7084387488397454164012) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353741) (lf 7674521151578461880332) (lf 132506252353741) (lf 132506252353741)) (lf 2007219)) (node (node (lf 117108525670533) (lf 131952670539816) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 9150593966940080570422) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509781) (lf 972862188887408666) (lf 123709622509781) (lf 123709622509781)) (lf 3211535)) (node (node (lf 10671579287) (lf 16643981384) (lf 10671579287) (lf 10671579287)) (node (lf 12953452704) (lf 954875277229064268) (lf 12953452704) (lf 12953452704)) (node (lf 15369789603) (lf 972886378143219782) (lf 15369789603) (lf 15369789603)) (lf 3342673))) (node (node (node (lf 73735) (lf 16107044875) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 1080949679992815644) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 765686707604766728) (lf 1679437) (lf 1679437)) (lf 16175177957)) (node (node (lf 1302663) (lf 1080976068271767559) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 1116991671688036404) (lf 3288719403) (lf 3288719403)) (node (lf 963886882651390098) (lf 936825695286984716) (lf 963886882651390098) (lf 963886882651390098)) (lf 8121147447)) (node (node (lf 819742003734659206) (lf 112162266251316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309015) (lf 105559156654144) (lf 4228309015) (lf 4228309015)) (node (lf 794701) (lf 747687705076613156) (lf 794701) (lf 794701)) (lf 3244321)) (node (node (lf 123708011454609) (lf 131955623329876) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734412161093) (lf 8265105231896812109908) (lf 46734412161093) (lf 46734412161093)) (lf 9003074083391570215076) (lf 3457383))) (node (node (node (lf 79174032212100) (lf 864783496760524840) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128485) (lf 9371783751342576058408) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 7969876220142187741192) (lf 1695823) (lf 1695823)) (lf 16175194319)) (node (node (lf 5436219409) (lf 1117019160754192486) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 8855446060660679245876) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 8191048005539336503318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121032793)) (node (node (lf 837756402579759242) (lf 12214550582) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4362510377) (lf 1116998268757950528) (lf 4362510377) (lf 4362510377)) (node (lf 140202833862871) (lf 972868785957175334) (lf 140202833862871) (lf 140202833862871)) (lf 3211569)) (node (node (lf 15235080355) (lf 125359358771296) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 1117015860944044122) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1108016365720846534) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 29140078338083) (lf 126459138850916) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687883331) (lf 1144050653250650202) (lf 56630687883331) (lf 56630687883331)) (lf 9076870067985174806694)) (node (node (lf 106507) (lf 1026913083346157608) (lf 106507) (lf 106507)) (node (lf 7046832169) (lf 9150449844055423057960) (lf 7046832169) (lf 7046832169)) (node (lf 5302214727) (lf 891787499989942280) (lf 5302214727) (lf 5302214727)) (lf 17114718439)) (node (node (lf 10805715081) (lf 98966515908636) (lf 10805715081) (lf 10805715081)) (node (lf 91882494582086001678942224) (lf 7822257256844736544822) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 7305658333195195957270) (lf 135804250415303) (lf 135804250415303)) (lf 1999084)) (node (node (lf 18143888236557) (lf 136351656640566) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405189058732671016) (lf 112156226453576) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 140202699579551) (lf 909823886718648368) (lf 140202699579551) (lf 140202699579551)) (lf 3391797))) (node (node (node (lf 1204359) (lf 12080734260) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 7822239228152575868956) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453701) (lf 6124994647185017716744) (lf 44535120453701) (lf 44535120453701)) (lf 57731139051561)) (node (node (lf 95118293049477) (lf 100064618414134) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 8855446054063609479208) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 7231790286609372577804) (lf 1712209) (lf 1712209)) (lf 132507191877809)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (node (lf 7084346957107568115856) (lf 1144014369366540342) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 53332287348821) (lf 936831192845123606) (lf 53332287348821) (lf 53332287348821)) (lf 3350935)) (node (node (lf 4228128799) (lf 131954281152576) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 139646433181768) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709622460577) (lf 122052770775102) (lf 123709622460577) (lf 123709622460577)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 1138778) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 8486421093999130017820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 6272640657369000624136) (lf 57730333810761) (lf 57730333810761)) (lf 16040681643)) (node (node (lf 647199) (lf 9328869448) (lf 647199) (lf 647199)) (node (lf 130303739125925) (lf 918828888023990316) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080978823360118928) (lf 738667311682322444) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1859763)) (node (node (lf 954862087049461892) (lf 11543314476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 7822284280641524072506) (lf 12550824083) (lf 12550824083)) (node (lf 123159866687700) (lf 7305793446681575456800) (lf 123159866687700) (lf 123159866687700)) (lf 3195157)) (node (node (lf 53330676293661) (lf 123158993305676) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 972891875701358672) (lf 1859747) (lf 1859747)) (lf 3211615))) (node (node (node (lf 1237127) (lf 774704907143184412) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 8264916056523206393896) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 792708308187611144) (lf 44535388872717) (lf 44535388872717)) (lf 15906480301)) (node (node (lf 1695919) (lf 1117010364661170262) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8265096207105371308084) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 693635710636474388) (lf 119311307415701) (lf 119311307415701)) (lf 16712130791)) (node (node (lf 1269787) (lf 125356405981236) (lf 1269787) (lf 1269787)) (node (lf 100617260679318) (lf 1144019866924679232) (lf 100617260679318) (lf 100617260679318)) (node (lf 1826911) (lf 792724800862027814) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 1008911880453062800) (lf 125358687682646) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 97926681079912863791333380) (lf 1144030862041104468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 57731273252903) (lf 3260783)))) (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 136354877866086) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821732469624815622) (lf 9150666049822886068324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 57731273498665)) (node (node (lf 1155211) (lf 1080956278874701864) (lf 1155211) (lf 1155211)) (node (lf 92919941079177) (lf 1026913080728682536) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 936823496263729160) (lf 7449731143) (lf 7449731143)) (lf 17114718383)) (node (node (lf 14027071633) (lf 112160655638556) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783081) (lf 7527136373262611120182) (lf 106114751783081) (lf 106114751783081)) (node (lf 118211661586583) (lf 792716001950433302) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884563640382)) (node (node (lf 18143888187405) (lf 116560715481146) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 116554273030216) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144037465621381278) (lf 972874283515314224) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309881))) (node (node (node (lf 1597579) (lf 12885426183) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 837755298638151708) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 6051225685288554807304) (lf 48933703852103) (lf 48933703852103)) (lf 66527500509225)) (node (node (lf 6346382602072256233604) (lf 1026920779927552054) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550758563) (lf 8855473075661373751336) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192777) (lf 7969660049559096819724) (lf 62128917192777) (lf 62128917192777)) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 112161460944936) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497287824) (lf 8412634131997808754742) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 66526963769431) (lf 8191102050933888303130) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 6375596059) (lf 14227767368) (lf 6375596059) (lf 6375596059)) (node (lf 4362592289) (lf 1035953265466703944) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976446263456) (lf 7969930296323065118788) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162443))) (node (node (node (lf 13221568645) (lf 15033524320) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774371) (lf 954848888949997596) (lf 127004935774371) (lf 127004935774371)) (node (lf 99739700883462732043010058) (lf 7305658325498614562824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857723052202)) (node (node (lf 1187975) (lf 126453166161992) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 819754094268170292) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 792710504392294412) (lf 5839167571) (lf 5839167571)) (lf 2007269)) (node (node (lf 10256777031044682629126) (lf 123156845821996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 99517816152213) (lf 954865381624414266) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087579) (lf 8191246169420499304480) (lf 6376087579) (lf 6376087579)) (lf 3277079)) (node (node (lf 10625756967207516225552) (lf 136353133035596) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 1026932871938129996) (lf 13624729795) (lf 13624729795)) (lf 1603338648727339044) (lf 3514795))) (node (node (node (lf 9740061023700435124228) (lf 1080949681804935196) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 7084369471799921393704) (lf 26940786663433) (lf 26940786663433)) (node (lf 130306155323533) (lf 936823494652968968) (lf 130306155323533) (lf 130306155323533)) (lf 69826438291535)) (node (node (lf 2214731789) (lf 126453166162010) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 9371909858729212428340) (lf 7449600047) (lf 7449600047)) (node (lf 1098995421161226388) (lf 891794097059708948) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114783959)) (node (node (lf 85231410240267290920763402) (lf 139650057355316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135252212498582) (lf 7896161332227578953792) (lf 135252212498582) (lf 135252212498582)) (node (lf 69825364451415) (lf 91266444935206) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 2886000675) (lf 139652339056726) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1117010363385856086) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526599) (lf 3375473)))) (node (node (node (node (lf 548899) (lf 9060286475) (lf 548899) (lf 548899)) (node (lf 88255274414891845003001860) (lf 7527028272577902870556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 134703328591940) (lf 127007486173379) (lf 127007486173379)) (lf 66527500755017)) (node (node (lf 42334217707533) (lf 1035922481624170540) (lf 42334217707533) (lf 42334217707533)) (node (lf 96768366002340) (lf 1144006672785145896) (lf 96768366002340) (lf 96768366002340)) (node (lf 14966989007) (lf 5534689831825006821388) (lf 14966989007) (lf 14966989007)) (lf 1974385)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 97318390276241) (lf 9150449851752004452406) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804116066455) (lf 82470351912982) (lf 135804116066455) (lf 135804116066455)) (lf 17114775790)) (node (node (lf 720662262378037388) (lf 12885491776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 102816283967642) (lf 117653784674376) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332690018385) (lf 107759119401022) (lf 53332690018385) (lf 53332690018385)) (lf 3277119))) (node (node (node (lf 7158066364012550996100) (lf 1105992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 8265006121918684200988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 693629116385280008) (lf 48933166964745) (lf 48933166964745)) (lf 108807751456828358694338600)) (node (node (lf 7527046286980775231620) (lf 864793392365174842) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 6863008545114027376684) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 5682272791614206427148) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023669)) (node (node (lf 117108525670547) (lf 123156577386536) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 9371900852629469298742) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 882790196339834906) (lf 66526426865737) (lf 66526426865737)) (lf 3244301)) (node (node (lf 10805829787) (lf 15301640264) (lf 10805829787) (lf 10805829787)) (node (lf 1581232) (lf 1117019159478976584) (lf 1581232) (lf 1581232)) (node (lf 15504023779) (lf 7969930297422576746566) (lf 15504023779) (lf 15504023779)) (lf 3211601))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 9150539909450900865052) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 8191102041038283653128) (lf 13758980291) (lf 13758980291)) (lf 1941733)) (node (node (lf 1302667) (lf 112159514902604) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 9150449850652492824628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916691) (lf 7674728317161321299980) (lf 14295916691) (lf 14295916691)) (lf 8523817079)) (node (node (lf 100615985488019) (lf 102266661453876) (lf 100615985488019) (lf 100615985488019)) (node (lf 134152566636692) (lf 9372062984415078187066) (lf 134152566636692) (lf 134152566636692)) (node (lf 745549) (lf 972865487422292000) (lf 745549) (lf 745549)) (lf 3195163)) (node (node (lf 106113677893777) (lf 123159530176596) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 8855446073854818779212) (lf 15235375299) (lf 15235375299)) (lf 1099008066820260036) (lf 3457381))) (node (node (node (lf 9740205152083120300038) (lf 819747500218302504) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 57727112241161) (lf 8412535045109425029160) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963875027697804) (lf 7305793433487435923464) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 13503584176538181550126)) (node (node (lf 5435957257) (lf 1144037459983581280) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1116991671688183860) (lf 11745452199) (lf 11745452199)) (node (lf 48934106488855) (lf 1071938082557460500) (lf 48934106488855) (lf 48934106488855)) (lf 16577650871)) (node (node (lf 102814874558611) (lf 112162400469046) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362526761) (lf 9371900858127027437632) (lf 4362526761) (lf 4362526761)) (node (lf 105785658228184424395685918) (lf 7969930279830390702118) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309867)) (node (node (lf 15235063971) (lf 16107044954) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839618) (lf 9150621006130030886998) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 135805726941351) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 11274616843) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 7527082315773431414812) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 630578718783406088) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129454227529)) (node (node (lf 81000834017446539126980612) (lf 98965106786356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 8855355982071061905448) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 6124985642184786214924) (lf 16040714443) (lf 16040714443)) (lf 62129454063665)) (node (node (lf 12013707411) (lf 136349911810076) (lf 12013707411) (lf 12013707411)) (node (lf 106114751733905) (lf 1026920777310076982) (lf 106114751733905) (lf 106114751733905)) (node (lf 9076770979996205891734) (lf 882787997316579350) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 87971467526284) (lf 12885639232) (lf 87971467526284) (lf 87971467526284)) (node (lf 69823350956063) (lf 1144031961552699464) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332287299617) (lf 972891874627551294) (lf 53332287299617) (lf 53332287299617)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 14228217940) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1116978477548503068) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 6125057697579801018376) (lf 44535120437257) (lf 44535120437257)) (lf 16040960171)) (node (node (lf 647185) (lf 1144016569262653498) (lf 647185) (lf 647185)) (node (lf 1351106279510409228) (lf 8412553061706957799468) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085556881) (lf 6125012663782550487052) (lf 123709085556881) (lf 123709085556881)) (lf 2023651)) (node (node (lf 117110136348821) (lf 136350717116456) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 9371972910223507357750) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043093) (lf 7969786161343779700768) (lf 136903762043093) (lf 136903762043093)) (lf 3244303)) (node (node (lf 14966579355) (lf 17046683720) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 8265096220299510841420) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 999907975907491910) (lf 1892579) (lf 1892579)) (lf 3359063))) (node (node (node (lf 188423) (lf 16107266160) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 1116978477548650524) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 44535388921925) (lf 7305676339897124077576) (lf 44535388921925) (lf 44535388921925)) (lf 16175177933)) (node (node (lf 1433735) (lf 1117004867103031372) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 7822338320538517733428) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 8191327223218675843084) (lf 1744981) (lf 1744981)) (lf 8523800679)) (node (node (lf 963857191810515078) (lf 116560312827956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691307031) (lf 1008911876090298432) (lf 3691307031) (lf 3691307031)) (node (lf 794653) (lf 765702103586127908) (lf 794653) (lf 794653)) (lf 3277089)) (node (node (lf 864779649745649808) (lf 136353669906516) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55530505183301) (lf 1008922871206723668) (lf 55530505183301) (lf 55530505183301)) (lf 1099008066820014244) (lf 3178857))) (node (node (node (lf 756683911430455428) (lf 92368037019688) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751766537) (lf 864783492264230952) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 882780300735184904) (lf 5436465227) (lf 5436465227)) (lf 16175194287)) (node (node (lf 9731940489) (lf 1117024658312331376) (lf 9731940489) (lf 9731940489)) (node (lf 62125695672361) (lf 9150593965840568942644) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 720658410730946582) (lf 119311441748167) (lf 119311441748167)) (lf 1693419988264484952)) (node (node (lf 837755303000948874) (lf 123157516910646) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8120705077) (lf 9150593972437638709312) (lf 8120705077) (lf 8120705077)) (node (lf 123710025162911) (lf 792726997066711082) (lf 123710025162911) (lf 123710025162911)) (lf 3244337)) (node (node (lf 12013887651) (lf 126458870415456) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1144037459110920282) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720846502) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 131956697071716) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687948871) (lf 9372063005305799114848) (lf 56630687948871) (lf 56630687948871)) (lf 62129454243941)) (node (node (lf 221195) (lf 1035920282600914984) (lf 221195) (lf 221195)) (node (lf 57727649128457) (lf 9371810772940340330536) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 8781541966586139164680) (lf 6375989323) (lf 6375989323)) (lf 16040911055)) (node (node (lf 11879456905) (lf 100066027552796) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491159056) (lf 8412553067204515938358) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441649815) (lf 7969741119849947774998) (lf 119311441649815) (lf 119311441649815)) (lf 2089087)) (node (node (lf 2214830107) (lf 139650191573046) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 1008918473160097864) (lf 1531963) (lf 1531963)) (node (lf 1144037465621446862) (lf 972874282441359408) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3178809))) (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 819740900128636956) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964805) (lf 675614715057192968) (lf 48933166964805) (lf 48933166964805)) (lf 66528037642313)) (node (node (lf 112710479093893) (lf 963870384875814966) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994520702000933650442) (lf 8486529186987256873000) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750395977) (lf 7305577262904345001996) (lf 53331750395977) (lf 53331750395977)) (lf 132507057660081)) (node (node (lf 12013756563) (lf 102265856147496) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320616) (lf 7822338321638029361206) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 48934106603593) (lf 972859989864153110) (lf 48934106603593) (lf 48934106603593)) (lf 3482023)) (node (node (lf 6375612447) (lf 136352327729216) (lf 6375612447) (lf 6375612447)) (node (lf 96114251522628260181950494) (lf 1035951066443415624) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709958062288) (lf 7674737355146901635140) (lf 123709958062288) (lf 123709958062288)) (lf 3260743))) (node (node (node (lf 9463472261) (lf 15033171975) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 8855355975473992138780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 6494001586253917896712) (lf 48933703852041) (lf 48933703852041)) (lf 15235375275)) (node (node (lf 647215) (lf 123154631229512) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 954857685043019820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 7231889365801174908940) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1728691)) (node (node (lf 954862087519248516) (lf 116559775957036) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 6863008549520194945170) (lf 8412580091001303466042) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136354006221012) (lf 7969876233336327274528) (lf 136354006221012) (lf 136354006221012)) (lf 3162391)) (node (node (lf 10625612834976808796176) (lf 125358016593996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624713411) (lf 9371900864724097204300) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 999913473465630800) (lf 1876069) (lf 1876069)) (lf 3244383))) (node (node (node (lf 1368199) (lf 837755301926486044) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 8412490009113151242280) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 882780298319216648) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 7600842271574581133446) (lf 1144031961552699403) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 9150539922645040398388) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109380) (lf 720657308400746516) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16712130775)) (node (node (lf 32437673631771) (lf 126455917625396) (lf 32437673631771) (lf 32437673631771)) (node (lf 135252212596902) (lf 7822338327135587500096) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332690034775) (lf 891803990382592038) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 1335331) (lf 126458199326806) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 9150593983432754987092) (lf 117111747289283) (lf 117111747289283)) (lf 61029808136231) (lf 3285391)))) (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 136355548954736) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 9150666050922397696102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 66528037642343)) (node (node (lf 1269899) (lf 1116985075893731368) (lf 1269899) (lf 1269899)) (node (lf 97318121824393) (lf 1035920280117641256) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449862223) (lf 8191327221019652587528) (lf 7449862223) (lf 7449862223)) (lf 140203773452495)) (node (node (lf 14027202705) (lf 116558702215196) (lf 14027202705) (lf 14027202705)) (node (lf 132503030849705) (lf 7822284278442500816950) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068487) (lf 891795194289569814) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884563509310)) (node (node (lf 88521223397525) (lf 117660227125306) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550815914) (lf 1008922871206674504) (lf 12550815914) (lf 12550815914)) (node (lf 9371954918370892693662) (lf 891820483057057854) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3391803))) (node (node (node (lf 1335443) (lf 12886007872) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 7527136358968959959068) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 6125012661583527231496) (lf 57729796874311) (lf 57729796874311)) (lf 108807751488355205487820872)) (node (node (lf 7526974222789667537028) (lf 1035927979182309430) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 6862972516324592599178) (lf 9150620980841263448104) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553310987325458780586000) (lf 8191020978444014092300) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 132507124760752)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827363070096) (lf 954863182601158710) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 66526426882121) (lf 792718200973688858) (lf 66526426882121) (lf 66526426882121)) (lf 3293449)) (node (node (lf 4228112407) (lf 14362001480) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1080989262411497544) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709555343520) (lf 936856481612562500) (lf 123709555343520) (lf 123709555343520)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 15301640203) (lf 10000375941) (lf 10000375941)) (node (lf 100617059377319) (lf 8265096193911231774748) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175202411205714526218) (lf 7453232278088559411208) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 129757540335786)) (node (node (lf 1302673) (lf 131950724382792) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 864790089333997620) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 792710507210866700) (lf 6107619411) (lf 6107619411)) (lf 2007253)) (node (node (lf 10256777044238822162438) (lf 125355869110316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566751396) (lf 9371900854828492554298) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909840411) (lf 891800694129475616) (lf 52232909840411) (lf 52232909840411)) (lf 3293463)) (node (node (lf 106113677910173) (lf 139651667968076) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161600707) (lf 1035940071327088716) (lf 14161600707) (lf 14161600707)) (lf 13134550210374361710628) (lf 3375461))) (node (node (node (lf 9740205138888510980100) (lf 1116978478823964700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727649128487) (lf 819747495990444072) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 972852292208803848) (lf 130305886822541) (lf 130305886822541)) (lf 13503521126143398363182)) (node (node (lf 5435957261) (lf 136348770959450) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 1008905279020679220) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070629994644) (lf 7674755343157132083220) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17114783927)) (node (node (lf 85232590831888008332066826) (lf 102266795671606) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362526773) (lf 954868680159297600) (lf 4362526773) (lf 4362526773)) (node (lf 69825364418639) (lf 7969876236634862157862) (lf 69825364418639) (lf 69825364418639)) (lf 3326247)) (node (node (lf 11208532131) (lf 15033172058) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 1144031961552732246) (lf 117111747289221) (lf 117111747289221)) (lf 131407143526567) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470088732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 7822176177757792567324) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044291) (lf 134704670769240) (lf 127008023044291) (lf 127008023044291)) (lf 66527500754985)) (node (node (lf 42334217805837) (lf 1116987274916986924) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919873962120) (lf 7822338313941447966760) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040730831) (lf 5682263784414951669772) (lf 16040730831) (lf 16040730831)) (lf 62129856913489)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833321) (lf 954863182198407222) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 7453367393773962166294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114775774)) (node (node (lf 87971467575444) (lf 112163071557696) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356244535) (lf 1008923970718318664) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 936857579513495614) (lf 53332690018337) (lf 53332690018337)) (lf 3309887))) (node (node (node (lf 1089541) (lf 1138760) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 918820090991411228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 6125039683181291503624) (lf 57729259986953) (lf 57729259986953)) (lf 108807751488355205487591464)) (node (node (lf 139275) (lf 102263910252602) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 7084369473998944649260) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573325) (lf 7231799293808627335180) (lf 123709085573325) (lf 123709085573325)) (lf 2007267)) (node (node (lf 117110136283283) (lf 125355600674856) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 9371909859828724056118) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769417) (lf 936833391868379162) (lf 66526963769417) (lf 66526963769417)) (lf 3326221)) (node (node (lf 10805829783) (lf 15435874376) (lf 10805829783) (lf 10805829783)) (node (lf 1581216) (lf 1117024657037197384) (lf 1581216) (lf 1581216)) (node (lf 1876195) (lf 936857581124190278) (lf 1876195) (lf 1876195)) (lf 3244369))) (node (node (node (lf 13221666949) (lf 15436177510) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 9371900838335818137628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893198019) (lf 747672311913824264) (lf 13893198019) (lf 13893198019)) (lf 1941709)) (node (node (lf 1433739) (lf 1008918476045942860) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 954862082686779444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134467) (lf 882782499758440460) (lf 14430134467) (lf 14430134467)) (lf 8121147495)) (node (node (lf 118209782145171) (lf 105565196386356) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 954868679756546112) (lf 1499191) (lf 1499191)) (node (lf 745501) (lf 6494001601647080685604) (lf 745501) (lf 745501)) (lf 3277083)) (node (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (node (lf 8338874188302428700867) (lf 9150593979034708475980) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1099008066820260004) (lf 3359079))) (node (node (node (lf 92918464454789) (lf 819747500486737960) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288670245) (lf 9371765736944066543656) (lf 3288670245) (lf 3288670245)) (node (lf 1062962225558880396) (lf 7453367386077380771848) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194343)) (node (node (lf 3288604689) (lf 1117018061242564708) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1144013269855060020) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 5903651740395191353366) (lf 52232641372183) (lf 52232641372183)) (lf 9372063017957162926262)) (node (node (lf 6862900449933387776138) (lf 116560447045686) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705079) (lf 8265105220901695832128) (lf 8120705079) (lf 8120705079)) (node (lf 105785658223678075989245982) (lf 936839988938145830) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391789)) (node (node (lf 11476983971) (lf 16643981402) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 9371981935014948159574) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407143297191) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 11275427880) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 810733700873879580) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575395639430) (lf 7231754255613330292744) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129454227497)) (node (node (lf 95118293082253) (lf 98965375221812) (lf 95118293082253) (lf 95118293082253)) (node (lf 32438747504683) (lf 8265096200508301541416) (lf 32438747504683) (lf 32438747504683)) (node (lf 14966972615) (lf 6272559594774731063308) (lf 14966972615) (lf 14966972615)) (lf 1657386792662138960)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607913) (lf 1035927976699035702) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002144061472918) (lf 8191246163922941165590) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3252619)) (node (node (lf 1302559) (lf 123158187999296) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 123151745499208) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 114356189265982) (lf 123710025179345) (lf 123710025179345)) (lf 3342661))) (node (node (node (lf 4630585349) (lf 14362402902) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 7822338307344378200092) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745221) (lf 6272631650169745866760) (lf 57730333745221) (lf 57730333745221)) (lf 15906463915)) (node (node (lf 385035) (lf 105562444988480) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 9371783753541599313964) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 693631312589963276) (lf 132506252353681) (lf 132506252353681)) (lf 2023635)) (node (node (lf 117110136283269) (lf 139649252048936) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 9371981917422762115126) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 972865486348337184) (lf 136904298930391) (lf 136904298930391)) (lf 3260687)) (node (node (lf 14966579351) (lf 116561923440716) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 8412670172889455689804) (lf 4765294659) (lf 4765294659)) (node (lf 15504007363) (lf 8781650087062056714310) (lf 15504007363) (lf 15504007363)) (lf 3424599))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 8855446047466539712540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 765686710423339016) (lf 44535388921869) (lf 44535388921869)) (lf 16175177901)) (node (node (lf 1695879) (lf 116557561413716) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 918833286070501428) (lf 4228259887) (lf 4228259887)) (node (lf 5704818709) (lf 972854492306014220) (lf 5704818709) (lf 5704818709)) (lf 8523800663)) (node (node (lf 963870385950048390) (lf 117659824472116) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638307581975) (lf 1026926274868215872) (lf 34638307581975) (lf 34638307581975)) (node (lf 696397) (lf 792723701350400036) (lf 696397) (lf 696397)) (lf 3293473)) (node (node (lf 1008894837821505680) (lf 139652204838996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042054213) (lf 1026937269984641108) (lf 55531042054213) (lf 55531042054213)) (lf 1892455) (lf 3309929))) (node (node (node (lf 92368171745412) (lf 92368305455144) (lf 92368171745412) (lf 92368171745412)) (node (lf 7046766629) (lf 864783493472190504) (lf 7046766629) (lf 7046766629)) (node (lf 5436465223) (lf 7674737322161552801800) (lf 5436465223) (lf 5436465223)) (lf 140203907735783)) (node (node (lf 10805715085) (lf 1144050654123114616) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 8855473082258443518004) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748119) (lf 6125057705276382412822) (lf 119311441748119) (lf 119311441748119)) (lf 16712122612)) (node (node (lf 837756402512576650) (lf 125356540198966) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120606761) (lf 9371972915721065496640) (lf 8120606761) (lf 8120606761)) (node (lf 140202833862863) (lf 792726999885283370) (lf 140202833862863) (lf 140202833862863)) (lf 3260721)) (node (node (lf 15235113123) (lf 131956428636256) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 1144039658134208602) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1071983720075411622) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 136354743648356) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 8855473108646722584676) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500755045)) (node (node (lf 352267) (lf 1080956277062172679) (lf 352267) (lf 352267)) (node (lf 7046766601) (lf 918826688061177896) (lf 7046766601) (lf 7046766601)) (node (lf 7449731147) (lf 7674755336560062316552) (lf 7449731147) (lf 7449731147)) (lf 16040911023)) (node (node (lf 14026940553) (lf 105563585773596) (lf 14026940553) (lf 14026940553)) (node (lf 97318524526761) (lf 9150422830154240180278) (lf 97318524526761) (lf 97318524526761)) (node (lf 122609976631495) (lf 8191102048734865047574) (lf 122609976631495) (lf 122609976631495)) (lf 69826438225983)) (node (node (lf 15944730714125) (lf 105565599039546) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 1026932871938015304) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 96764003074096) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227961))) (node (node (node (lf 1204363) (lf 12214255627) (lf 1204363) (lf 1204363)) (node (lf 125905424130181) (lf 8264961085922410414108) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259987013) (lf 7305586267904576503816) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642281)) (node (node (lf 112711552835717) (lf 100064886997046) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550774955) (lf 8855464068462118993960) (lf 12550774955) (lf 12550774955)) (node (lf 62127843418185) (lf 7453151215494289850380) (lf 62127843418185) (lf 62127843418185)) (lf 132507124990160)) (node (node (lf 14161240211) (lf 105564391079976) (lf 14161240211) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 918834385582129206) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526426882133) (lf 6125039693076896153626) (lf 66526426882133) (lf 66526426882133)) (lf 3178761)) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1117015860944044104) (lf 1581121) (lf 1581121)) (node (lf 123709958062240) (lf 7969885260326791331908) (lf 123709958062240) (lf 123709958062240)) (lf 3293511))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 9150503880653881835548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 747672309095251976) (lf 57729796874249) (lf 57729796874249)) (lf 130857723248842)) (node (node (lf 81605370723245044590002182) (lf 125353386082376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 8265096202707324796972) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898653840) (lf 7674611223571009454092) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1108019663920054450)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 9150449853951027707962) (lf 1482805) (lf 1482805)) (node (lf 136354476007638) (lf 8191237162221244547104) (lf 136354476007638) (lf 136354476007638)) (lf 3211543)) (node (node (lf 10625756950164884652048) (lf 126457528238156) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161584323) (lf 963882476483821644) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 999917871512141912) (lf 57731139018789) (lf 57731139018789)) (lf 3277151))) (node (node (node (lf 1630343) (lf 1026906486276390940) (lf 1630343) (lf 1630343)) (node (lf 57727112241189) (lf 810740297943646248) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323589) (lf 891787497708175368) (lf 130306155323589) (lf 130306155323589)) (lf 69826572574823)) (node (node (lf 1187857) (lf 123154631229530) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 963869282344288308) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070630109332) (lf 7453367392674450538516) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16712130743)) (node (node (lf 32437539397651) (lf 131953475846196) (lf 32437539397651) (lf 32437539397651)) (node (lf 135252212596886) (lf 918839883140268096) (lf 135252212596886) (lf 135252212596886)) (node (lf 69825498701915) (lf 972868784883220518) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 9371954912317672259668) (lf 125907840311491) (lf 125907840311491)) (lf 108203214782563847118798918) (lf 3309935)))) (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 139654620758136) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 9372063008604333998182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129454243913)) (node (node (lf 1400971) (lf 1144006673658003496) (lf 1400971) (lf 1400971)) (node (lf 97318121808009) (lf 1080956277062434856) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027448523) (lf 972852293282758664) (lf 14027448523) (lf 14027448523)) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 117658213859356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 864791190053584950) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 972859988790198294) (lf 122609976533143) (lf 122609976533143)) (lf 140204310388959)) (node (node (lf 86322065875085) (lf 123157785346106) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550815898) (lf 1117009263874179144) (lf 12550815898) (lf 12550815898)) (node (lf 1144036915261587614) (lf 936856480001851454) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3162431))) (node (node (node (lf 1597587) (lf 12885426187) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 7822284264148849655836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 693629113566707720) (lf 44535120453641) (lf 44535120453641)) (lf 108807751488355205487820840)) (node (node (lf 7527046280383705464964) (lf 1080963975456096310) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 9150666016837537234984) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 666609717644263436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132506990543024)) (node (node (lf 10182981059645083369476) (lf 117659019165736) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959857203) (lf 8265096208204882935862) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 999883785980330010) (lf 53332287332425) (lf 53332287332425)) (lf 3326217)) (node (node (lf 6375596055) (lf 737352) (lf 6375596055) (lf 6375596055)) (node (lf 4362477601) (lf 1117018059967332424) (lf 4362477601) (lf 4362477601)) (node (lf 1859683) (lf 8191327254005001420868) (lf 1859683) (lf 1859683)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 15301959780) (lf 11074117765) (lf 11074117765)) (node (lf 127005338443943) (lf 8412670146501176623132) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175256455500754599946) (lf 7674593206973476683784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 130857051963562)) (node (node (lf 1433745) (lf 136348770959432) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 864790090541957172) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14430150867) (lf 999876089398935564) (lf 14430150867) (lf 14430150867)) (lf 2007221)) (node (node (lf 10256777044239291965446) (lf 136350985551916) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134152566751380) (lf 1116994970223067194) (lf 134152566751380) (lf 134152566751380)) (node (lf 794715) (lf 936836690403262496) (lf 794715) (lf 794715)) (lf 3326231)) (node (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235342531) (lf 1080976068271882316) (lf 15235342531) (lf 15235342531)) (lf 1603338648727093284) (lf 3391845))) (node (node (node (lf 79791760605864921497911300) (lf 1144000076588236828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782921) (lf 7527091329569755938856) (lf 2751782921) (lf 2751782921)) (node (lf 1062963875027697860) (lf 999873890375680008) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 13503584177088541343790)) (node (node (lf 2214731785) (lf 139647305891930) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 1035926877187555380) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 936830093333495828) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 85232590957989897410068490) (lf 105565330604086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3691421737) (lf 8265096213702441074752) (lf 3691421737) (lf 3691421737)) (node (lf 69825364418591) (lf 882796793409601574) (lf 69825364418591) (lf 69825364418591)) (lf 3162411)) (node (node (lf 11476967587) (lf 15301640282) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 8486511197877514797142) (lf 125907840311429) (lf 125907840311429)) (lf 127008828350631) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 1106053) (lf 1106053)) (node (lf 99517145063587) (lf 7527046286976412385308) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023109831) (lf 5460866824533992112136) (lf 127008023109831) (lf 127008023109831)) (lf 57731273269289)) (node (node (lf 80999653353768227677749252) (lf 819754097288069172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768366002312) (lf 8265060171711282511912) (lf 96768366002312) (lf 96768366002312)) (node (lf 13893198023) (lf 5903624713299868942348) (lf 13893198023) (lf 13893198023)) (lf 62129856913457)) (node (node (lf 10134659219) (lf 126454307012636) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 100061598515254) (lf 106114751766673) (lf 106114751766673)) (node (lf 8191327264458147414166) (lf 7674728322658879438870) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17114710238)) (node (node (lf 87971467575436) (lf 116561118134336) (lf 87971467575436) (lf 87971467575436)) (node (lf 69823350956091) (lf 1026938369496236104) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332689952801) (lf 972886377069330494) (lf 53332689952801) (lf 53332689952801)) (lf 3350935))) (node (node (node (lf 872488965) (lf 13691347020) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 954848888547246108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 7231844327605877866504) (lf 48933703852101) (lf 48933703852101)) (lf 16040960227)) (node (node (lf 253969) (lf 1008908580441292858) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353743) (lf 7453160222693544607756) (lf 132506252353743) (lf 132506252353743)) (lf 2007251)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 1116992771199811638) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987498056) (lf 8191327230915257237530) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3162383)) (node (node (lf 14966595743) (lf 16107044936) (lf 14966595743) (lf 14966595743)) (node (lf 12953452704) (lf 1144050653250650184) (lf 12953452704) (lf 12953452704)) (node (lf 15369789635) (lf 8191327255104513048646) (lf 15369789635) (lf 15369789635)) (lf 3293521))) (node (node (node (lf 13221798021) (lf 16107233392) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 1008892084881145884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 927853687049044106) (lf 8781397851398063046664) (lf 927853687049044106) (lf 927853687049044106)) (lf 1941677)) (node (node (lf 1695883) (lf 1035940073810214988) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 1008905279020531764) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7969903243938975268876) (lf 14430134419) (lf 14430134419)) (lf 8121147479)) (node (node (lf 118209782210711) (lf 12080185396) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309031) (lf 963875879145504832) (lf 4228309031) (lf 4228309031)) (node (lf 794709) (lf 747687702258040868) (lf 794709) (lf 794709)) (lf 3178785)) (node (node (lf 123708011454621) (lf 126458065109076) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613893) (lf 963886874530332756) (lf 1613893) (lf 1613893)) (lf 1099004218327990436) (lf 3424615))) (node (node (node (lf 756683911430455428) (lf 837761898996252712) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 7084387486198430908456) (lf 26940786647049) (lf 26940786647049)) (node (lf 1062963875027648652) (lf 7674728314962298044424) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114734831)) (node (node (lf 5436088337) (lf 1080990363735162982) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 8486511179185817124916) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 693636810148102166) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2039929)) (node (node (lf 711654513434574986) (lf 117659958689846) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8120623145) (lf 1008911876090445888) (lf 8120623145) (lf 8120623145)) (node (lf 123710025162959) (lf 8191327237512327004198) (lf 123710025162959) (lf 123710025162959)) (lf 3178801)) (node (node (lf 12013854883) (lf 17046683738) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 9372062999808240975958) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 135805189808295) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 8264952078723155656732) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865442438) (lf 7453115184498247565320) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 66527500738633)) (node (node (lf 112710479126669) (lf 1116991672963498036) (lf 112710479126669) (lf 112710479126669)) (node (lf 32438613270563) (lf 8412670153098246389800) (lf 32438613270563) (lf 32438613270563)) (node (lf 16040714439) (lf 6493920523659648335884) (lf 16040714439) (lf 16040714439)) (lf 1657386792662138928)) (node (node (lf 10403111059) (lf 94569274638376) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 1080963973643829302) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798001593970114710) (lf 7674755344256643710998) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293443)) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (node (lf 96111964126363120197550110) (lf 126450683035720) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179297) (lf 999917870841004094) (lf 123710025179297) (lf 123710025179297)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 14362435670) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 918820091930968092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 738665109840494600) (lf 48933166948361) (lf 48933166948361)) (lf 16040878283)) (node (node (lf 647179) (lf 1080969471201902599) (lf 647179) (lf 647179)) (node (lf 130304007577771) (lf 9371810775139363586092) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898670284) (lf 720652910354235404) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2023603)) (node (node (lf 810733704834072708) (lf 98967589650476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 9372062982216054931510) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 999887084515213344) (lf 136904298930389) (lf 136904298930389)) (lf 3293455)) (node (node (lf 1318945) (lf 117661435084876) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 8486457149184428113996) (lf 5033730115) (lf 5033730115)) (node (lf 15504007331) (lf 972888577166475338) (lf 15504007331) (lf 15504007331)) (lf 3490135))) (node (node (node (lf 581639) (lf 16644137080) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 9150593952646429409308) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 792708305369038856) (lf 42336231399437) (lf 42336231399437)) (lf 15906676941)) (node (node (lf 1433759) (lf 1008922874092453972) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 8265060178308352278580) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530389) (lf 5682272796012252938260) (lf 119311307530389) (lf 119311307530389)) (lf 7986798679)) (node (node (lf 963870386419851398) (lf 12080332852) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 100617327796375) (lf 1035933474257174592) (lf 100617327796375) (lf 100617327796375)) (node (lf 696349) (lf 999889283538468900) (lf 696349) (lf 696349)) (lf 3195173)) (node (node (lf 1008911880453079196) (lf 14362034262) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042086981) (lf 1035944469373599828) (lf 55531042086981) (lf 55531042086981)) (lf 61029942616135) (lf 3342697))) (node (node (node (lf 92368641532038) (lf 963862688562855976) (lf 92368641532038) (lf 92368641532038)) (node (lf 57727112224777) (lf 8412580081105698816040) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 7969885227341442498568) (lf 6376005711) (lf 6376005711)) (lf 140203907735759)) (node (node (lf 11879456909) (lf 92369446043676) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 9150666023434607001652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 738672806421889046) (lf 122610110881991) (lf 122610110881991)) (lf 136905708437720)) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (node (lf 8120705065) (lf 9372062987713613070400) (lf 8120705065) (lf 8120705065)) (node (lf 140202833862815) (lf 999892582073352234) (lf 140202833862815) (lf 140202833862815)) (lf 3309873)) (node (node (lf 8338730055520019054755) (lf 136354475212896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1117019159478976602) (lf 1630279) (lf 1630279)) (lf 1108012517094375590) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p29784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a541524f158096378a789c59103953bd602e8ef49e23183c3f5473d8092378a063c73d018d3c26086849101c92f1e08687498926039239dc4f5178d1cde02c80c700b21cdc39d88010fea1c9c3a4806b1e120522787c699095d3c36080819a9e17167c28d4f0984be0d5412a4f07810e3a2a782c79f0e4d3c0e277858e9e0312cc2ac84ae9dff3a9c0e54efd8782113a77dc0591df501ce02c80729df71c9c0394e679cce031a77cc2e11c853006600840117451eb640187ac9def023c17680e49deb0d5c1234ef384de3bc602c80c70e6e2004393806f000a3b22777c0591ddd39b60638e6d02951e8e06387370e7620043fa87270f463bbe0368007080d3bb603282ef01c93bae0398e8d03953b9e0d480851dcd3ba61ae876a9dcf04541ae8e8a9dab03c42418ed49dc711ec02c83c11dc53b9602c8ee3885e102276fcedf018d3b863d884ae9dbf1cec394806e9dbb1c1c4fb47418e82031a76dc70707493b6602c814a9daf165c6f94ed5850a10d438ec0590e393b4e2ad85709da31cdc0634ecf818e1cdc4008ecd8eee0ebc1824ecb863a0eda764c23904813b1e078876a94d30e5c5344ec580b2099401d806a9d870e1c1cf4ec18e521dea71ece3d00e53afe077826b05b61daa75ec059007a11040364ebb875a0c1275cc3ab07453ade2cb84b29c9b067406680df0e0e19c41d18693074e0caa3b5c0591cea1f243b5823f001e00147264e7580b21cb43a68e749ccf399c1224e578e0e0e8a3c9c7e50f2539460638e5103951c6e00a80c71cae1c6a3b9c7c90ee53ad603181bd0a02056a3cdc7f50f351ea63cb87a88e731ce40634e59870e031c72c816a9be7031c2598df30e6d3ace74681c49d5f01640748eae9d6303341914eaf812e01b4399c7290e653ab608a814885430e1c15047f180ca1fc2755c08705411e36402878c9d53016407781a1038a0524753ce6f0eb139fe04580ff058a39fa390c7210f713a9617782549023040c1db47fb819a036403b47f185de1fc23e5c7fd0ff51cfe39f80c68f7f1efc3e588109d4709441b24ea1808a03ec6fe4e9f86620e741c548079012201c3864e9d809201f274dc49501c93a66250858a9d2f011c03e4e95818e395c3b8476f90021dba749c59d0a353a460f585e5048d3a3e3fa87669d1b1d64394c7f50e513a2e02d80c71cda0542181c7710ef20c0a398c8030e613a2671f83029d0f37443e64e7f809e02aa735c8030ee1399e73587668ec7075c1dc472380ba39fa390c0c70e461d0238cc7630ed61c6439087270f4e399a742c73b018d1c7606387370e761c6438e87270f46399e733806e9d071fd43d14e818ed61f243d34e7f83d6090273ec3c109ea103a73dc03701d2398a73cc0471bfd39de02d80f10502031c39b873b0e321c7439387491ceb01ac00181488ef3200c3bc4077808e01da739c091091e0392738ce6d018d39a673480c69cdf1fd43a44e4181ea0ebc7204e6d8e9239ae3fa873a9cd31cf470581488eff1c843bf4e67800e10223a2c8010e89399602d803b01de398e0358e3d818e38f439347558fca1d52724ce490ec539860d381489cbf0ebc17f4e5d90021d8a72dc06100ed1d4e40187528f3f20043cf4e598ea6395e40187389cab1d5c0e34e53838a031c728ce3d0ead05e604681789c9f045c0ac474b8e961f943b44e4d829201ac725c7451c932004393474390061d0a723c7210ed539160eb85a884731dac06387210e7d08c6118801d0471390e0f5823e9c830bfc71fc0c70eee38f640087368fe307b412a407d80c201f2392c7250fe138ee369870b1ba7374c37d4de9809637a271cc225069905f6046817c9c6f12742d2467d8cfa1c4a37fc6cd0a761bfa71ac1f703f21b1a719c6cd0e0538c604f84769c5f1b5430986fa8e1b1b4c3864783900a1e0a715c6cf1c5538b636f840109ed38ae199834e9c531b9c713c6c90dfd389637087129c471b2437186fc9c43075c2d647bb90121eea190c321061e039235ac6b50e051fae384869d098f201c40487ea897f12fc06884c69c3f1b2c2724e1d803600bc1fa4e1b8a1e141c094451d879614721a6c6cf0699386670c8c89085a31fa70cce11191610c463e4e17827e00b411a4e158ec620043bb478f90021e3a709c0d101c20772708c4430856320a707c06708361bbc20c4e0d8f4a382e3f2874a83e70cd41a640dd81ae037401941f183e207cc3634e0980ce125c20c4e078dc21b942c2407980c2042c03c4e058d4e1abc17884a101c9136608e84d89c071aec36085189c0306dc2c34dff820637f6030807883c7045c0a041df83c603340ef47018d921c026fdc6c90dc21bfa6fcc5a11bef124c262407b80c20414147807a9beb1e7c6f9c8010f6137c617886908a3b024424b84568a2f147435e85169bdf146428b86ef1bd9378604883c51bc137b6248858980ce0f0c20d45858b1203842c24deb892213126f4c061020e01ea6f3c1b70b42124c2c54de580c2124420d4de380c2041c03c4de188ca123c22b4ddf8922106235bc4d509ae1b1435b834d1bbb08b410e80329bb707d41564dd98ff21f3e40287ce9baf198c3814dd58bea2dd26e9c7f71ba320244034dcf8d821af42ff85f905ee09526e6c4d109a600ca6e5c2fd0d412dd60fa82f304b92d5e5ab852b0a5a2d6a5abcb570a6a2dd215cc2fd0571) (ReplayFast.packedGroup 6 0x17227fbc13909d53fd62dc85b700653fce0e785a88d031a0407241cf83aa073c0724ff182760d4231cc6390e053fbe36587029fdb0cd41c64feb82760d4a7f4c31107653f9e24984bd01c93f9609d84e69fc7195c3814fe180ba1e9c7418e471d0a002c1204fdf8112121c3f043a5870e0e9267bccf7034e3f7a67bcfe119ee06bc6974fe1835a06a40d88cf89fbf06ac0d48d108e631cc43d04fdd878210d4706c4091e0a01ba3a4c1b702161d22401c05b09ea200c70681509fb70b741d6839e9fb31b3c36582349faf00f40788285088201ba7eac5bb0c8d3f4e16e83ad0e7e1e541cf4fd1807a10a42048fcf9e0a01b27e6c11f1e613f2e33184749f931a542ef866c9f8f0d640a44fc5824a0cd40ba4fc3835a0d740a44fc1823206cc0c68174813703b4020846301353efe22186f90c693cce3298f3285470ac40f482a29f7b0c9c07184c28d671acc3814f378b863cda7ddc5eb0be21b1a7dcc50f02b53ede1e783cd0d8d3ed63d484069cb3021c1718e589d2b021c17183871d293ece0828eb69c9339241204ead86ba3ab43a5823e9f63124420d4faf899e13927a7c35d1e9d3eb61d58eb29f571aec37e4fa9893e106a7d3c33306993e9624e84209f4716840f04fa18dd615e438a4f9f806e10ec231806d0e6602627cec1bd02b13e6e32a864c9f331a243884f978b6a174a7cac0191bf93e4e12f8e5a9f230d5c77c4f1b80c63c6a7c7c2c70e0505ae1c381a902d505160a0814502360d327c6c6911f1716ec3264f89820a37f27c3c3bd080d3e1633c80e49f0713bc0ad4f818cae0b4a7bfc5dd08353df60ad802f08313dee7a283f89ef33cc47bbc01b1bf93dd6120801308113dce1e184189ee30d541224f6f893a143c20f41c79d1a071a7a9cf531df13db61fc865f08e53dae28784189ed30f0c27f84189ecf0f0c1fa4f6580620fda7b0c7e10e821c9c3d48f609ec711140394f6180de001c2034f5f8d921c0a7aec4f502a139563f08e549dc31f847704f5b878610827acc72900dd3d5e24f85889eab0ef42044f538ed21e241c04303893e0392151c2d906060a8a7a8c02d02420d3c11b4f4f9df21d2c7304f4d8e5201ca7a5c3c307ed11a60808469015d3d261e183f89e8f012472d4f4587920f1c3634f23809e0b2c23680ae9e1301ac7258e609dfb0b2c3814eeb8dd615e43884ee79c8e1cb40354ee5809237f276cc15b1dab1bcc1b2436b84be01f21b1c3630d7e0daa768c2451d021022764c6f907051cde03287369c9b12347264ebf80b23baa75dc05d1d91399e02e8e669d6f011c6fe4eaf81123b5238cc05f0e3139960d08e649d23017479142a1810e0a8273ec47f1d6d385e16e8eba9c23022477e480985ce3b9a402c05f1d21200e2428e7c9003020c75747fd80a6385a3fac0671e111fce0d08ed88fd3068475f47e788fa3b923f2c4451c2101be02c806e80d70164035407180b201c2036c05900d905ae042816a847f017411f409b8106026a151c087054505b6042816c82df02140b7440b80be102a204c05f0811025e0418096889b0224226440780be101a207c05f081d103602f840c84870174121424780ba091a120c05d0481091602e824482a3016c0a8414b80b6052a0a6c05b0299053e02d814e8293016c0a4444b8112112a04cc08301310a9604382a4889f0224227407780c601da3ebc7fd0fad1ef63fe87bc8fa31ff43e84775900a1dd23c3c7f50f0d1f864008ed08fbf20043f047ab90021eaa3ecc7f30fb11f4e3f987d28fab20243ea47978f2e1fa23eec7970fbd1f063cb87c08f731e5c3dc479d8f2e1e723e4c7c90fcd1f1e3e487dc8f171f243c547618f921d823ccc7e50f8d1e263f287888eb71f943ad475f90061e6238fc8030ebd005638f80149d6703bc02c8eb29e870e1c0d482e3073d3be602e8ef89cc3045402d8e609e8303ec0228e5a9d4b019475246ff8dca1bfa6efc0671bbd37ae0838dea9bf3042c6fc44578122115a059c08b016502be04580ae8bab1b2c2ea43518d9e0d426eac0651ba90956032825484bb019412e425980ca096212bc06504ad096e032825a855b023c1564ddb811e376a273c6cd09cd106e033841a82b3018c0ac415f80c6057a0b0c06302c101fe030807e815b022c05640ab811602aa058c08b01610576031815c82b7018c0ad45d38d96174a2edc6cb0bb5175e36585d68bb31b2c2ec44ed8d9a13b2274c6cd09d1139636684e489d71b34275434f8d9e0d3a1a9c6cf06a51bf636486fc82ef02340bb4175811a05d20bdc08d02f51076033841c883f019c20f441980ce106279fc6e31c4d07ce36781f29c130f2c7044f3d809637fa5bac06516e93cee32f87029d673acc0354f39836a393e0318e4e9dd7166c2228eea9e6f17040194f358caa1c0a799c5b50c993cc603181b502b13cbe16e80f5075a0bfa3bcc3570ecd1dc63bc87709d4f3a9c0e24f2d809237fa756c1a900ba0d747564f2b804600bc20d4f298b461312793c59f03bd108603384209d8f06dc2c74ec384d63b1a721c10b09851e563e487948ecf0b9c02e81a91d861d9c7214f2586b61daa791c2e703520e1c72183a50ecf1d9c3fa87909e430d7407881ad0ed51ebe3cb87ae8ea320043a84f1f811a06ec5e3407b809201ea78ec28d0212019403f4f1b836a039278cc4a11dd93c5e0f682329d2b)) (q (ReplayFast.packedGroup 6 0x429e00b80250cbe198c11b50a586c62092851c8511066100441e501b8cc208ac80d834ca143197c802481f904a20641b7881ea13f16cc2ff509d80ca018c1b1421383ce1e843d3871f1c8e1f1c109824306e218ca84dc28d1cb6007412a4eef8e561e942178eee9fb7068c7ed5099875209a418250978bda1b1a84ac2db1d751c6638c8240a1270cec1c750918a0a056a847c3bd084a101a846c1e721170ba41204f599eb21ed2844c04b00f9421e06e841aa10b16ec327501d9236241c1bd8902a0331a142dd85f89ca7068c1d58e529f171bb43894f6d9c6a095276dc3a905060c120b7c54d02dd39260d882eb1db535a60d3811502a10f4e1e986c69aaf046c00e8337027d34ae17082469a2f06b40a84cf98d9e375a41cc197033604640be412d902a20e4096881e9973018c0ad802701c932ce374871091ef1b5437d48ef899e233637986c691971bb438a48b787b6187c2e448b58da61bea457c197032a013405748ab8baa174c02b901c914f0ce409a835085a3198c05482d0912302440478f8a91171f3c3f683b305f21a7a442c6c9110719843814187830e21f646f86fc830f05a467a88af030e05a4048808b011e217c43e8f330cae193444182d105a6192c2d782f90402199434f87d10b9521f643e8377115921f60c3816906ee21f4048808b011e3ccc32b88ab05a20b4c17c82010d3e40bc3e8c7d10fdd21f6048808f0cca195c3254187830e05a467a887d111623dc30b88cc90fb061c44888850c1e21f2448c6290c22232a0c3c16919ea229c37188af030e2242453c16919ea1bf445388af91f622bc1bb888a914f05a445381878c32189c4418865030d229e37e8169112322c4446861d11ea21941b7889e90cb022c047866104560b4a41dc08b011e0c4410f82cc82d305a441d88b719be21942aa88b490c73924037483b8a9e22d20c5c3591aad05a6414883b19be229c0b488ef10c614fc2af889082d3337c40b8d2b19be21c44218169031623be46f8e26831702340458cb3012a009c00c853f0282062c2d188370122022c01580191eda11c246fc0d701aa024404786bb0dc61b8484148a7907642144768cdf0aaa21b241dd085107623c42a788ec8cfb1ba433e483b914e23bc41d88df0aa2239a41dc8a7107623be37f883e914f13bc4538cf90ac623bc37087111c4e35a42a14cb59a2e32e422d8cb49a2f117422f8d1699f3229c277882901ae034c67c86e11c4e161c3888d6909de150a6b4c6c90116009c014808d03321c0c26f813b068a18dc3634cf989de34ac43880d701a6163467c4d2b81aa00a4711825c99f323cc1ce8860914f13bc414887101ae03540698029011a161c37e86e30dc209744778cf911e60e74453816910dd23ce688835b1ad123be47988e70ad223ba479c5650ad623ca67cccf906b634aa29ec53d2031421684290871fbb205c2aa8842997702440478f33011600ac00c86551fb932ce659835b1975421e66f884aa10b156c414883b102e022c046819902760dc4411483b8aae20ea841c64d0c9e194434850818d860d32670c65b19c13f761fc84749a5315842aa88d299eb022c04783191a51337e045808d19bd226629c900a8317022c046818b11313386048808b097211ca66fc1d7032d062e670835d19be33d40c58cb29a4f00dc0354ce1811602346938ce1031632ea694c65d05a1339630d88ce914f23bc1ce88a6997f120c7ee4cbda1020e0244cc08b011a06060c08cbc90e3009c0698158830f061c44c837d10e9061e1b8837710e106060c08ce5030e32fa65eccbd1a5142063c5872ca0ff01ec1dc507d898a11ca671c08b011a065a65ecce3031632f20c0c1810306328283dc2f303ea095a83ccebd20ef392c0a4507582120a240f682ef04660c9c32c8702953f0bbc0f6828904ad2a2602880ae83fb2a7c54a83db151107ee0fd81fd0d8d41ce04382d90e7d41c608a8e6ca0df022424287e09a8f0b9c0d88e848ae7164c2b94d459a8a164c2cd8d469a8b36bc2cb8d448e171b6c385506d821206dc072506b893e107a834c2ed057a07bc1565065805e411c6e6814098c74194631826f1ac5419e0818f46a0cb0a0c134828118a92ec630f86191761418e30686130c0e2eb2403c8070fed418626a850d079e1b1a7f2c539099e3f9282fc45d08b6328a82ec69f20b71c943ff4fcf9f9e101a82cc64f0caa115a82bc10b01fa32a282ac44508763462829c05302851cce2fa825c812f1ccc04b50518a3a413e32a8648a09b044c08a8c94a09704940be4e6d80b639b2824c0570065411e2de90458de21b1a755c2d905fe1dc475550438916177c204504181c6034412b903f803a396a81ec699060940ee27f9039893a107a810c497204139c60d08e71029d40de164832d81fe02ba192c32d019e0c9281ac33b071940ce054819aa06312846f84d0586b23412817c5b10b9540b62f4902b8faa1f32814c6bf069d409e37386fca04b04640ba50238ca21c0a810c3cb08350ff633183f387e6007c1fe501f820202ba80ec3c507e9406e36185d8a0331b947135017866a0e4a80ac22b06a1404e19a834ea0230fac275500f8de60d9a806c4cf09d1402e26784e6a0130ccc1a8500787d61762802c6cf0e05400e2da8646a003075c1da4fff8b7200ca7fec6cf1fc53fee3af87b29e771b2c79d4ff987ae) (ReplayFast.packedGroup 6 0x270a8e5c6670c1a1a728e4c5ff0bf6471e24f8418a38b06340bb4bd5a38a154c2a78bd4a38b2fe42ac8bd08d631ac41a451c38de216fc3634b798ad6159c5f84b37966e2de252fd1c117f2155452f51c18a9e156c52d51bf95be154c57651bd8dde151a052c0a507da11da50fd1bd143e155457651bd8a9e156c50e51bb86f60dc44b751b99bb21bea8dbca310a9e28ca8dac33b11dd46ce221843d086236928d8c5b9043217528d7c6ef0d8d440e1eb812b09d5291e8818a470ab2297a881c5610ab62f525efcbdf16d215845194bdf8ab2156c5164bbf8de2440a596cbdf0aa62efa526cb250aa62cb2525ca4b0a9e15545264a4b97b6156c52551ad8aa62d925e1c553178546ae5f0854f17c946a619d8392a34f0c5416a51a58cb63d7a8d1c6591fdd295e2af8a56979715442ae8bca94af15442ab8a56a34315444af518984a246228cfc5570aa22fe28cec55d17a1466e2a8855d0aae2f225fdc5510aae2fea8ccc4f51959465e2ae8a46a32b1f1c3d34a278aae289a7ffc5db0baa0fbc7ff5193863a0eca56ac53515a9464637883688d4f12e4353518f8aba28b28c6c04f0165462e35f86fc87a70f441e951898de244ea51ed189231628f42ac8a4ca317156c2b08bbaa31315742ab855f1481294e52985611785461e5b28561145d46162e48dd911692cde1b68b36a30704341db51818dd61b1a8bfc62b0c262a928bec1c313f145ee0488dcd09ca139c1e2813300653fde1f68ff6a2f3028423b5177805e007c0a15175803e08d28b9c02d02f945c61bd8996961f0dc4587516f86220b528b6c4d500652b2e1ba8acaa2d71bbc28a51698dd2180a8b3c5310a662ea28b2c60d11ed458e31286faa2c3199c3068e3aa2bf042c262515d8c321a7a8adc54f15e51c2636d86670e1109868a1869f04c217a28a8c20122a145661738f249c33135c36347e59c321f928abc05707f145562b588f29dc303e477051539dee0eca27cc14709f11c2e333870aa2a30be416a4e7180b639c28a7c31907652e6637087148a4714bc29885231731453629785231359452e4b4895506ea25428a4c52f0a622b620e3c0ef038d39660d48e589d2b06a474a4ebf81e63afa7a8c1171ea140b6302902ca1af1b6c86b4eef81e63bba84cc2dd21313c961378f249db70b7476d503d81f240f26a3c05d1a8d15ce23f85729cbf03d472f4803835e200a1d2c2e307493f262458fc89d5b0b9c7564ec385b63b0a889c1071d6d434e2519112a1370bbc84d47e9886a1fa2868d0d121a505be0d5816e91df1b344774bb18c0e2ec27e3c1ad1f8d3e7e0768f9e85430b8c1504e7d81ee39f270bc0f51c2d20161728804900300dc40050f1837643c28a3c1bb02ed45160da815aa2871814817473385ee1cca801c653200543e60dd90f89bb70bcc6ed51418bca1c6289fc4a105ea03927b4c49d1ed144f635f838ea2770cec1b251398a7e389a89bc6d70df544d63058207205d44ce177825a8f471e8c000800d1f9d44c60f68258a25f1f840068406a25b1b0c2ff512b8b6a194c2ea5059a0b21922773c35b04de044c01c912b0292030405b8ee7048944ae01c826f0e9a382c723872b048a02e4035512986b6228a893ce4b00d944963628368a2470cd41c747f185121fc2890c3bd08153cbe08080b09c1b0ac479747199c1a1c6288fc1e704c608fa695c1eb1a55303e2a8855f0aba28fa36fc6df0dae1b74607511da23615442ae89c0a23727442aa890ca233043408485aaa21f186c88751178c36183c3128c08a22b03fc1628328a22710bc86e46118c2218343138a8c8c232a443088bb2a18f18344da4e19a18e3862867c99306f6255a3f2d0c719161f9464750c7a19e431a888d10f175e189c545510f8c521894554510d87be0f74543510b8c0a186c30c8bb2a0c72ebc8318baa812f00dc04b51098fa21a7a753c74b029d03ae08a818301d63a9a883c1e705ce08fa882c1ef0465440e3638f45220316fc0194dd38da6374c38450ff8786377a87ec98512d60dc450750fb85ce0d5c733409781d2025c03550f9824e05f287bc10300fd43d6077806aa1e7010c21c85c707c53a9e0d083ab1d4e3f1a878c4990b1543be32a85c108a6191a876c3230cba0caa875c109064643241954fad83463eb2874c1ed04b940b62d8902f0cce40b26f9c2dd01f21a6c6f950e7810a04540d3871aa1cb007c20c508b8bca422a643c1e7190d438e2ce8586a1c3068407a8e6ca1bf06bc27a814aa1bb437421d84411b6943766d284471b51436e36084eaa1b315242a390c5899e13aa3f4c42d21891c861ae87e8838f071c03544b18e4212c286bc6670bcd4356218843d18e5434e8698da7089236a2869c43f088236e2868c429086a10cc6d850cf886610bc21a8dc2a19b07ac75d472385c21c8a865cc83084a31ea864c65d0e05321e13090949843321c22f8c20a18f431c22284471b71431e6d984491b6943162138c76a1871b0435d851aa18316c42e4460185ce3ba22fec6010d7617f285fc1a1192542f63a28148a023133c80850bb8cc602a423b470d872e1c32838c1a720e142e610685ce9c1b004c0028e0ca16f1b8437e50b58cb2174a265c4cb1c5942ce1ad8c24a16310bc2168c909107220c11a50af8dca1bf2856c8470956215a7e8c3bd1fa142ae123874b02a142a6423854f1081))) (q (q (ReplayFast.packedGroup 6 0x2fd28b3cd61191e09946bc4b13a376459c9009270845b08b458952a7a43e249a952c18d22454a7e0cd819702624a7a823c333208d46b62a891aca5470fa426884eaa54319d43244e198dde386294fc08d006545ce8b982aca53b05f40cb528f81224a3a559c399072e2aca94dc4930b190c8e06580db06454a662fe92631c114a5e17682f10c914a5617682aca447033491152938372056a758c0df1d614a460dc811f02b14a3e1e28032a50f4a1c4b5528d81c60ab2945c14b00121f82944c11302954a1e1be893ca50b0f4422b52218276481627591ed8d8a0d3a58ad2050a6a2c52466c6cb119a1b2c940922097c303345f04bf38dbe2fca8b3d20112a92d4e24e841a967f2d4c1ca8b3e9db30ccc76c48cd86662332492c38712493b6676c8362a163109c63f4b15962a2c642988b2097c713d45ca4b139bba49ec8584b078de20d92580c6f124f21b1a542cb07162529e61cb8b0094eb0f0c93d4a6b94ea29e41ca8a8494d3459c5348a6a868747b41a14ac997c62b22941c36902461b1a858c131069d37166dd90b11b894a063798e18a10342042ea527f8c9a19ec156527d826200ca93dc337067200ca93cc33d24f111a60288468a4f30cfc019527789261302934cc2909ea320a8b3c399073a29da716c2f704ad2fae4d5853113612d1e93491e496272d1c1ce8b1297d315a45f54b5596aa26925c8c6f309ae0cfc3634b7b899a15ac7164b719b9a00cc09984e696c32fa48b38b9096b702a42394b398d8a0d92598c9a7141e0dec4b54ae596722cc2297cae516c22dc42978b7a95cb2b94299853116b52fa65db8be90a5e301293acb3d0df548de4af856b12b9265e5fd89969a770ea41d58d3a93230e544c8521ba46e27b42b589e0a29b453490d527393ee15944f547a380be1e8a8ddc96923762692938c37f124149be4d2898306e624ea936c37506fe248a5a1cb43073a2c32583c399072e2c1a631d26d188b318c143828304e23112936d1e9124149ae08d811d0d8d49a60db81949003323c4008cdc9d2b07ac74a5267872e1c2a04ec1cf01ca027441c4bf58daa2fd256cc62915b149963658fe2a4a3131423b4b5596aa149c4cc4947928e14b44a14b6b804e49424a2c9450a4e251a4e7cbd70aa226ac29689ce96ab2d542968b6a97af2f5c299852717252f5e5eb852d1715498e37785faa4c30dbc49d45158a363e7428a525f93ea154c4e54bf38db62fca92ec6bf1c4d496e1e1841ca4b30a5c7728292981b182460652578c3e188430c8a8ea4ab0dc44af52538aa21574593524f959e0d321efc3df249d494600c814323d53f4607784831fa146764fa855113b52f86068858e97872f842a88bc297c346745f0524f87ba2e2225ac4bb096a0392926c97d06e2258a925c54f12bd3a2634d8e88a493153c4fa52478dde1b1c880c5bd220149162df824b0bfd490e8e18032a4830ddc4bd523f87ca13aa59bc05707ee2c3e0188232959f085c111803294fb29f41ba8a7095972b3c1bd8aca959f2c3c5674af3966e2bca2c0c5810e2148f6111835097f715444cd4be793da15444e94ac997f62f9a563cac90aa22b1a91dc54f0aae274291cc54f12912b162a78557158948de2b3856913bd48d62a789f6a3d347a41b68379124548ce80f8196840f081c4904ae18aae2b82918c23d1ae948be081819a95c3153c570522d86da25e2915ce2509422e62181c067060548a67a283f6a44f3edc210522585ee3db290dd21b1355149629289b0a4470384260522189aa377290fc37712dd460626a9180a43b135436345258a4a278290dc529139d2bb609b822d06a12b8e571855115d9486637e87010dca150a90bc5690e1148565ed921380a206625f1c54f0aae2f8a908c2fd0d3d483e32f8f5ea41b07b42ff520b85da0e3256dc5570ab22b6a56fcae30aba2b7a82dd1cb20b64592904c7ff0fb217a28cdc5b30bad2ee68cd8bb897b706540cc80fd015d2eee00e803107e92ee65dd85590a9e2ee25ddcbbb0aa62f6a822c6cb0b6641125c6cb810ab22e32903c5310a6626c28a4c5b9043217625c8cbe70a6a2e4259ccb390a5e2c8257dcf391bdd2b969038b6e95ab2b5456c8afb0a5e2b9256ad20922922b52904cad70a662b8a903c53516a9481659785331631480e86789b8a4030dec1be8926a3ff27fc4dc852f13b546ee1bc893aa29746ec8a5507d8116024406480d720f92fc6255895697cb189449c4bd986820e32291cbd90a4647b44ed4bd997b247fc5f84bd997b22f942968b8ca3ff149c2998b949e430b9c7904bf1974e14945f84b3d8da61b6436a8b3ca3fb0cd409d834e95d747f457a856515d547f62b4856715cd47ee4b0852b12b946fe8fa91bea3f340dc1dc51f78a8e13928fac5590a9e2b728f9c38f0722023c1a051f1811a023c1c851ef894238028f6c52b0a6a26b2671c0c901a607846714173868200cc0b9838e868726c429689e086830d041a18032a3d702340458198a3d325bc1b78926a3cf07840cb51bba376479a89ed13d0e2946ee1d391bb06da260a8f3d1bb134947960ca819901fa07828f1c97b06da26728f0c58709421c4a8efc38d0c821b1a8e6d1cd13d947761b8855912e5476e1b8897aa3b306341c751d78a9e15644e051d58da6199c30687eaa3a71bc412885b30bf5474632c8f5ea39f125426251cd8aa6) (ReplayFast.packedGroup 6 0x309460d8c69185e316408a835b0782311c12a825f18be30fc01f81e9056a00543b0820e98bf023c62c808b18360a2410f8c5f0566225261ec8f50de246dc80b4c2b91ea00640478029011a0d1c9b086f1235246dc45c888d046a082461f8c2b070e30f29b0c34711ea006401488b106da23048f891f31172223411a839d041230fa8f9d1f11fd205a28dbc2510bfe1b0c1b25017911a188c4674c5b811e023480b4c318dd216ec9b048ad915a388c0468c31011e316c010802b0032319c8f98387117122b6456887d21b723d430488ce915b23e406a8029204e09744568c4b06ae319a7ffc65f1ffd174e32f85d296970fac86d900694572dbc2ad8a2e945328ac2aa8551145128ae515855f16952dde8db855b0aaa2dda9bec08f01223cca153c1f32026014c153537b8b2e06940e553799d42066a9bbcdd90b994dd62288646a6e7127c78d4cf599ea05a29b8c55d13554dbe494861f12694db61be8932a6d70df449a53698a66255a97cc1d70b4d49ce393806aa437486c9398a009c7f03e471f52bd8cae16ec32442a7854e0aac119522ba5f244cc3544e25a4562e6495e8e24a6cf0c4c16a536589fe38229b1c9130aaa27b29b0c6830bf13d9600e8f64a6bf0cdc1a6535d86f626729add1db12c14d661f584e4a55f4abc019535791963e2c1da83b32577128495d45838dd6160c38a535583760e3a760c6e90d0617ea613c05900b6017c61340fba64e09dc7604045808a03ea9a9c04f203d4d4644c8539071301542724331873a0cc41c44fcb8b763f2a9a7c65f0bb54d3630286670db61faa9a5c6751fa94d261ab9342a68f023c17a8680a68b241c48d837512094d0e1738244a6831af459c533f8bc64c1299ec2af070a0ab2922c5e305ce3b428eac6ef248a4bbc0195141891645026b1c491083d35566b1828304fa09c46aa4d63a3aa098c13a8d62a3ab35741348d5899e709441494aab87b61722437c5a50216169a436c5e30bca33ca435c86d10de21ac8ea8868954b0a341d846118c224cf45558aa70c1a2a92555c6070c322aaa99ec6150c42189c60346118c222a44554861b155d18463088bb52677188c60546118c52184299cc0e500520952993c03b264d4cde1428072a66b00ec03653339dfa11a2998c26b1f9d4cbe01583f6a65b07ec156532b83423a32678c433086a33c2994c3c907ed3b0676082fea64f09dc0355325821a130a991c0cd01c2130a990c01b26354c7e017801b0caa194c1fb438b86620e2a98ec1bd02bd38fe16f8e3f20793aae0f482b11d554c6e01783f69e9f32846498c9519363d3c64e5319806200bc1a28f449dff068477f81489acb0b641824cfd86ae33f23cec35b1ac91cd63ce8734a62f041c03f53158cae3d7a575caeb12c14c4e0fa82f304a94c4608b87fb02b147968f281b503294a4e08f9292a61f011c0a14f7782be05740668f76a61b125c1e58420a61708c478b93098666014c1a753078bc242343b687dd0c61084e2f1821308114c167f08409260700340098ebaa60326640e1890ea5ff269c50081c312394b5632992d48bab16cc2ea4673891a19ca97ecea105214bee08b815ca5f30bdc12d5153a2a63fb2257c47b095d4bde02b8236a5eb08948c5d18b06994bce12780e4a5e30cd436352ef8b7a10542ff494f827638aa4a2c945129d411e3679046a5db19547af488b8cce222a3e8c69d0fa21722975c33306c94ba630c83dd0a66173c6ec9162a5cf199c8a187d122b940b681692e586ae3a1a445c88b205d4b8e2dd85faa5c308947d34e878e163a1c8a152df80ae4a3a787c06323e6047c0194edf81f23c3a58cc0591dbd2c5e58b854f16314b7671a8258a5b70a2c0f68254a1e7116c87947478912423a3a1c47d09e6423a097c7470e8604ba96cc08f05e6039296bc4830782101a7aec1af1eb949de083859d24ed4b562da8648a5a720941b6882ca5a303c40374d6586b23592746c0ef038a3a340364d07885236b2407c35906ae341a3ebd02f1bb223da130c5b11016203440787cf0fae1c9413052cf8bea38b2950ce2b046940b636d902ca07b0b7c81e43a583520e92761c35b1d853f2e32892a094af02a47e54a4b94ae292a803c65f200d451608b9144a0cb00c48324e4d85d63932109c27d042539a602d8e689fa7068c7e952cd86ae441a965c2dd0e7e1dfc76d52c9887600f40364fcf8ed21cac035800504813bbe777842f1c161fcc00880031f9d41c6042907086130c5c18480e4a58f015470e8140a58b087c1a6468f8dd21a3c38943f580aa0fd2961c339069d1a060858e9a8cff19fc34052c1843e07ca95fc7130e2a4af61da83b325770bc483652b98e260bc43b14807900e22d295bc95b06fa24b2301c6491bb6180a95ac08b012211d2858d0d118f242c464752b382aa146c5a98518a563371c6db843519194abe93c9280a55b1af435f8128a55716cc69e4d8586f6208a69ec6f104a2472207dc0fb015d34ee69d8d85075e34f28d6d1ad16ce15745b652a98aa215744695271909614d441a521d8d861aec1b34bf38da62fca900c5f30d8d2e360eb819a92db0e5c4b64b85971a155c2ae8b84962b1bc42ff4ae5962a2b92829c4d302f92fe60d9817c97d3066c0cb811920a52dfe02a814296f32de45f48bf8967f2cfc5bf51bb811a05f406c803297eb1bcc90e46df8dbe)) (q (ReplayFast.packedGroup 6 0x17143f881ed254131660818c4908fa313420484070bc613bc27984f11936324c65682f7036a128465c4c4d802a040c624806108fa1e943d38e831c16391c3da8c5918be327c6268c4e98bf040c03082f12576039478d8cad194206cc649904d06b23d7262cce830f6a1e9c7238103189211f42508cad0b26313c64f807b1cb6326412f828d1936314e9668ca0989f03e434d84b28e872cec658869b189203e43a184a1093632b465384f1095e37d496b4743967632c434d80150206312403080f908fa1d0c3d38e831c8e1ed42598c4d8b2632b40db80e505ae0bd417b8c9d193607ac2f1826d04811d0e1de8103189211f43a1908f0812324c27785e3036a32e417b8c9a989310bc2118c1718873cf46514c3f8112329c0438c9d1676190c6584c3d81c64b6c0688491091e12546528ca71962426c64f8caf0782326434b82791e2a30ee2ef8ca3007e109c8218c35a32a18c2617c28700e130b602e87411d761ebc009844e9857021c8664c2586ae328260dc26d195d306659d8cae97fb03e4174826b085e4502468c4651945218e2f088d10002002c4314beb811211ec7784b7d9d86324a5b9cee919252d4664a81a919412d3613b8c9896771a6416f80f9085a11f47e487df0f622cea5a2cc9f0d32097c07c842f195e2cfc3bf8edb19412cfe3d3872d2086001c0374b3b9dbe15642594b33860a2c461d78c96960b378c60b4abf85d6120420c841b09de143c28285dd195a32ac38381b10ce215cc3cc87e2957b3c2c28f4ab9957231e42178daa9573108c2148c88956f47fc55acbeb240e14d44e94ab3869a38ac542c05302812986530855517f929e659d8b7d072a2d424c8c99116220e745a2499187320e5c582496d8a0613ec363450d8a1a2ad455c839d157d14365598ab7072a2af2283c5070a1a38d247ec8ad1322269a47ac8f504b522b6456898491f72a1459f48f981de071247ad0e9053123ce28986c691e3055c379851891db17d483548e9939625641bd899491cf417c674445f91ce33b422f8ca891cf118c22d8ca691c703cc7ac84ae91c3055c80748dd87562a0246dc49f259e17d4018842091af13cc0a748d588fa166c21584b291a7007c20d47b388b612bc3d987ad089912be22d84ae91a30ba41398ef09183012c72d48bb85ca19ba45cc67525c522c64588d59050e30ea458c27b04fa3152407c80f11e522b64b6896e91570e6453c48a196662d341ca8b72913f10bc2118c7a81d734d46ce8d231a9e03ac66c489d887236ca44ac8ab07e5224e3288f5e9123133c8d7488f827647aa14ec0d501920a5414e8296911b0dec44e48818cbe223200ad37d11020054047884f1f96181c42a488d87d64ad2440c01510b6189441a487f90fe23542a788d290ff154c2ac88e690fb36144184875a55223742a988d090cf1964802402191d215544334015802a23b400a80210a9e23c200ac0150056009c00c80291c46421a14ec21f0651008600a80d70056008429e84188043008467088db0aa623b20b3c6571121008647d937d10e900560b38021002a409c1998e39053a436c47c483b98b620ec0b4401590fe21f406a8167053a00a412e8021002a01a414a822521b521fe14e887d11f10a76711829c90f302440479084853f1afc36185f8853b0054010816710f2316c045808f053a087c7c0429d90e222c445c805901aa0324048808b011e02340b4889511820e5443f88fb06520bf46968d7b1b02332c6c18d0b053e0a7424183c101d200dc873487f811e3f2a43cc6f1236d21de128829690eb339447a4167802a008442f8e2301aa409c03480190052097414b829502ce0c549be823682cf409c85b816700d20354014825d052e0a5406b80c90122023c3488329058e192a38dc43521b9059e81391f2804300540b39027004114ee06b80d30a7e14ec2c340218e36023c04690b70dfa1afc3728393050e034c06b858f004e058406a802101924ce443c8875111e21dc440887f072a455238dd02723e2388c0c34167802a0a1c446416582ca059c38d47c58cbe41f2049c5e3190900569be809300291f0e35f912c8aeb40a437e409381923e5201fcc990b8e328a00ac03f002a024c81388f8812700fc0498609204e233a049d02711e900fe00a88ad113e15d401f85e30dfa23e201fc0d50052097406b808f011a310c61680930d221d843618c47007e0e4c1c388b311420e6445d409381aa00a412e8091189a120c0458c19011a30b40478c4300be315c2ef864b0cae195444988d70f8602540498e59188d15d62ba85e30f8915d62ba87c5a16e23e23e1c08d185a034c013811502b2308a2bac0d5005209742ba8871184515d606a802904ba02446268483011630640468c2d011e310c382805f01ae034c08a857518a6311c3e184ef09e631442c3859d0b3e313c61a80ed030639623e1c02b003220d43048431084e23d44708c51189214ec1fc4575811a30b40d38091189a0f04241802b003213d42a685750f8a1f0c74187ad080e112c213845907ee312244fc0d5005209740698027113e1b8437588f902c2238c2f185df1846315c27a870f18a5227e35d876181ae0354048808f2105083e27183f8802b388c00a40819d06102201fd1f119e9005661888fd115a017c06a8091011602040478029011a30ac44f9123117230f44588871073a) (ReplayFast.packedGroup 6 0x385477c46338c5e32bc79e8ca3087a040c7728dfd007e007c7d4919b136518be79e8caf193632c42f090f704be328c319862f195610f437c86350fb639749a48ca08c5f32c43198ca3195e326c2f090f704be3cb464c803f1f7e423421c876d19521f742d1862f0dee4362319cca3195e326c2f090f704be040c34986950d2e32a464f828f193200fc846876d0f521f743198cab1996168c6568deb091a329421383bd19c118ce21e86f90c653efe64c803f260d3e5600f8e5a9887007c6fe45c78b8e310a7c0c68119621a5c61d41479e7a01ec8cd8ca11e7a01ec657803f193209f46518105028e3e546528f811bfe01fc277801f051a38246ef836308e2117c5954f95995e3cf46518489077a084c2138ca9248a4c5c1468c9a9f0332bc03d8c9904fa04147c0807f0e9a0a34723910719353de68108ca68f371104334c41b0786328a17fc1ad05ba0ea43cd8c1701e23c941408c9b1cea1e543bf83a3073e0bfc1828705070a0abc3498ddb193a021c73b84790cd232c417b85f50d211e6e1d482dd05f206b40818ccb1e7a3b946fe807f195a328c64c8019003e1e6c3c88f7907460384383841b196217d4149479b9cde1e6c7c084ef1c12377c6538ca9195e0efc8794f81835a053a7bcc06705f20b741d483a30e0e32c424f8fa901ca093c1494f59893e040c030808f05ea32840728f1b05ce06740d98c93192a0d746b4874d0f2a1dfc723911f193207bc03d8c9f04d20ea412283a3073e177438283850d220ab434982af060135a66b484ef1bfe007c8e34f0b9ef2324a55fccb10d32120407c85dd05ae038c2778abf1926016c0d68f0519360bcc64e90730cdb1f243364f05835a016c1ae8ee91d0a3a2c747800f048d3ba6004800b21552afe20a8abe9dc30b5c1778c9b194207ac1ae8edf848e1d2c6b44ed78d323b82761ccb101c6122c65284150b764162738c4c5195139660828c170076042464b810d1952039c06781a11cb2326c761847b08fa39c46538ca504ae0974986825f06aa13bc0358e4b029d3b0e0738105182e042464b8e591936021c0678ed7194a3b0c12b825f1cca0b8c6504ed78212325c0828c17034201640868ca901ce10bc99a872919da3282761c03101a2106a738cc1108f611f423f8ca7194a32b4283930c9cb306841708f249ca705646494e279956389c37c893a9c03143c6564df788fe3b5a6facf25193537ce3b48e0b06b6053a6f1c0110026052c3a582409b0b1e943d38e0b1c8e052c6c1c00f04811ec63da87b11cde4a2a6c0c061020a03921d0c70506aa0e1465083ab074135ee2178433195216746554d4f870a34d60bf81749a5b068c16e87e09a1710d414384091e0a01ca67ac3ab0346021c17180c71ca61e4c0bf8f43073e32541c2817499db021c1718e8499d33d148244ce580ca3044993806b193200d40f6803d00663d146514ce18812410c2ee85e31962326c146903f1c59332e79e8ca30b3e332c652810319c232a403f8ee504be32642e38cae99c349dc6fb91a521b1332e81d84ff1c46151a65cc19d0342067c6498c950a02047c0ad4c85837a056a634c1a31941317e2168cae98b30ebc0e54c4d8bc632ba61fc03b197d2e5e0f68c9914c640fa532cc9d1932327c16682b114c9298e608801d006207e40fb8b9703ea08040688103020e041464f82cd14c5299613c8a6494c707d464e82b1195632a464b859b0062304420c85070b5632bc13c8a62972f25b420c80d11cb51fae0f6828b04ad09d613a8b970f821faa5cbcb970f491fae61f8c9b0fd6305c0788433264e1c9c3a2814d029e004406184068fd71fac23e842b01f2101c0068e71192e14dc65747eb80ca32a462680c30916120c244814f1962329c656874d05ee02443ca877f0f161d246508c9707520e8c70b83831d921b4c3f54c4da11e328c657843125ae37846534c3f85b60d6c88f8769172f382c3a1c14f0c6306b4650462d8b3e38022e3c3bd189211f400a862d0426171c64f80f90d361d0c2f18c9b05ee18c42038b970936329c2578ffb21e52e5e08180611e36039464981b7233118c62e38043077a1e843af90f3194e1ea439787a70f8e312461a8c170c5a084c24d8c9f0d362e5c3184c3581e601ba5cbc5df1962178c64d82f700ca1ea43978e83002a11f402f80f91fae30fc60b810301ca067474287c185ba32823a1cc350811084e3168f3d19460ef40818c4908fa01ec64c803f008609f41098c9b051a396c00e8e2d233624d2316cf3d19460ef46588b3b0d2a327c03d8b97193114de08180610a6e328c1de87430c5a327c0248c990f8232c434a8b9784fa30ea3e0c03f1932328c1de83ff0a420054624847d05e24aec65684f1080e1e843af90f3194e126c31f8f1b0bae145c5cb4537802a040c624806108fa017c025862d001a004c1e08ca718b2313424d8c690bc6100c64d82f701ca06740db8cad1942164c6f98c9f18be1d3c37c87c10a6d31a60818c4900c211f420684ef09e613c46498cad036a01f49498cb92576097c64a82f7193e32840d48c9b01f2425262cc04b0a42312423e83ff19622cec2ef8c9f0df2316420684ef09e613c46498cad263a01f4714828d0bfa282a62cc6950bbe040c3d387c71f263efa316cc4918b232c459d85df20861a5464f87a70f8e3efc37c825f04e209f43168c9b1932)))) (q (q (q (ReplayFast.packedGroup 6 0x6f40db8c930ece325a665ccaf1cb64224024919b007e24d2492c393124930f6245848d090e329461dccad26ca329a3afce4d193d0e9627a840c816b097c0ce8ca105d602d4021828d192e32bc64f83ad0d2e03d41ac83050ef61ddc737878f1cc20e8c64a87070ebd02d6650825f182e0e940008009016a01ac5cbc7270e8a3f1a1d2cc1719420bac3ee8c97036606dc64a8cad091a0e9401d8c9905121d440788c9e874b06dc6568707091a06cc8268c9505d6097c02d819d01c2033473180f101e6327c6548caf06b23f1c3a68e0b0f2a1cac1d28e4900e232741c2844903ea4a5465583151e51235e1ac8ca08fbb32bc3b3cc17050e32841ac87671962305c077819d0fba326401d8f0900d6325439381bb0e8a32b40a784ef09ea23b465247dd8ece32c460b80ef1942235c65284350fba01cc656872703761d1446cce6119291d7e0dd8cac81f7305c1428ca1075a0b74077875f193200ec07d82b1193a37545ba8ca50bba190c65f8ca68ecf305c0778767192a06ec3a3828719420d646508cad0e0e03bc0ce8e750f2a3ae246bc75f06aa305c07781bf03da32840ce85f5259e2a7c12f8c9f076239d41d689a10efe1e2c1c1860d1db51f76077819d019a037c21a84f509121e8c77782eb05ba0b8c6548cb1193e327435182890fb70af4193476799421d1c3b38ca509161d423b3c0e10cca1d9c01881f903ea41623b3c11519421d1c60b87510902121c6548ca70ece326401d827f06b23c223b8c69706091d9e1e5819d01c2036400a8c1718221d7c1aa90791946015c6f6928f24f217bc94084188ebf06fc65087f1193e0ec41d6835912dd1d4608a8085033a0d64734474785d6328237ccf73194518ce02c82e90bc23aec3f0800524e518be72d8c168b8f127c2104537802a328416e82eb0a6d166616c82e50a6f327c658810d092a3bb2278c105051a0bbc12b8e5b195e0124025919b0096012401f8c99051a09f449a444b88fa00ec2238c350e5e1ee4079844b19621a54780444b88fa00ec2238c350e4e1e7c24d84a1194e32b41e092d709ea13bc64980e10076111c61a87270f561d440ad92930222325465081a90a9a05b42b0844a87c703cc9bd4301877e113217fc695195d090e65183bd187507a61468c19193d03e62168c4e80f3017c0218c97034211f407b807919360d641d581e9048639bc3ac80f88487010c64b81a100be053c0a484f50012413465680c7011a06ec16e82eb193e32c40828f1883d3010c64b80f703421d6c07cc599039501e61ac81e704c60b9c11f87691d1e382c74280090291010e0818caf001e328407c8ca503d243dc1458c990b8e32a40218f3d194600fc2138243195630f42d180790982006c9a78f31163609d61ac8c928487003c87b828b19323cf465180f9194a010c0f48caf0b8e32a465080150206018478583590485010e79e800f21ee093407c8ca503d232bc1458c990b8e32a41468c9f002a018465183bd0086324c0da8f808087003c87b828b1932328c02180f9194a0ef46578427007e01840f485c7195200541268749195a122465081b106aa0a3464f83a905ba040c12184f51956101c2d187a10f4a1d7c3c983e30746116438384c1092a32c2121c1ad09e6235c13a874f193e1ea417787470e9232b207cc0f903d3097c657810304fa051e7a38c9881f3003c07c8f1d193d03e60818caf002a003c07c814719623cf46508697048643dc1d481e8848732bc658869705ba0be46518479093a124424b8cad19521ab4653847108be06c421c808911b23b5a0f4c00f0516326465082dd036a32bc00a810300c2039496c824d193a3f3415881e9192a0c043b882a0828f0bdc9b940f9801e328465780150206324c07c8cad036e332c24e8cab1dda327c0a3835907523b220a3c00f00c2040c0db8caf002a039417b8cb11dda327c16b8ca10f0e1dec3c287450f1e06dc0d6835907520e8c81e814f0e0a32a427785a10b1903e60078ca1192606b407c8cb105d61c1c87b828d028e327c3c2835907521e3c1d142139f2a379207cc00f01f21d343c58147172e4b3a0a3c00f194232bc1468c9f06b20ea417f8ec9195503e60078ca1195e0054081806105ee127c07281b3192a0d646b4400f995e040c64d90f704be18bc2788cab1e7a332c656800f194a3d646ff8ee5193a007c01a8c99007e07ac7d491c70bba14143918c930eca1c7c10882b1193e0d6c0a3400f89e232ac6658cad1e7a328c31790f704be326c6578015020601842f18427077a122420487a71d06391c3da8723193a0bd40078c93036a3c6c340849b1952329c1098c9f01f21a6c257400f993643dc12f8caf0bc613c46558f3d1946109c1de8ccb195a122420487a71c8e1e94705835b0486003c7ae44f18c5e43dc12f8c9b195e005408180611e7a328c21e8537195212543198ca5077a13c464e82f519421d2478d8cad192612241ae924489e3326c6578633194a178c317853719523cf4651843d21ee097c00a810300c21be406f8ca10fb61c8c649876d0f52448427784f102be4a4c6568355192a3e8c1d387668fb70d7477c876d0f5213cc89046f9853612543ed86808a6f18bc87b825f193632bc00a810300c214dc652849f1eb2327437c80e50fb73c6c0d98f4e8df318bc87b825f193632bc1788ca1193e03e434d83572132) (ReplayFast.packedGroup 6 0x325482682e706ba02147344345816a326c0668ee500fe326412f91068423328406c8ca902ca325c23e80f7016a326c1738c4d1e09059606c8ca908fa02d464d800f036606dc60b8c95195a328407984f51011036605a8c9b195e09c41088165193e036460b80b5193601ec6298c988423036460b8043192e02d464d819d01c230443b48e0b0f121e4c1088c9308ca0d6c6568149029e044427784f519420d8c65282e707560e7c20f8ddf07460e041c28031079a1c1c1a383451f7632c2108c0b51936328417381b9192a036460b8165193e01ec64c81e70ed21e4c3b2871f195e010c64b819d019a037c78a8dfd06ae0eac3bc803f003a00d41cf8c9d267a08420b2c0b501b2305c2f5816505f20a4a2f5c0cd1dc911963388ca082cb1d4406cccaf016a326c13980d901de325c0da81b319263254650835d02ca3ab43a68e0b000a391c395875f0bba4d0a101c6a30989036610180b5193609cc0ce80d9194a178c21a930506830b9c65040d988ca329c04480b5193609cc6708cad0406067407080d901a630443198cb11a1632ac44a8ebd1d8a01ac6518c99006a00147b983c31bda1bbc27d85dd0bd61b1c75d909506820b8464f90691939225604480b5112a326a685c0b5193609cc6708cad089201cc44ac7290f17351c6504465879602d464d827301c2408470785dd08ca328c01e844100de1c9c72e8723193a16ec32185fa88cb382481080e1019a119491184c3113219442dd8894840702d464d827301c2033405d878b196233846568489090a329465382030882408465184650cea130a101c78b196202ec6708cad091232941018efa99c302d464d819d037a324c3008ca08f1702ec06280b5193606742468cad037a2dcc65042039cba031405a8c9b040617743918245193a1e2c665cc9311b30d74650478b837a32b424287678c86329a101c0bb016a326c0ce8ca1040632b40de86011925080e2428f7882a7110421a8ca3194a17d46f640b582a606743c58745016a327c1468caf182e338402c8203194232b439587290eb6236464b80ef0756072c3b383e30b22324c65481b9192a021449286a319621d1c2468e84924b038406684c491b306d413a8164816b02d4078c0f501e21f7664b8043182d02d605a81158752328205ac78b0e8a06743ee877b0efa1ca43ad8203182e010c64b8caf0396045405a8ca4822b16440218c9705f2067407080cd19420ec43388cad0b2e0454654876f8d261312338c1bd0376324c8268fc6822b017c244882f259502d62c88153195e1e2c3ef811511b217742fa876f196202d464981bd194232b4383848d05be19c246cc0e101be0974018841a8fbb0be408a81531c9a1f7446c8ca5053207b43998caf041632c246cc7dd182e080c3948059022a067406f8ca105ba23648748caf0bba338465684891d0a003468548d985f20a640a947dd8f1604540a98e4d00860a2c64b8caf1932082c65887dd193a3754652805f1942190c6538089090634b23c5c153033a1c9c3ab87770406305c021828d192e327c1d780f5039616443c5482b993a1f7616c82b11cbd1e2e7268153195e0a3464f8043192e1dbc3b8ce1719411dbe07080cd0d261a6c738420b85be1dc2101ccaf02a639341018c9f0512326401d875f21ea01c464b8435036a329464985f5016a32c2101c11502a6038406f80f11fae4cdc9938ca3089210d464c8cab194a43a42fa8f731962141405a8c92822b054c1288115182e080c1448c9f195e03c43b787271fae4cdc6518447086a082c654476f822a054c1018caf19c232b460b8289193e03c402c8355033a1e3c3a281651942325c1d882dd07521d9c1d18c9302ae2664417856d1a59080e08a8c1702a609447268c99007632bc3af82030e4d1d7e035807101e6110421a8ca90807328c105cded1949080e6508115193232bc60b803b06aa39340ce874502ca325c07783ab0ece43d4649872b02ae1d6c3c481cb1d920e0c2c8820282cb06d40d988d9192504560a9825106aa3934021828d02ca324c1d88043192e327c1d78caf033a0454277814f0e9a1e2c1c189a10c26264a08ac043192e327c1d780e1022a32540dd83b1195a266427a841f194904560218c97075e03d408a8e611dfe1d342c8878b07063b24101c6f70327151c655416582a60a2c804825106aa010c64b828d193e0ebc07a8c991c9a06740708c1103720ec41af836102ae328464a8193105625544cc8907244e20bc4d082dd194a10142018e411fa6080c105816482a7054c3a8cdeb182d0a86383893c82a7054c3a881b5192e03bc02c81bd195a06e464a8ca11c9a067406680df00d61c9c395872d0e521dbc3ad87890efe1d7c12a931303ca07b464e8c991c1a33b41508c9f091a11fc157832719621a8c654475f8ea206d464b81bd195a3284726819d06aa055c49783ab07060e040e583470ad2232c94341538ea2037c06c80d3182200ec01e8c99194607b412b82550de20d7c0a98ce88ea337ac6498c170fba325c65081b7195a06cc64a8e4d01be249412b8255199617741aa8cb11cc21234175874d0ea21e543e480f10ebd249664b8ca10366325472681f703ea249464e4eb981c203348728e5a9c9b35a412f8deb819a01fa6f2c283193d35a66578287182d332e06f8257195e4b3c65280cd1996305c21a892899c3)) (q (ReplayFast.packedGroup 6 0xb8e0138023001e03940d5819f195a325c82b906d16890b860168c1105ae0d143a38cb105c209741718c930242048c17242e38222237401382d70046003c3a38cb1005a0d14170825d0d0a039465786830bba0b8c65280c501721d3c70587a90e5617b421683a5081a3c0c65645ed995204340838c9f182e10d499b42e18e8e32c41718ca5068a03140888027001e30441aa833f14ca17742f686830d0a0b9465792810246324c2c78cad1eba200c3a78ca70f52190c1d28c9d085a0b846544a658e8e32c41a282d7005a095c2cc800f153e0a3464c8c17195e004429b8ca891b7329412e82550fe2177412f84311932305c61f8cae912b00bc01687330bea18fc19f88da85c72254650833f068a00bc60882eb05c632c464e85f50c82236e94085c6912b0d1401687330e8e32c2336c803192516663e08c9e85cb17b490042e18b320b8464d4265805a003c729848101e6177402d863104ca326c0fa8c9d195e021c17286950cda1cfa132c63101e60794014800f05d222540438089193a329c17681ef092e32646c08c1704ca090472e87271d892256174805b090203cc0f28e851d1e0d6c12343a185d213d42f28ede8627120424584871952329465380910fe9054e64b80e7193e01a408781a106aa003c14083af1cea1e541d083130292382c395807302a632ba189c1a10222000c8268d351d65004617b803b04be03cc0078caf002a111c46d806f1dda1c9c3958109063e0c4c3c7879f0e8a1d6c64b8a651926068446e8011112a39643488c9d1bb60e845ba4a65992e03cc0078c111942068c1d583e31d7e072c6568cab0b2214042c687050e1e29941aa83a10746376c1718c9c94cb0bdc7ce802d0242048c84b825c91bb3f1c650486d835a1ca402d80f319da327404787270f3e003c004801100061f8417382dd1936327c4368c17112a41ec54f825f193232bc46d8eed11aa042464b48db893e112c65248d58e561d6c0d683ab1f5a156c0e548958bba17d43f38ca490db07d427847dd835a016c07987b10fba1c9c394879f0e8a053c0a484ef001200443b78cb111b6329423e87e719da177483d8c9c8fbb03cc05ec0bd00d91ec60d6805b01e6000400380030076052464c874f1cde2a7c3d485dd0fce32942fa8cb10edf12041758e848ebf09ac9684751893e003c1788d810e3f005465746a381e6326c65281e721161db43dc8043192e0bfc46a467185e23a6a319c0ef00d911963b68e5d0f521c9c204800700e110c614685fc861f06c465042cd995e112c64c42678926041c1338cab0b3a13140dc8ca50086325c030800f195e005407282cd1962177c2188c9f1dda0c3c1868c9b0bfa328413888dc886332bc1668493020e099c655859d098a49dc32d82f90d510b360308493020e003c00a80e504ce32ac2ce84c50086325c65c81b9194a0bdc17a867f193632742c680f70bc61c8c27785011be6324a133c107092606e46528043192e01840078caf002a10c40728267193e03d416682f705ea328464d8c9d03460eb407b85e30e461da4747875b0ef6072c6b285910edd0b3664f8caf020e32946588697059a37a47a38c9904f2090a166ccaf194a32c42ef8c9f00c2041c007801501ca119496c828b049e32741668c9905622b02232c73d0525099e0308493020e003c657801501ca32940218c971dda0bc464d8ca110da17f407b8a8d06160eac5af41b9995e06e41e583c31946099c654847108be10e44d442678372041c62141b9893a010c64b8061001e2d4c20c84ef09fe143c6558c930372326c2fa8cb1195e00540de82671952041c979846484cf120413341bd801e0b5c16f81bc88cb32bc00a8061001e041c6f48f4725b23bb48cd803f14c9099e0d0805b01e6166c34a84430f6212ca0dcccaf0086325c07b81b8837b360464f41b996a6177424e841909de143c64981a1194205961ae8ea7268503de133826d193201ec64f40d99c8e34aa007c0f7182e003c06c8ca9019a37f40258ca3087232ba07bc00f01b232a405ec447195d02d67828ca0801f0364654800f08f6329c23f8cad02ca329405a9365195502d605a8c9b01b232a4007847f195a32840de8c9306ba06dc64b81bb209a03cc2cd83ab1dfd003e65080d9195203cc23280f7182e02f40078c97016a326c02e819d05ce031c3ad81b9192606f465685970bd70eac0e541b9816a326c06c8ca901e602f40ce82e702ca32941ae8f051cce13bc12f8eb8817b036465480f302ca329405a8c9b01c2022404280bd194e32541e581b91926328478284ef083103de06c8ca901e602d464d80f7010a00040048c950372324c65091271f8503de05a8c9b0682036465480f308ca02d464d819d1de5003e06c8ca901e602d464d819d001e06d460b8c9322b23282079c0f301ee1f72232c5dd08ca305c0b28ca501c20334621841a88cb17740b28ca5016a326c0ce80e108ca106c81083c3194e328c044803d04de2c62232c0b5068b0d0464d4165816a326c0b28c9319420b9c06c8ca9036a325c07b8345182e10bc23e846504de1c62232c0b5189a326a1a2c0b51936017406c8ca902ca324c0da8c9701ee11f40dc8c95010a067465082e71d0a3a3c74180cd068a37f41aa804b1eee328c277821188463e1a0b2c0d9195211f405a8c9b033a059464b80f7042213d465681bb1942) (ReplayFast.packedGroup 6 0xb8c20d411f82da048465882f1193e0bdc64d826919420bd464e8f9102da048465882f71936047c64a8ca105ea32741c381eb05c21442090c16d0242327c17682ef1942327464d81230eca06a42ee83571a5506a6091876502da048464f82ef193632841768c9d035232941ab8804835305b40718f2a8247047c64a816d0242327c65082ed193a0e1c1778c9b03d60b84227412182da038c0918121005e00b460881a9193606ac652839305c610840aa8258872706ac65281a9193605b4071802f049e106a0d5c393182e0a0402c811f192a328407881ab010a0b84245873f0efe0ea4078820b195d0e4e08f8c9502da06a464d8ca105e632741c381210726033c00d8f931942010c64b83ad01e20be47558c9905160ec453b41a982da033c00d81a90a27097c135862e835303c40d5816d01c6047c64a8085005e06a4656848d0a26305c2b98ca51efe03c487d8ca08ae703c42f28c87193230642b8c73d1951144e0d5805d023e325404282e11d0a3a0c39f8e47001e144c65285e52116399c0098355081e13bc0af45138356047c64a808505c205b4071800f0a263df46578505089232aa289cef116321774182c03d0cd106a601783050902122c65481a919490c160788ca10356047c64a808502da038c0178f6b194a179487d41ab823e2d420d4c50f1bbd05b60b68ca082df11e424f84a1093632946568305194d05b60d58c9b00ba047c64a808505c206a40b681c102de11e424f84a109361d046528cad194e1ebc182c54d1c2105be0b681c1023e32540d481ab19360214091812105c2009c0078c1102de17747dd8ca5195e10c42898c9d060a190c6568ca709121534616451385c207ac1c387230a231d94227ce6b054910c6007826d04e6327c6c08c16860b190418286c682df00bc0b6816f0382047c64a81ab1936048409180270046003c072843100ba003c60883050d8e19042b843058e1e14442c7416f82da070408f8c95010a0b840d481ab1936017401781210246009c011800f01ca10c43a087af060a1d540888c11195a15cc653854d02de0e1c64e86410d8e113c1e08ca50a26171a2b9cc9500ba190c2b8ce95193910c66088431195a12242428ca5194e171c31f88f28863003c6088405194a11f465484310906329a218c571097a18fc33b86c70a221632202c50f0b8d0c160b681c1023e32540d481ab19360174042812302420b840178c11018e10c4656830508fa11ec6528ca70a1e3eec9864305805e0484091816d023e32540d4808505c206ac64d805d0382031c0138023001e11e40728431195a1df43b48c111952415c5e38107192e327c60b83ad04d60c143498405194a120c65385710bba1c8c3218c9c8ae31a4431f870f0d8d10166088404886330442448ca5080b3eec7d441c18046009c00780e701e6039424a8ca882db047c64a81a90356326c17081110046009c0078cb1080a039c07980e5195212442498ca5195a1794383816d0fc619ca0b6c0f31952124c656848f194e153405d87550f3205b42b8817f0b2207047098c96880b32c408f8c95035206ac64d805d010a0b8420284310e7e031c7428e470f323a0c46d84ef0ae632942f2840f00263bd22b9c4ef023e32540d4802f0a1e14146568cab0e0e15cc7d88ca891b7047c64a808505c206a40d58c9b00ba10c439f87c9005e236c65688dd0bca107465248dd8e0e0b8433948db8356326c02e811f192a021417081a908621cfc723802f1f4a32942f2835721f6447c60d826f1932327c3d0c07b182d10c6090811f091a122c2438cad194a329c70d930c880b003c20286ef0de2057a202c123024230442dd86c68357048c0908c1103560d8436385bb086232940d58ca102aa0d8408f8c950046009c007840501ce03cc0728ca9091e12542498ca7196232b4388854d0e0e30045f64405805a095c12f8431194a017c08f8c95035632840d48121024630441b086c706aa021417087a119621014654847d0e7e1e5446d83a90756327c64b8a9f051a312464c8c1700762c6246dcf430c823272202c11f192a06ac1aa8ca10862329401682570f4232c412f805f0352055404282e10046009c0078681092a325c07283ab021a041c1d88c171342266420284011c791e8612f805f035202141708023004e00b4007848b0e7e031c3ca877f0eaa1e640f48ca90f42039482b810d192e327c72f83ab1fb60abc7a18385055a32723d0cca9091606a4088848f0926329c656854d0e0e3b4c0b641e98916097c0f48c17085e1c743a3c5df195d10c608f8c9503563284090812318220d843638155005e17bc2e3930d084232c4653849d195a1c442a68edc8357048c090802d182209740d58ca505c717bc2fb86c6835730440918121005a09741728cb10bba095408f8c9505c20ffc1718431182e1e843a381ab195a12642498ca71952236c5a247a1891603cc654848f0926329c6568caf0782153421a84090f421eb4227474798220b942188c171962122c12f85dd010a1d1a218ccb10916017c1ff825f010a010c2188c97193e32bc0cf83af01ea1cfc3bf820a85c730440918121005a09741728cb104aa008c013800f01ca0b8c60b81e9020e32a2171c0270046003c07280e71822048c090802d04ba0b94658848b04aa097c2ee811f192a021417082e30e8f1c741a2c435195d))) (q (q (ReplayFast.packedGroup 6 0x161a0d4c14d023e324c0718123195a02f465281a909de13cc3168caa835305341778c9f01e2047c6498ca1035a0bcc64e808705c20444736414d824632b40638c95024e049408f8c9305c204440168c1102de06ac0a68cb105ca069c12e83550c623a2a0a6c1ab0352048c656816f017a329408f8c93022200b40e08c171dde10bc64b82cd0bba10343d287a91c161cbc1d0825506aa05321d0c0bd194a10bc12f8072859b070460b80bd194a008c013802d04ae097c5a28a9f059a41b20f4c6ed06cd06ae0d48123195a05bc0638c95024e049408f8c9305c204440168c110356305c0218c970342070465882e5034e09741aa8e68838302f4652802d195e13c459d8c9e835702f4652811f192613bc0d48123195a05bc1708111005a070431881aa838302f4652842f024632b4017800f01120004653806d0932115c397858708b21ee42c884ac8357016c73487410e6e0d543d4800704ba17743f341a9824632b40b780bd194a047c6498023004e003c65487490926325c07281a1020e305c0d484ef09e6438c65541a9817a329408f8c9305c2044473687a3011210a46538de1194505be0118027001e039c07980e5092632a2091c16f193602f46528023004e003c65081230352039c07980f11952327c33882ef19621d1c0f441a9994202f46528111023e324c0918f5d0e9e1ea4737816f193606bc27a80c7192a049402d82e1005a3a2c676800d193a103c17985dd034e09746588367201e1bb438388e482df06ac0b78c9f017a32940e08cb10bca06a408f8c93035e13d4170811103d23ba474541a9817a329408f8c9302220bb464e8ca106ba06a47ae41c182de327c08f8c93035e02f465284f505c2044417881c1034e2364745416f823e324c0d780bd194a13d4170811101e205bc6588e6d034f021c0448767193905be078811f192606bc05e8ca509ea0b842f28c1b02d73f84981840e818f05ac1d08cb1018e326c08f8c93034e0b84013800f05e207040b78d811e4a305a0b7c3a11962047c64981a7010a02f4652805b05c211e424d84a1092a1d046538cad19521ea41e084f518be101a0b5c11f1926031c64d835b193e32840b580f1074232c40638c9b023e324c0d38085017a329402d82e10046009c00784d70e721cfc40487ad0f2a13bc27a84f3195a32ac0b780e517c2161c382859f07460eb464b44d7817a329408f8c930046009c007847908fa0394654810720ae305c3908c9682d703c41d08cb1018e326c08f8163255a324c05e8ca5001e038c17a8ca1193a0d740b5848908fa32b4654868b0b1e3a6426b8e928743031c64d811f19260e8464f80f10b8d0e862f680e3017a32940638c9b0bca047c649800f05da327465081eb1dc20d741d084ef09e615cc6568cab01e6438c65445ed817a32940638c9b0bca047c64985ed06b607a22f6c11f1926031c64d85c786b615ce05e8ca50916047c64981a705c202140888e6883d302f4652811f192604440118027001e039c07980e51952124c2478cad1006329a063c0bd194a047c64981110046009c016800f0ae6031c07380f301e232a464f82ef1dda19c45e3825d091e32c46568355194e32bc2ef8802818f058c2b985ed023e324c06382f305de32746508c9f06b205aa063c5c71962021408f8c93034e0b8402d81630ae617b40638e0b017a3294088802d001e097412b835503d23a2c7ae8ca909de13cc6568cab0926438a2e3c11f02c615cc956802d05ee171c12e45ed817a329408f8c930046009c016800f08f2122c244847d196232b465482f70d022f1c12e80e5067e041c0948c1709ae054c5f045738ae632ba2e3c33f06cd05ae05e8ca5023e324c04281a702220b8474584f3195613d4656805b0e7e1e5439c875302d60e1c7a1817f1fa60e9c7938c968ae732840b180bd194a047c6498023004e003c2b982f70382171c23c847d01ca32a482b85ed021a041c64b8727193e1d14730835501f5171e08f80bd02c615cc17b81c11926069c042805b05c204440638e0b024605222b9d2ad053e17e43608128817b02f40918ca08a23124465441ab823e332a0b6c11f1926009c007810d19423bb41ae8c9a817b02f424e8cad023e324c23c81af092232a4079811105c2125c65380891cd102f600d816d19522c1405e8c9f005e106426b84ef0836047c6498111035613fc65681af02a2382c07885dd023e324c1708c112662326c17185f5024a32c464a848d20e106ae05e8c9f01e200bc20c8cab0356382c3958caf08924cda05ec16d195200bc20d84190046009c00780bd021a1fd43388ef71d8505b6017841b0bba106417080f30a2232b427f8cab0372305c2b981ab088a327c3a68e0b02da391c3958c9b00da00141234573805e10642888cad09fe32ac0d58e0b088a1cac227451181e600bc20d85dd0832135c277811f19260b840888c11035e11fc74580851dd2325464d812505c5113e0789337195d05b6013800f182202f417787f5062605b4654427584ea01ba1c9c26b0ebe09d6002823e8357047c649811109de053205ec11f1926044401780bd05de0bb464d8ca1193a106420d84ef0bba345c0d4c74b1a5502f608f8c9305c204440118027001e03943fa8d8101ce04246548c17192e06840a48e691c16000439580bc82db11ec6588895194d048e08f82748243) (ReplayFast.packedGroup 6 0xf0c651803d0796329c81d8cab088a127407981a700dd0bfe00780111dd90a8663480ef06aa016402d800f0542327c17783ab19ea0c4c17f8cb119520c0475f847d08f611fc6558ca5194e32b42fa84ff26190c061438cae85ff043400784790e3e3bb2150c29b05f206fc12f82a0838b0e147ed41bf993a06fc64f8ca1075a0e6c1808c9f19420eb463481bf06aa03c402d800f07620a84128898713420e1c64a817502fe07143ac875d0f0e1dfc17f83828737328464e808d192a46a41c383b111650d861288c9f06c20ebc0df83b113410d860478249049a0ebc140835501e2328416e8301055a0abc72f877b0e521e1c03983830c2632ba180cc6906aa03c402d838506763f6c3c887950e5239d4672836119250bfe1d780f11aca183465742a1993e0ebc14081bf0762249a008ca9f193200ec0848c97021a32a4073805b054244cc5ba825f002232740358caf19623964397844705fe324c3dc8e7d1f3a32b2150ccaf021a32a40848c9706aa2a7c64c80e700b609fc22380730e561d6c3c482a1192632841d58ec907c60b8665582cd9d6a32b2150c0e7021a32a42238a9f193209fc0398109192e00ec46a8ca0822b327c14282a10e561e2403480cf11ea0d5408a8ec88543039c1238c99153e4cdc64f42478076039c319806f192e09dc0848c9e847309ac0788f4c83830d540ac41ab989e32ba0d4cc93035a2dca0d3c7270f5611ec2c48ca320be0c020b7c433087e100a0b6cded1945059602d800f02b1054e5be8c1682a332841d38e56824f016c0078f82817700540788c9f01e632a4007806900e21fd46528435017602e4649812709ea32b45e38065050e326c2f1835b08ca0912093cc93002a03c464f80f31952003c03480710fea329421a80bb016e02e40938cad178e124c0328c9b0862178c6f18d850811049e649801501e2327c0798ca9001e01a403887f5194a10d405d8127029a0e9403285e31935049e21a87a50f52382c39790df000630ba091c01501e2327c0798ca9001e01a403887f5194a02ec0738ca1050e048c64d8065024e19c45e38cb1195a1c5c1504123850e10d42f18465269101c660b80f1193e02ec17882ef05da32c464d8c9d0bc209cc3918071194a10d42324071982e03c464f82ef193609cc1788cb10bc20bb464e87230ed21e4c650807100b6003c0ad81590a1e0d5465687071c923a441c2812280e3324c0788c9f05de326c13982f1196217841768c9d0e46397439387691c1632840798ca9016e05947e384ef000601c422090ff1945053600780e701e632a400a80f1193e19c465887f501ca329424780fb0782329a093c01501e2327c0798ca901ce097c007806505de0a241468eed0ce21fd464c8c17091e32c4652803b194e10d41e080fb0f521cbc03841258752082a091c17d1929047e0ad8c9281f710d482140d9801e019496c8c9d0e5a1dfc39387df00b200540728eed05ee327c6588ca101e20a1434b84871fbe082c1cd88ba818f043433840bd982e02ec06180c5018e1c7c00780bd05e22f1a063c0651be902f664b8c17193e02f405d80c308f2003c07280c7193632841d680d906aa054c07d85910b3a3f9c77f81cb0d22000c3ac85f50e523294678863281f711e4007858a81b303ec65740c78176030c0628f24817b0bdc64d87211941016e0078c11004e008c017811f192602f465280c7192a0494093805b08f2122c244848308fa32c46568ca71952115c31f86c70e1e379c8788c97096a0bdc1788c9b193e32841338721182d016e0638c95023e324c17081110046009c0078123195a06ac06c81511962069c25080e500b632a482b8f1f192e438464f405b81b2048c65681511962069c0b781ab023e324c170811100b6325c0d08e6c80b702f46528c4902a232c40918cad029a010c60b811f19260b8402d81ab01b205bc0d386311ec105360a88cb1029a326c0918cad0046009c12f816d192e010c95d8c1704d6327a0b6c0d9024632b40b781ab017a329408f8c9300363bbc0d4415181b2048c65681ab023e324c0a68c9b02de0b8405e8151194903660d5814d193602f4652811f19260b8406c81c1196205462f280b481b3038c0d5814d193602f4652811f1926044405b80f301e232a464f816d05e20bb40a88cb1193a1d342f280d8838306ac0a68c9b023e324c170811105ea328464e81ad06ba3c1a0d5c123195a02f4652811f1926003c27784f3195606ac079816f1952038c87141ab823e324c3188ca1023e324c277814d19360b84088835d035632c40d38e68835706ac0a68c9b024632b40638c95017a329408f8c9300b60b8401185e503823a147338e831d1e306c1238c9f0026079c78f8409193232a421787a0838302f4652814d193617943328123195a008c013800f010e02244298c9d194e12640728be10c8a45a20d5c14d1936048c65680bd194a003c07181ab010e022464e8ca705ea32c42c786450bca45a442941ab8356327c067814d1936047c649805b05c2006c7428e8f038232c417a8c9d0a263be20e0c0bd194a0b842f28c1b048906ae0a68c9b017a329408f8c9300b60b8417882ed196232742f28087047234aa0d4c07d182d05360918cad029a0bcc64e808705c20bbc64f80f1023e324c02d8ca1035a1f843ab80e30222003c0d48c97075a39b40d684ef1e26)) (q (ReplayFast.packedGroup 6 0x32bc2fa8c9b04da0b6c02e810719521a6c22c405d816a32c43a88c9f093e01e465780150086325c030800f01ca0b5c17b82f519363274650826d03d601742ee82411d1e1dec706814680bb010c64b80b5196232840d182f5193a021c3a88c9f195e0bdc64d826d00ba0b5c0788079016e32a434d8e170ef61ddc74787e11df211ec23f835d194e32b464983cb080902d603c8caf016a17742f085df193632940ba8c990fd6033c07b4175995e02d42ef8ca50bc2326c2ee807902ea033c531825682eb32bc03c80b50bba177c65285e1193603de72d904111a502de0838212816b02dc6548caf016a329403c803f9bd2328c21380791bd2041c6578f47193200fc13e8a8b23362a3205bc0b5194a32bc59d8c9f020a1a5403c807b1182326413e8242816b01e465780b501a2124424b8ca9194e02dc64f80f700f62304651847120be466c01f8439170d03de05a8caf016e327c0ba807901ee410464d41758086325c24e8cad092232a42cb807902ea16a45504175892e329c2488ca901a201e4657807b118200fc238905f23362a6205bc0b5092e329c0448043192e127465681a5092232a42cb8caf0d2a03cc23c80d10cca01e417c82df0d5a02dc44384b10173230482f40b781a201e46578279028d02d665780b51bca02d46578015001e041477680f7193502d66578015001e02d464d80b7193e041477640b78086325c65081a3075a02e46548481016d02e603c9316816f32bc34b82f90cca01e465486ad1112221c71f40b5995e00540de8043192e06e465681a5194202dc64f80f10d2e02d470b40b7837232b46508707195e00540de8061001e041477b8c9d0e461db43cb8672816b0174657801500c2016c3bd87771d1e3f7c120908d194e079464c83cb009200ca03cccaf002a010c64b8061001e097c03c8c9f051e0a3464c8c9b016a02e405b80f31952031c65885e1211a1da43c98ca106ae0eac1d1870704cd02d603c8c9f051a326c1a08caf002a003c03c8c9f016a360423c828d1936097c0218c9700c205d465880c70ea212846548ca5195a10b42f181a5260905d66578015001e01e464f80b51b0211e41468c9b00ba0a3c64c825f0086325c2f0908d1d1e05d474281a5195a124c65c849d19521a8c6554175995e326c2f086650112214c65384970bf902d603c8c9f051a326c12f8caf0086325c16b82f105da32c46508c9d0bc2068c6158481091a099c654407980f232a40838ee5195e05d46588697002a018403c8ca9020e003c05a849101ca03c412f8c99038a326c96c82a319390716657869705ae010c64b85e103ce0904747877b0ee105d6657801500c201e46548107001e02d424880e505f20bdc0e5829281f307140ba40b580f232a408380f104be32bc00a8043192e018402d800f194a03e405a83a51962125407282f705ea326c64e8ca1010e07ac39183ad034642543b484890eb632b40e4817f228e1de464a43a5994a01e4654825f195e1a5c0e58f150485072e03c8570816b01e46548ca501f2164405a40f9820e32bc00a8061001e178c2ef8c9b19620bdc74d40b5994a01e4654810704be32bc00a8061001e03e405a80870112214c64e8ca7091e039496c82f50bf903e62448266816b010c64b8ca1075a0b7402f810701e232bc696877708b2082c34991cf196101e612f8043192e0ebc07c8c93034202d403c8ca4816b32bc34d80f10086325c05a81cb0eba02fe3bf8770816b010c64b8597017d01e605a8c9b01f2324c1458c9900f2328207cc043192e0ebc657869b04be0b846348ca105ba385c1d28781194a1ee423e80f8816b32bc34d825f0086325c02d800f05b602d464982e1089e329422c87810f72424465584431cfa3ee4656445981e2010c599444f85b611f421685e3189e1ed47418e8f1ee902d616d80f104be32bc0218c97034202d4652847d085a4cfa05ac043192e068416d805d195e1a6c078825f016a113c6558ecf08f611fc61d444f816a010c64b81a105b60174657869b01e2110c6fb80bf837232b205ac089194e02fc16d80f11c12408427785dd01691086082807e880f03c462c426784ce32b2201c49b05e236021f1c05b001e056a1d2cc9701e6128c02d800f02b614142878cad0b5611fc42488451ca10b860218c9700b6165c2cd82e084eb11f42118f548383010c64b847d094232b462f85970355049e6528c9b05b603cc23c8c191962126c2508ca7195a317c0938c4d2609049e02d800f034a06bc64b8c930086049c60b92d70f4e1ea4723872f038209d21d0c1a5192d0e6e64f869b094603c424f86ad073607b40fa8c99193a09e4151439b892e329c044849d195a127c658869b08f203c402d825704be0c3c1c38c170086325c1d78e3f154a22fa1c3c44700b2022416f84791dae2c6482f8035078603721c1c1a7195a11fc0798c11153e326401d8383093e125c6588ca7195e111c13f869500de238c393872f19461d143dc83c30966164c655841d09de141427d8503192638d40d7825d06aa053a0d3c49d034e0e0e38f82fe834f40ec6558445093a01646088c9f034e1084277850f0a0e324c22787270e521d141c3838304b90e1e07982f305ee328464e8cb1035a021c3b7438386aa1d0a0d3d03b19561114079803107760f0c1e58ca3194e11ec0d3825f1c5a32c434c87b2834f) (ReplayFast.packedGroup 6 0x2de05b8ca9092600fc60b800f1ce602ec2148d7b11a2130205dc0430102326c16d803f182e09ac0789141196232bc17a85e3193a1c8c3b68e5d0f521c9c20580070ebd02e60218081193600fc0a940b787fe010c0408c9b05b600fc60b826b01e2003c5fe8127085e11f465880b7193a023c17a80e500c6324c318881300b238f205bcca10102326c0f5808708fa00fc60b842f00860b6c13580f100b2016c00780b71d0a3d8474784ef047e0d7408f40b788fa00fc60b842f0086020464d82db04d6016c00781ad192602dc11f876d1cba1c9c3af800702b613bc7da40b781020d5c64d40b5834e32b2040c08105e6327417b8cb1008603c401f8c17195e0a1434b80b50546326205ac04301020bdc6588caf0d2e00fc60b828505e6019402d81ed016a02dc96f8ca308822a3c7e59021151a177c65240b7807e305c1428ca105ee32c4078824f2042329409284350efe2cfa05ac1ed008600fc60b808105e60bdc16b80e301aa019402d8ca701b23f5c651805700660f24327408180ca003c0408ca91ce6329c05b80b5194902de0408ca900ca003c248871f01c902d601f8c17068a02046548065195e0f0402180f1007e305c007801501ca125465880fb0f521cbc99b408180ca010c07882f9007e305c02c800f195e005434d80e508f202041cd8ca5167632c4250849b195a329c187808925963282040c03f182e32bc22380430d360a1425180f105f2016c00780b5194a17d424e8497082e32c43568cad194e2a3c128824b02c202041c340b580862cec3428cb08087327c0218cae810306bc64940719bae130a037c2ed0fb5017e2178c3480bb128c21d845f077e30d439387ab0899010e01f8c17001e005402185dd00ba017c64d806505fe2a7c64c806f194a177c65880c7010101be177803f182e0e0c288405f8086005400785e10bc632c465282f10605010e021803f182e019c65284351192010c033806500c61f0c8c8804300ce019401f8c17194a10d464d80632252324a021c03f182e0a1c0218cb1002a00fc60b800f00de02d464d85fd00be3bdc0728c9d00e2021c3918ca11d1e39743938073007e305c2208449194632ac7b48c3d1a8e32b205ac06f008632c400a803f182e016c0078eed08f202dc652829f017232a424784930a6e329c65680bf0fe2326405a8159017502fe01f8c17078203ec3d28793011210d41778c1106aa0944187871d01de325c0a890ea817300fc60b8435002a016c60880f3016a32643f881ed0de233a46518275007a1ea43978c34816f11e4177801500b6003c3fa849d0826105c6548cad016e00d406e825304c902de01f8c1705de005400787f51952111c34a80f3186a1cb439787c70f7218d425986f70b22164c0c9406f802a00fc60b800f00de326c17f82ef153e326405b80b5194a1fd41c18ca8816f00fc0918c16816b00fc60b803b197e329c2478081889632a2037c0431962005401f8c17001e0ba402f8ef701ca327403887231cba1c9c0378ca5091601e2037c03f182e1e6c01f8c17060a01ba02fc2e9002a00fc60b800f01c611e402f8079194a1fd424e8497195232b46538447061e2faa03cc4350e31017e01f8c1700b6003c05d814d0f4e391c7b881588087005401f8c17001e031c1788ca901ca03cc23c849f093612846528ca7195a3b8c0448e830086017465f803b19322a7c3c58c9a80bb00fc60b827304fe326c54f8c988087003c00a80c7195200fc60b849b194e127c6528ee30f521cbc7418089094232b423c844701e61e2c64d85f300860c040374043807e305c02d8c11000600f401d8ca319321fc40f68ce906aa0d7c336403f816e1774021803f0172327a01fc0b70bba01746528079195e017c01f8ca880bf010c05b85dd00ba329405a8cb1195e0054030800f08fa10b434d817505ee039424d81c1194e1ed41e08080808732bc0828c9f050632bc0828c9f020e32a434d805d194a10b423e8043192e017c64982e1017e313a02fc0b7020e32a40828c9f01ce177402e8ca5195e010c64b87c1034210b423e805f01ee1e7c3f0800d081103de34d8ecc816f01746528caf002a010c64b80b71936178c07b80cf01a2039c08281070862327c654844f05b611f421682e1217e4c120bacc9b00ba02d46588caf002a0184007826d02ea039424a8127195105d6657826d00ba32942f180b51962010c64b82f5193a32843918e151c2d03de02e8ca5195e02dc64d85e300f2010c64b80b9193e09b465083ad07622a0205cc05d194a02d46588079195e00540218c9700c2003c06382f1080632a40728ca701e611f421684a1078232b420485971d061ed405c84ac816f02d465880790086325c17b907b1c5a1fac6348c9d003a326472d808700ba329402f8caf01ce04140838c9f19520b64158827908fa3a2202eccaf016a32c43a88c9f00ba041c654869b016e326413c8043192e03dc05fc0bf0f6d02de05b8caf016a32c43a88c9f00ba041c654869b019e1fac64d82db04da03dc3db877f08b103de05b8caf016a32c43a88c9f00ba041c654869b01e2127c07b841a828f380464940b7995e02d46588751193e01740838ca90d3603c400a806100b617742fa8c9b05b609b405b877b0f023a3c3dc824103ca079c64c8049006603de1e183cb1946329c21c84ae816f02d46588751193e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c064803f182e016c12e85dd00664a3c1e18ca7194a3abc6574011800e324c65081ad007e305c02c800501ce0004731400d807e305c01e80108003002c65080071926021c0008009193a003464c81ef00862e5c0084043800a033c01f8c1704be09ac12a8c9a80230014073803f00d6305a006cca1007e305c0048007192606b400280e706b20172005cca10016326c00680431946016c0438c9d03ea0224653800501964b7c64c800906aa001c64981ad01ce00fc60b8011193e01760a48e4b264d0046002803f182e0044128827b1035010e006800900020d540038c93035a0014073803f182e010c64f810d195210ec83b806c808700340428c9500120d540038c93035a001401f8c1700b6003c0219057192e0eb40a48ea90e9a05fc3ca80f880870d540038c93217a00fc60b8727050202fa006c355000e324c0d6800501ce00fc60b80590fc23a143ab8e6f001a001c64981ad000a039c01f8c1700b2016c0078ca920ae043464b8c9f1cc20eb47e98c951a9e23e2006c007192606b401f8c1706aa003473b8c9e802707b4674400d800a00fc60b800719260d5400882510fb9002e003823b06c5001e0098165000e097c02183e30de644ea003c013193600fc60b826f0026326c0b28355001a397400280070212325c0868ca901ce00fc60b80590016206c77c8729193a32840d182e70ede1f84658847b0ecd010e0098c9b001a39740b283551df2327400390691932441c650401387c605941aa800d0f1e00140038109192e00fc60b8c1100220d7c634825119420eac0098385073e0bac65885f505ca0c0465284fd19e224a2009c03f182e00140038109192e059465082a1193a0eac008825104a64a548348317193209ec493400d800a001c0868ca90212325c1f1800d1956140465685970eae039c63485eb194100361f18005007e305c003800d193600443778727021a32a407380cb0192016c6088445048e4b2464c8ca30fe207b41af8ce8801b1c9c01f8c1704de002e0028007021a32a41f180e7007e305c7b18cab0a0a32942178072800f0f8c0038ca50a0a32ac64f800d19360b6c01f8c1704d600140738013088a32a4005816f0eb617747e7401387c6001c652850f195a1414655803f182e327c0068c9b04721d643da800b195211fc2c981aa80170f8c0038ca50a1e32b42828cab193e00140858c97034a16542034007993e003464d82db007e305c13583e309de001c393879f1cba002c62682410026102a005c0070e4e327c0068c9b05b60f8c277803f182e10cc6558c4d0a02002c656400780b6003c0ac803f182e327c0068c9b04d60f8c277800501ce0d540038cad0a0232ac2198072800f0b6c01f8c1704d600142448043034a325c82b8c4900be0e4c0038fb50ed9010e00280e70175003664f83e3000a039c064803f182e016c00781590de60d7c140800d0e4e3392006c00d194a00fc60b8c9f00b60a0465082dd07c613bc00280e700b21e7c6578435008604546558eb5195a1224187912e8087003c02d815907c61bcc27785dd04a2002c1668e26801b003c02d815906be0f8c379800501a230442858fb70241002e244879f000a039c01f8c1700b21034207842f001a415c1d087e0800b016c0078079194a002c002849d195a06bc64980c702b5001600580050c62324a002c0c7017232a405b8079194a010c0408c9b05b600fc60b826b00b6003c0b0835501b21c9c72e823f048a00142ee930d1eb6329c02e8ca281b3031c05c8ca900f2329401f8c170086020464d826b017e1be2063cca1001601e465281ad0362051a005c0b9195202dc021808119360b6c01f8c1704d603c40638ca3007a10ec05f8b190e4e002c72e8c25047d031e03c8ca50786031c64e808f017232a403c8ca500ce010c00780d90836039420c8ca105ea2afa06ccca10086020464d82db01e200fc60b805900f2329424b8ca7093a32b48378777017232a424f8cb10d324262063c0b9195202dc03c8ca50086020464d82db007e305c13580f100b2021c0f58c2b20e63a142ee87730f921ca405f8ca307863ea465886991c7e0a943378397194102fe01e843b186902e605b8079194a019c021808119360b6c01f8c1704d603c402c800f092202e4657801501ca0bd464e8087017e3a1461587290bba3f5c0b640bf80f202fc65240b980f2329405f80b9194e022406c80c719410366021808119360b6c07880b9194e022401f8c1700b202dc03c8ca504d617746f68ca3007a398a063c0b70086020464d82db007e305c13580f100b6003c733835506ba394a05fcca10922003c0d681b10346324c6568c971ede143c6fc85a10cfa163205cc079194a40842ee808100f232940218cb1194202dc64d82db007e305c13580f11c1213bc7828c930a0a143c6558cad036232bc2248862816f010c0408c9b05b603c401f8c1704d602dc0d48ca0816f01e46528067007e305c0218081193609ac02d800f182205640ad83550a1614142878cab195a11fc2468485195232c46538caf0e3e0f2c739844905ea327477c8e5d0e4e1d7c7eb8035194649e45df8dec80f3016c0078079018602da03cc0811936313401f8c17008609ac16d80f100f232ba05bc0b91f0602e403180bf0906122465380b7195902fe021808119360b6c01f8c1704d603c405dcc4d02d5) (ReplayFast.packedGroup 6 0x29c1f6925085d315642b08a5c85cf28ac2af855714650b8625c86ae85bf27f44d181c312310b7650382d985b2258a16dc99114f10b661bd899e859b13342b584f6856f1b643698b3485672de460142b18956129c5e441eb8b7607aa152c6590d5d0a8e216889e85431b3444841f5821a07d2108c47d0421031637780c4851b16ec76042858dde4bba141c2632599099e3828bf283231bdc13341478322051a043c18d010d09fe3298f9684f719449a54279899e4d4213ac02b20c909ce328927e84db006c7a8426b90fa217a133c6d30dbd09964e7919c84c30dc49304255867a470a127c61f22fd092e1e183cd09d5091e5c98ba30ad22e72122cacb15e5090e00f802f02b203346fe41ef85d207ba120c6bd224902260448ab9086610ac2128c7681130224120843f086e31f2120cda5088a31ca044c0891b4d08fe29f85a4847304e40999100816f132427c80b68427199c1308708841f14fc273420b8cc638ca0e3c1c709c9080e2d886090bcd02260448db283fb21bc26185a481072dd41c640598106016473d41f5892a080a0f7c48b0bca3b42085c2fb021507ae3418fd50c9e195c6ed41e78dda0d920f2c64d0c8e0bd434840818cce02020e5d14d0a4a274a0e4c055041d071e2d28afb0b4d071628d81170a29070602a84e31c3a050a0dfc32f069106f692e834c837314fc38041a7834e232a0d8c333119906b60d387148133194c2ed404180820f8439a8098824308343e787830d62172a08fc11f024106ae1b9895483531ba42be868d0e21069e1da83b325761c4a0d1c06714e9064e63b845d18e905b665a8d1482c305840b68a9882eb25c41b98992805b3edc20c401d803a00b40a0416f8342071a0b6c1fd02c20f64545416b826e04c4880416580aa3dea0b0d10d03f903f607e80b082a70e541ce8b62809b065c0268194809f014c027819882a304748b6414f8666411c921414d9fea08ac0354149823205da043c119010d051e07e80ad809a02b2093c0e305e20bb482c41258ca2195c194412396f2301208fc271116100260049117023e187c3098c06823f445c08f8c0a824322c413782631881047e2e291171819017602e861f2371045601882ad05ea43ba087c02d003608ca085c61d0cce442489a40fb9fea175a07cc65d0442469a07bc4cf09a234f2079c67b1f0903c62eb86c306a1039e1f684ea81b34c247d340c786660d34807822902aa00ca062c5bd082a17e2061c66305a9030636783331f4e38ac1d983b506ca014c83a40bf8afe1c5205ec55f147102ee017801f027d002e0058ccd19860ac466440b986fa259a05bc6bd0d8a0d9a05ac0df04ad022655c843b18fd021e0d98176810b197433184c2810318142d887d080f3194480193290c8d004e032801280e7133c9ac406d867204c480a406b8cc2176202fc54709cd017630f85ce80b708a409e83508087467c8d5403f836645cc8098119238900f63318b5a80231b0c35d8364801f22b447e8399073a261a006c54d0e75002e0058d7d056a3572005c2b70566356a004d0631762442c5da40078d22126c326400588a2000e32a8fd48003001c64988d7000216646508005021a32a40048c9b0006001c649803f182e000406280c101ce0bac3d88cb100d61c9c43690bc80130d040004003807e35a2000c00719260014073803f182e000406180090006010c82b400980ba327c01f8c1704d6002464d4003800200fc02e8005021e002c6538c97001e32940038c93182e004464d80030e4e1d1472e8e09204213bc2ee8d830fe5002e0038c93007e121c242800a8007325c0088c9b000e324c01f8c1700ba00140878c9f0002003c65280e700d600340018ca31bda43fc2ee84ef2662382c3f94011807e305c02e8c9f002200040078ca5000a039c02d8c9903da1ccc6578cb1187a00f4655877b08923d3202dc03f182e017464f800501ce4c9c396877f10561cb43bf805d193e0044000800f194a3754658805b195d002602e8c9f000200fc60b80091699017600080c3000e324c00280e7007e305c0868ca90087010c6fa40118002030c0038c93000a039c06880cf019200fc60b83550022326c3b58431195d00461aa800f194a030c0038c93000a039c01f8c17002232640218ca9021a327c13b93271cea1c9c3bf8745029e13bc657805d11da32c202ec005008632a40868c9f20ae325c02dc6970ee1010e0078ca5007e305c23f8481195a32c42fa81a68023003c6528005007e305c0048011051209440218c9720ae11fc05a4043807e305c1b081be807b001407384810416415c5884011800a033c0078ca5195e00240f6803f182e095c2fa8cb1187a32ac2248928801f001c6498005007e11f424584891952415c005ccb1017a32b2004c1ed000a033c01f8c1704be095c0048c9f050a32ba004c005019e003c0868313195232c423e85f5194900060038c93000a039c01f8c17194206b40008c9b0c0209cc6574001800e324c01f8c17000a000464f8109192e002c65080e70fe2326401d80111cca01ac0048b96802300fc60b87f1193209fc6574001801600fc60b800104ee09ac0218c9903da326a000c00501ce00fc60b8007192632840d680010c02326a000c00b000e324c65081ad007e305c02c800501ce00043f08727001a328c0088035007632640f68005019e)) (q (ReplayFast.packedGroup 6 0x11641fb45e5a40612b409d86030bca0d3c5a381bb209518b612587c28c07180c9014623852a3e24149404b852a0a4c0258f888c071794256813b244238ac1a7835300ae1b1435f81a309ce180428f85468c034a448f245f5827647b22f2c5e5240503de36080f68bd71b3438191eb0bd6073c82981948be73cf49bc45ed8b42073c78680e48bcb12b4366813b0e0617942bf91ed0bd7139c275859f033606542368051263605f22f2c4ad027640a438a45e3911e04ec3668dd70452086c914801687db04ec275888f247e0fb4289834e8bb700741a845d78c42181c546444fa3c21c521f0c6eb089d00fe8918fed066a0ecc1da92c5061600fa1c9c3931701005e00b83e0873f005c1cf43e3802e0f8a227c017089d0f6600b83d88683005c1a0435f802e0d7a1c2c01707090bfe00b82fe8b8f005c7124239802e08e207dc01701f5053600b814c818f005c0634151802e05422d0c0171fe5166e00b91008b33005c923416b802e05aa0a7c017029d03ce00b80f28b2f005c7394595802e33a22c9c01725bd163600b8b008b13005c7fa457b802e47522b9c017268d15c600b8bd88613005c184454d802e454a29bc0170cfd05ce00b81728a4b005c947451d802e4a7a116c017045906c600b81b08a37005c5b84513802e49ea25ac0170969144600b9278813b005c04e450f802e2b3a285c0171ffd141e00b917a8a03005c77b4275802e09d20e7c017039d0c8600b832089ff005c70244fd802e377227dc0170d6d039600b80e48067005c01944f9802e373227bc0171b9d13d62e09180899b424c949836687bf2ed45c483df099a2e9a279c55f0aba28d2278c6cf2045136668c8dab1b5e369c6a28be289af005c07093231fe513362548daa8993255c262c37112e1130651b8555171512ce2dd8602895b12b44d544b18d92375a05ec5510179069e00b81a6895f1bb406044ad8aa226ba0d6c0170359126e00b935683d730c4146851d03d50ffe35e928507fe3e6224cc017257d123e31d8702891b1ba4341871289174dc45c18551170112162b085551705120e366902287bf2e3c1ef8bae86b31b1c191c0171e6d06f6112912a8327005c927418b8d0632ca0a1cbf9033504b61f284e4813713d404d4065802e04dc93e4061932626e41ba8970804b045c0ad40238326307200bc0170646009401190a900c20d4c0de853f20020512030c485004a1b9c011806500c20a5440f4023804620f4012853d2151019e302888a8047008c01283590315008e854848500ce0c8c01180170d7e0d3c800814080cf13bc0128023002e42a40a18833091604b424286e7103e120c01286e300ce214485188570c1e33aa245c0250646005c7af81d70ec62fa48539036890b1bf4012418b8e02009206dc18b19fa33fa012c485004a40041914063a06e066a012c84710ba036c1918025063a0be442b8833215a189429a86a10fde1f2c37d86d900c5121640a8555108100960128818881f08ac3309080845f195480240db87660c8a065c40f069d018e0328063214900960328061188a097c06d80cb00ca018400b8025045e4014242811e845f097c0328061045e047a243c13b081e3fc2242c2c7090a0c9a117c017004a121c117448980764caa243c017004a3f644414485a34608ca241c3230196019418e925889033764860447f827613aa238c13b09d9030e05480c2864701940318363064620b442e837510490c8e84e832286f316c420085c92056435a1acc53f21510c8e416806700ca018c240832306b211c41bc843508f71e74686437980ca018c03090b3188d0d66033806500c6018423d835906ae308c21a8d02864720b423f806500c222a4241887306f2047c622889704560c8a241d2f525a6225a240c47f1146231c1b6837311364bd443d447f90661bf437186e510a2182423f847b104911fe03384711b321004452447d8cba401223dc06500c611e61ac83571a1111c6032806307370e6c6b544658b6218142e4445980aa484a227d1f103591136226844f1812188c5d9444f8c2e182c5d7444d95222aa43048aac85470a8c6458d071b69112e1638e3288631b0c35f86c50bfe489414f440f8d8a139a17ac6470c9a0bd4996440d87b60172151d0d30546320a205c6cd0a463052204c40924ae44445d6862b154d10262048bb526762aba204d10f222218745484407974a153c5cf4405884e2272201cdb11b72108c6e1428b85163a721ffc4992509003622d800c87c71bcc28d90c30d8a0f6215bc6d7056d0f866e684ea87b32fd495743d187a2411a0b6ccb502da32dc2318d1e836f16b40db85a48783138426c43bf8ab2158448943ad93460dec4b343a5a4d232421d1c21f06a50e8629389d885d30ba4522855b17a5026e108873101350e7e047913e835f159c2b28b9a83170d6c0c541a5834a06bc67d439b86b6344a1c9c5610aba28da1c3ca530abe465a0dac1b5076a3ac21c2c71325761c521c1c10d09890d861a189b886bf1b1426884d3159e3fc21aec6090b622aaa1a4d3590d82401a0ffc5c303fd0d164558b48868349e401985c311dd0cbe00c932e862715ec47841298d861b040aa8128861f18843158b5c860b29fc30f8a7a860715544cd43018d0e3f5217fc215044200ca17dc0e91a4d0bae6f382ea85e721bc0ed85a685d7133c6f784e4814f) (ReplayFast.packedGroup 6 0x34dc0c18d508c6341ec71686488c5f05541b340118b72095c008462186fe23fa30cc6f32565070e48b81c313f518567d38e2b026a13f2303c96506f626822fac4fd0b6e06c22f5d1a3060902fe37680be860b17ac1828a030c2626ca2f5c61f0c0e0c144da43318662278a2f2c55d138d178e4eb852713c9175e018801f0465171e94983628acf303c5ee8555149d11b66078b2c880f0bdc92c4391899e147a127c24f0bae093c1c88a8a860b11b420386f1060a453c2b383331f4e4c2c1b24583839a0ed22bfc4f90d8d15f62ab855d152d159e2a5861f0c4224a22a5d36b12c514ee02384ea89e71b3427c858c84eb007c13a44d98a5a24ba227c13d089d08e6360823909cd133619d84cc860b11b4182837f26dd132636085ef0a3d130632d86a6890b0194715438984f21212187c38909cd0c161878304890b0fdc7d7446d880e121423684ad84a2125e37892ea891327ac29389dc890b0c7467988771e5a3b2a236c6f72406187c16c44699e2e0d92203c4070c32187c4db445d8ad61c3222cc8cb09423e2a1f1cab3003a05541f14407880e2812227c1350065101e31289b28663149c4ea40178266005a0b5d013066a0d3410b82230d9e0544203859902d604d4198440782a246ba0e3c1c709910f8656a837115c9071e0e38909045e12120e3c0ff0d9e3cd40e3439389aa16621c5c1d9068b0c6c1dc4331866a0d3411182e1871e404c08c814083d713cc1c941c7a02604ec24540ff81fe07ac07f81c7174e153c5d041c7a00201820d3c65b05c1058e2678162833f14e47d74163913214e40e340ff81fe0f840304153848e159c2b58b94828f04ec22e40ff937213240cf89b3068a1164256813b1312054c0a3852109da069c07f846d2009051e4db86d90276003437d87f90f1a0e2c1ce91611c76201c74f83310cca152c0b1829b033206540eb8407048e16ec805844f0c9219540a3438b801a26ea0a9c459095a262409d800d02a60e2c290845d8bea139a1c5c6d90df61fe43c6838b06ea2d8c403854b16b111660309001162d113e2dd83a3257a195c7ea931325310d1630c89b6817b02f4260416f8d0a1a1c0724153868a054c584403b807605ba0a9c34502a62d021cac6852032125c7ea4345868a0e544558b2287ff18cc4c943e1a3260b2a006c4ad0d9a408c00643bd80ae13e21c8c61517550e1618d830b01c90b2e4b883771251083e267859883d707ac51d419f833e2422006c19f001907ae2aa8ba0833f15544d7400d801a24220c5cc4514221584543414381a203840ed400d841e00342568143076a075c0e981cd0316063489e838f07221afc1cf87128317402c27386bd089d050e107800d23e2171c0a1414783ae074c0a38547151243120a1c20f076a083c00681d707c2151a07fc4e709a600b2076c3230c9d00360068dfb01da083c00686e1095a14ec0d640ed97320032011c0231842116c2318c1e801b12b436687030caa003202fc8c30a9e2312020c0bf02f900b60a18198801b083c25680ff00be0b2c099800d005a1bac1c2402d82721b34381814723f1003625680ff00be0b2c25f817f09b6151c1b0819f0d7a1b1426883ff09c200340f58009083a370c6dc8db11b7e337422d83bd01da0102006c4ad06c2151c09c81330d9a12fc0c78147015e0334068815b005a161c0c584d90012370c6928db91b7e34e40068dc6833f03fc256820f00be0b2c1b08547027204ec25f83a723ee3d94197850725ee116431886e90012370c6df8d6108ba05fc0c781471d4234e46a98c8f033e00ec74644598936083a165c1a70a8e1b3438184cf09d64c7c2c19214834f139c27684d309a20fdc22c80510285017e07f84bf041e12b43668703074e05fc02f8139034e1af437686eb0dd24bec2a3836123ee00246e18d251eca141c6df82cb08bb337422e89a88597051c75082cb1aa6323c2448d60834f12b402f80ff034e133c234857d032e43e438a457d8e2a47bc38944698afa12b20d3c4ad00be04cc23480ff041e15fc0d383858b06065c1c283b28b07160c0be4385906a0e120d3c54723ee18c419781a68aff12b402f857d841e1b3438181470afd017e07f84ad00be15f22bfc2c9077115f607f84ad0afa13ac2f284ec8afb47ac2be819903364c845fc457d88d2083c25686cd01460fdc0d3931888d312b407f813b08d2017e35e86eb00bd11a6256813b08d206640cd81b317f2412c2f188a688d312b409d86cd0e060b2c1a940ff841e12b4317857d0d7a11a4099813903ae17ac722857f02fa1d8c0cb80ff115d17ae991901f253911a65c684eb08d22a2472280cf019a03442f5457d8d9a075c2be813302721c542bf863502fa137c0cb901f0b5918d666f83230e061b1c0eb87150afe412c0cb90370ec515f666f92b90afa1c4426b86890bd915f62be857f0bd518be256820f0d9a1c0c31a8e452646075c31788388c6b337c2be857f06121d8a317c2c90ec5083e1078603895a1b3479a8602841f18bc10745e5899e151a107c20f095a47f4901420f93261794813820f0c67255c1b689708c631b3427384e502724c641fb462f895a0fb629f8dfa841f179425686cd02761c0c1078b99168e43e41f68603936215644d4420f827614fc107848709da134402b83f708ce11b411f90f90331179625685e5117a233c447888c88b3))) (q (q (ReplayFast.packedGroup 6 0x1f7e3f883b28fbb1afc36180470bd51f6e6d88c8f216210ec6b18dc28e430034367872100ae0fcc1fc80311bae08ca390cc8f1b6242c421d8dc30e42358a3e8c02f003e05023e5c14506a5161e6478db1216210ec6e189250b0e1f2690d8dc6835f48740d747c78a9e24423e0c0cf01be07723dcc35b1a4918d66468dc119b636bc31a8f9e8f6f174480241eb854607aa3dacf2d20fd1e8e3aa833303c51e7e64782fb19b9124624883828d2f1e7c4ed42478f5a0eca0d7c6cf0f45054e3d685a3077100e60a98247035e2ea201bc2c72009000601c803700010a8e34b82a28f67015402b83528f630bec3d8843b088e33523d8ccd90882334a3d7d0d1219513de36086bd09ed1eb60868fbc8f573b946fe813d06a51e1e271852987ca1e1a264c9ff0a5227a20c9c4c903251ea674b8e9d06a51e9e3f88ea5069a355c1a947a58d860f522dfc6c30b7a16fa3d1ce2b0c3a1bc493547a18abe1544488479f8abe154452d47218e420e0c8af83b88b0f12742c341e3869a0d3c02981e28bdf17bc1b4479d81a2107a3cdc6e701811d5e3ab83528f3320fc29688348f2f18fc521478b92b2154c4af47598f1615843ac47958f2a15842a98a188f2b285c2aa8ac28f1f1e3c5b3855514591e4e517855516d91a7e32e869e847308e48da469f862a094497e82d488b7116c2318cd687530ea434f4791a4a62932169c08f01160b4a1f8c55f07e11c667e287188f1f15842a98a308f1b1e345b2855916dd1e362ab855d16d11e2e50d855314390fc62a88a3080d72194115806b202a4a8c1f885128f0f13241a747818f0214b44df855313bd1e064d48553135d1dfe3bf85610aaa27023bfc9110aa6242a3bec67712051dc61f483f10ee11dee4df852d13511dde487852d12111dce4ad853112c11cee39d834e8ee3144c1a6476f8a9214523b6d221111e0fa4116476b80fe3a8474b922e827304e409985888ed34c4c7f64767a176149401e41c58dde133c29c81c4859f087c32e8315059d1d96177825c8d031a04510855314491d7e1af847e89af037c26b42cf859e0b545ba92fc8e5f1bdc9a246778aaa257a08bd0071102045c5a5414d8cee28fa035c8a7029a01ac361805a8ba724548be899e89931b1439741c78dee071a226c6bb0991093e127844c859b1b7416642138db6084a285c5d30a150f061e383c086bf223c1af41e9866607a22e9c5b70ba51d76268923e829f1b3c0a7461d86662aca109c61d0425178e2f18a0a8eb747c4787414d90ca05322b8d1f10ae108b611687068eb3155456e475780aa05123aad2fb25860572293c98b0a4e2632050c66301424d9a3a9cd9918e210a46c94751a0ba1bea183c30705251d3e7a2805507f506560e781948e9b1c6c3a5c3dd07b626f22bfc6e90afd1d26367805b24511d1e1ee8b248cf714b44cc45998d9e133c44c8279026a16620b2c6cf02ca48f47bd45bf8b7e19ea2cdc9f30a9e27f20bbc177071d15fe2cd857e841f316c19a9013026a083a3a1c6f11d451d0648e855513ed05ae62d816a8e7f338c388473d8a9e210a39dc6c5247e1cba39cc55112e91cde4bc855512091cd6296897706ea2662398c44f0a1e0d4a397c337089e039c289472d86ea46b2394c9dd0abe2472269c6c509a61c9e26881928e470dd4482855b12f515f618882988a0314041c6432d8afa2a742ac8a94858b0b1419647218926125465943a18742279a33bc54f148119ce33986768e3f24542b089c481f3448c7f6817105520392051c0a301f11ae615e8fec88631ae4218471d91ea0a5a190c3b3076a0734190471b97962ef42a98bdc8cd319c41ba86688e3340941a7471795b62b7a38acb0d0aba2c2a387c70f1652157459747118e0e088c10b86f88e1f15642ab8b248e1b1b1419c85148e0f0d341a981370a251be62898065069d1b7e36f8a550aba292236fc55f0ac22f12338d1870abe463a173c2e706ea19c4597855b14451b2e1a6834f021e2a122edc3370bb513de90684f68cd319a45928561144519a62af855d144116e6334855f0b711ade44c80bb07111ac63588a450aa62962358c5610aaa2f3a356cbe10b511a9e2d983048d4738e434dc3e9066e113a34cc98106e2259a107c6cd041d1a5e38d87e918e610e463e469582320e3a346c92706ea248a340c5610aaa2c9a33fc92306e2248233ec5130cf7113c1a741c591320e2420a81c48cef2f042b08a508ce7157c2ae8a448ce3157c51346258c3e1892337c375133d18963128a048cdb07b412b462b81a20ca2313cac5158d183617882968ba70f9c2e945eba4d605022eac5b3213e0f0c8e4430587d6174a113c2270bd6189430685d50c4e0c1431583e9255626d2315c27f0609086626982188c27134470f45d58baa17ac31289aa8bab17ac31586250c1a17522f5c66d0c2617ac4db466d8c5617ac504462b860a09fc31385b5044e1bc4128909f078634f2113c3050c4e089c3158625218d18ae31383050bd6089c5048613136d17562a88b9e844f1b2c2d98251050a2e4432985d48433089c10c80328bab00542ea91b1044e00ca313c5eb0c56189c336462b927218ac4db466d97ca24a2334ca950ac228522dcc55d1425045e2db85b9089d004635d86c306ce045c0ad80df002119660a185a88c8b45c44ad463f8aaa15845e6463b899e14e4189463599b6) (ReplayFast.packedGroup 6 0x3ea0d7c5a30545042e691843b1a35019e53983db14dd00fe633842318d500e60d780390f561ea418d881080731b3c811810b035e00e403381ef0f6600fc4538fa7069a07cc1a9912b053220ec19b81a30a2603fc94a84e306160c6c1f282470fc900fe08581af03de085c0fa803f076507d63d98091078a19f201fc10b007e042c1128039035e07bc144830b063607d441d82170f6619f41e183e5048200242e0802f01fe41a432782470fca138c1a786bf05f61a2424c42fb8fca148433282f920620bec0c887510d610bee2b58dc4848f4c8c07642418d9e1f0c2fe8747069e138c3f280ff091e3fb20fac10b06160a2410b822503de1ecc0338039035e38ac257849703ea04d4271925b001241a44098655065e0c8c3278691206212542d287e509d107be0858067007206bc13f81ef1f4e0d340f9835305320a5441d86c5066e03fc09e830b063619f412e82411c12115422984c3054507be0f783b2848316ec36783d505c617dc4768335265a193a0f7c10b042e088c13f8039035e1b3c144831b0482024470484d30cfa170422a845309860a8c00682470b2e09040d7810b042e088c048867d08aa09fc70484530636130c151800d00720a242e082471be20eec0178e7f00ce38ac0fa906906c607bc8a28c850b51091e256929901fe190c7f6424182160c6c1858289042e088c0338039035e090441d84d30cfa17041ea824702a600fc94a42478b820f5420980e509ca151c0e883b4848338ac257849703ea41a4120914507690906199836904821aec3b0815307aa19f20fac5c72125019e10f857c8073042c0d7918b03721bf471192f5204e4bb485b81f50402088c10b84bf0d7a1aec46f8755076619f43f882471c120a8c7038039101e019a123c3d5083e384c1da41b58b0a062c90d8dc0831713244fe84a71385054e704864882171b3c81181af02160d4c09e834d066e1b0c35f86c51f4e07cc45386cf231644ac07f81530a4a138c7fe816905ea068c32a82470fc9054e085834d0d8a06bc272810b1f4e3ff40b481f3231644ac07f834d066e1b0c35f8547045e054c40c82a31c12062c835841f251a193a0c5c5fb076a07440ec816e82171b3c81181af0316042c02b8ffd02d21f740da41f58dfa1c0435f84e3069d042e0d7818b0d9e09fc08584091ffa05a408785d705f608bc3ef9205027a113c882832303ea106427b84d91fda03fa26cc7db054613643d68c4489ef054c26f82a303e2003437a441984fe13dc27281530546161a17dc27f0bae151c1b0841905f6323c2dd84e9027a434488281f4821709fc0d781b90dfa388c97690b7097e1afc35d834f027a4c5488285d703ea0a8c08546158a9e26ba0c5c1af03163ff40da937d07d218520dac22f166d062e0d7879b1c5604d413f8ffd0bae4c2c24b841d103e08bc31a81530546062c0da8362821726dc4d989bb125226d40858942903f151c20c479ba62a1e6a40cc7a707650b2e16589b8836b06d40ad416998b605a231ac4e50d7a0302309ca0d0c36281a2b5c9e913ea15ac507459781fe1bd497841ef835e151c17d813506c20d5425790350b0a05ec0f7841f1c26486c31a41ef8b0a022401c8db7191a37246bb826f03dd106617d8597027a0d2c10e88190c26106240cce1f0d7a13e43f4c36501aa19b220cc67d18b6061a033cb1d16462c6c0338b1e86c310641b047dd843a0fa433e47a38192035419345e19266177e2a7893089b3136449d45db95162a4c5468067151d165e380824f09d210643ed44e9801a0d8401c85851b8d132625284ab139110661a184c885f747b427441af8d9e06bc17d834d0fba0d4a17dc7b5035d07ae32b916e835f0ecc0d78311061607ac7d385db0eae0d340f9835301321b0c94a8145003e07d417d825d05290bee711854504ca42c407f428d845e4c8a0face09238e193a0f5c1af063a1e8c12f83a7068e089473f828903d6151413281f5001234946bc879f06b632f20fac1eb0a8a06bc40c883b051239fc10b822506160c4418d831d0f460e9c1da81f5045e07443a380e502de17f420985e083eb0a341328545068e07740fa8e130366448c07f87e508320f0c17d87e88b0f071c4dc42fb8fe64a542c382fb087232220fac4bf124a07d42cb800283d706bc11182251c461bf438092190d7e08bc1a783f3028200bc20e83b50b4607aa049c0931896177c62b4819835e0a243d18362902b02642928f3281db130c24a859701ae03b2403d0390b511d1e26193230fea12542fe4649a0d6193a13bc4bf03ea43ba0d7c7a90d9e408c0d785db1f4e192413285452256102413b81f30eae03fc6d8892d07ba24d2324c1af2315001e003864885031d1c59541af835e194c80241af900e09943d185450812323c402828104de362c6bc87f1035e2a7a36cc919122a246c482890d0db24ba2409c64b1be2001c2e080dc8c97192432580910645202615180fe900f1bf435f834f00a605041178e1d262a09fc087480591fe157c49648039cf20d4a3f9cdb11b56111c63c47ef80aa17aa3f5c0270c39178620c8e371c25024e2f0809285f70bec1ad90551a411fa66288d6d087635ca17dc26f1ea60e043c4872b05f6331421d8cc68fcf1f9c1ad83571a1d1f9e6828d6684ef323c6b0916704ee3a946c547e3991e354c6dc8dbf1fa236c23f0cb0f07f1)) (q (ReplayFast.packedGroup 6 0x106a0d1c3b306220c2c1a981f3069a0cdc94a8001071620ec36186bf0d8a00e41da8f3903a22af40728417204210447d4864e800308bc000419d8caa41f4191416b86661b2a0a4c4430705017e20a814880471f943c382a280030004813803900021bcc19980d91c563e9c36780231f6e017c0b58b530a9217ac0f18e0282d700e40008fa71c560364011805f0de60ccc36785eb03c617ba02fc3330de61b3c7db84cf026a07c41aa90868047000406c8e2b0072008c27884bf000205ac7d3803900be38ac19786f306661b3c267813506ce07c40ab819d26fa17d20cecfa7040200340ce87c103ba095c0848c450bb506767d380390de60ccc1b28a9f0761017e01c800101b238ac2788023066612fc47785bf065e017a0b5c00101b238ac01c816b00470504013802282d700047158333007223bc09a816b033a032406981dc833b0364191416b80023e9c0b58289077105ae00083331daa00e2000c00100721bfc51e410b86b6248a000c0011479019e2a48145003e2d4c20d82410a3100060d18067107600e436784cf02d6085c111867d07860f3c000833512da1392000c3b300ce0c2c41d831b034600e40b58217044619f420880e5033a0f3c1e1810b09e2089400484db20420c4405882f9097e13bc367834701fe0bec1a2896d0a0614141a5849903de00044e5416b82160ecc033830b02d507be93a87ff0e4a0ba435084ab0562155448941a3947a042c1d98067061613c425f816b04021fc4112800903460d3c197800d038e07bc5da8bb316422ebc5db92e51ae90cbe15184490fc9068e03383b30616042c278816b042e20ec111867d005e089401c84cf062212fc36786bf0d860cd499680ff0546164c0d1864e8543317462a8c330ef231c20d1c1ad1be240c40708159072105ae1a68295066e0972085c067107613c425f803902d6042c20a8149054208941f981a2854300e40b5835307ea466c0d1c45f01fd05262df82a106720cdc398410b80ce00e40b584f1097e042c0c3822500721bbc0a4418787e620220a4c34d0d8a0ce43b7410b80ce20ec1d980390b7e0a8419c83370e62007c08587f10af5042e033883b007216fc15086ef0e1a05ac27884bf06a6138c8cd880880cf019c51e40f18a922adc031406b869a047c19b8ea480cf0ecc278806b00ce0d4c809834f030e41a4361833907c603c481083bd058e1932078c067202601ac0c3835309e20d3c19c83e30345019e27883b3007204f409a8067081e1e8c2c4810b06961a6c078410b881e1e8c26784bf0d9e0d3427e83e91c3e25b415182ca80cf13c403583b30f4e12fc01c8409065e1afc19a83370696061c07f844f023e0e041e18149068a35d46458dad0a0a042c1ad8066865f13c41d9813d026a01ac01c86cf069a0cbc81083bd058e086c8438fb708220f3c37581e4877b110c2eb841a865f13c403581a387661b3c7c783bc80d70ecc3d384f10072177424a8353069e0ce421881a300d61e8c1f141a3869e404c25f840901fe125c3d9832f0345125e8068505078e062c6778d751dce322a24ac3b3007212541a58354892b1e9c01c834d066e124c08f881d089d124e20a843087c74a8c27e4381826a133c28a84e301e20e021ded131166e0e020b6c3330227078c1b3402386661b3c2a483e280030ef40b680230002044a247c7b30345121e47f847f8aaa24c2238cf392586056222ac45508bf15241a24455899e11fa224c4e3258d11161778f6c8887038c0688326887f25b4151443d8fca3d9c1a2c34503ea112421e844318ed0f7e85890d121aa1eba01fc3df007e10a421d8d9487bf363c632842f1b190f1e0858c28825f16ec0974063897e0fcc031412f9c320e4c0194113822604bc94443bd88be239c6734381849e12fc15181c700ae2c840f7923117650d562dd82a0868b07d417dc2fb087e10dc64542fb98f611146d6424181c2393a0ebc149191636746c48d231e4235d20a4c149094a12ac54d41499546129c54b406383ea090202bc1c7152100f67968802807300e401e87b506a500e601e8039026e39e474b83451bf900f601c803d00ae052444787872441015e01c9001007200f42a1813b24423fac3b691fd2642401402b81d31e4600b202bc13b200a48843d98063077100f638084f10072075c17d9001007a0f9c3e2822c807b00e40eb82fb083240041b083df00ae13c41fc802b005e0f1c1de814f0936002401e8c850f9100f601c900106c20ef471584f103ae0f7c02b82fb08320fe4017802b078e053c0048355074e0d1c01e8d2504be0e043c287890e8a1cac730879f031e34e21dec1d707be015c01c82fb08320fe41e183bd0b0d00f60eb83df00ae00e417d841907f20f141e1900106c213c40bf84090fc21c8415780a9007a2004492929b24364ac220cc88f027614a21efc03905f613c4800835302620f7c3e2850a87bf075c3d98039090e3e9c0f982fb07f203fc1e183bd8fca119c80242fb8072075c17d87b703ae00e489582fa87771d9414c42fb87e60cbc7b2813b090e0ef42734247844a0262120c1c70481075e117803909e2091c0eb92f91c42124c8c184c2848f00e4238826509e212fc0fa8b84848312fc1ef41f58fe607d421c843b191d07d664484411b8507be5da8b8909522e9a0a4d0010a8503ee0438149264616b2078c0f1027a) (ReplayFast.packedGroup 6 0x143c1a58001007614fc29c84e309be04f436783230d8e1bd40d183d508a606120d1c6c7079617c4171864f20d20a5a0c5c03b069a14fc09e80010216061692f878f06ea1a020c0d3230986038c15680ec807700ec0bdc73d109505ae045808d001e060440b41698aaa156c5e44163820e00da0b0c6e32379054e067825c80773ff401d414b8a8642bc2a4403b8076292a085c3350a26045408540aba026003c0554123940e19bc4be403b890600ea03cc55912f5019e32882730c8d017e292827300f100ee01d8217044619f42e0802f09f2089400086cf00be019c19a86c7029613e409141459a761f9c4b74123805e05dc06f89250236048c371871c82470d842a38587025a06d2033c223044a00040178067005e170410081df0d9e0d2c363817b0b0a048c371800f243634bc69f92ff05be174c7438185122d048e1b085470245017e000803b042e088c33e802f044a017c19a8145029700dc0668176828b000401d8217044a088c02f8335041e19f4041802f024f0a5c0bb811b81be033419440b3a5220e3a02fc67d005e017c033c75d0166003c0ef817b0302244c2ac890a80bf19f42e084f904021b3c1a5812f0d8e1b9400481df001e350497f82df0ba63a1c0e189a0807700043678353069a07cc08d86c50d7e1b0c19b803b028a1d5c023805f0ca20bd437e80610a922adc0338e09001e364463684291b2d019e37e8145008e1dbc0338299252a3f2a02fc03b000207cc02f85430396048e00785852436367a02fc03b06a60514023801f000207cc1a683370d861afc362811b00be033c06680d1055a05642c590590a3e1ccc14a40ab897e01842a48ab70316366a02fc0ab0246038c02f412381ca049c14c40ab81be017e1948298807713c401d405782b2162c1c8403b869a0d4c08d81f3066e113c09e80010076033c06680d1055a05642c5810b0166015c90d8039001e333c6bf82b51abd015e36186bf07220f2c20a8056807700041a68353023607cc0bd813d03be097c3d580ab001e017c97d8585243634bc6678c6f1abe344469f81830f8e00ea02fc6ff06a604f4000834d066e018409186bf0d9e017c38684e30e0600fc32a84be8293107c946815282470eec31141118dd61a242c0410b8d8601c42894109a0d2204a003c2ad000d03fe1d9828906c503c62b3867308da3a1c36f40e98f42446a060c76107b1025e2e0864b01ba1a42038c4531f3501be2e0864e80d72de409182b30aca2fda01cd239129500de7728dfd008e0d4a000c037000201ec01e83b8806f00041a98e79077200047d983528003000480080371f4e00e43798001129e0ccc06c86cf00d608ac7bd806f0122295c5dc406f806e0364199803900021b3c7d3806b043602b42e083d880db1954003406b806e00e437980c0806f00048008001007200dc23e806b0eda08ac03686612036219427d834d0e0e0f0c35f8f5f0edd01ae01c90af006e000401c86cf00d6006401580c901ae316c447807101fe0fe422a406b806e0abc000817f00d647f49608ab70a9203c42048769191e35e4054826f012e3372035c001006e02b47f4806b00de0ee2056c707043608a437c406f8002073423880ff006e00e4018802f003e01bc16887670ae643ba037c4d508121b3c25f80f102760d3c35f849325ba31140eb406b806e00043678dd701e2112c7f54037806e0004850876d177100de1d984f102d201ac0378001007200dc1a78137015a1f840a490af08aa0b2a056c001069e04dc09887f1040200e43678711072642bc0048ab70a9202b46bc81c7001a2ebc5d98b21176e4b945da40ad956e1524031865508a609dc877846f1eae1f9201bc06b02d201bc19a83390d7e00da037c001027648848fe834f0f66106419c82c5005901ae0b4800100723fac1a9834d0e0e04c436286bf00d601bc208832080df1bf43b7406b80020d3435f8353026205a40f98feb006f00e437e803680af1a4432740378d7e1b1407f8ab70a921dbc248848f03e900d679c8abc804714e40cf8f45071100061d9803900461bcc1998fa700020ed40e880350182067c67c822b0e9100d6379833301b238ac7d386cf0c3a17ac0f1802706d20a2454f85b3089a05ac2bb8308804713c400080390a7a00d40118cf9043e08ac3ef8409006e0ee462281d100ae11c403583f302c235bc0858d1a80d714e47d082eb03de1f9201bc035006e008e1d98169004601ac1a786c30d7e1b1401a901320d2000401c83b502120744193847105e22af4828864e80d700e4000834f07160c2c01a83390a1e1afc36283b503a2039423884111579008e0358443006a0d2c0b4800100723e841da8f390212074403783270a9a0bc496a853d0bae1b2c07f85390b320bac1c483bd004501ae01a8169061600041c5822504be014c73f87f1007214f41d383b51e720744072857702c60504017811102320fe48918cf720d203fc03581af0a2d01ae27787f5082e002415083c70296392c3d84035876607749328001069a1afc1da86c500720d4c79c8abd03e63f040ee8cf9062e02b436781a3088a1b0c29e840900d607bc2f587ef02c200d466a8d331a3631ec6c98d6f06ae03a478441ef8a72067c1e1838883bb0ecc1a9834d0d9e068c35f86c5088a110c0b486c3000200e41da8f3902122af4193848f05e2067c2f5801f24c6)))) (q (q (q (ReplayFast.packedGroup 6 0x88c71c91fd1c4600d4367801521de00ac1e6841305c6151403081af222616b2015c5fd0516151403083f307bd005600581f3042e0cd471c802718b6404c8fe80571c4600d4000826500c215141c682a9071e06340b885dd0d0a05bc321858f223216ac88984b5012e0fcc39981270fc5002e0008e23004e002c1a7813b006a38e4055400b86720cdc02b8e23006a009c000815d00561c44046808b01a6035c44791eb032e0d2c2c7937d00160354064887902ce1ccc19482928017005406b80d5019202440458019011e0a7c7c68167197604941fd800b013614344a285a31b4100ae01a8e23000202cc1a982250056092c055402b81660e8c02b802700560a7a059c34b004e04ec01a80011c4644ac055c06104ca151400781271b4100ae19c801f00561a14343810b039e06540cd8063815e03340be4035804e1b3c01a8c5b066a07cc8098711044604c41c9403580ae009c7f2853d00021b3c03192c5069a0d3c71c8217044604c405587112376022c06480d5032e0ca401a80b324b100d606a80d30192023c37780350d8217fc65d828b01d902ae015812e80c7009c02b86ef066e0004055871100c6032401b829d01671ccc43c40ab804e015c11781bd082a03147f286cf07e618e40554063866e1b143888019011621c455e851c80af009c02b8c5b23fa1c4403190ef1771025e059838f031a0512031c02700ae47f490c806280df025c01b81ba80c71b3c79a8057004e0cd496286cf000247f40f98c5b0e2208940598549156e018c33c867500ae0cd4041802723fa2adc2a48001202602cc62d838f0fce03e40c6831f1a761c52031cf3507e6018403184bf0386011414583cd1f7605aa02bc02700021cfc02b90ef00dd05de067871c81571b143d2406f803e00bc0188057004e00042e080ab0c8e01bc32b82ad019e037c057817d23cd05860b081771b1a10e46ca41619b32060c6ce40ab878a009c9108bb880cf33446ce84631b25015e000802700ae07240338ce30e220f0c0e24067804e000439f802700ae072401883cf015609ec16780668157015c0188733004e02ac1e7801f0392127c00086cf1c46025c3488df103ca107c06f86570dca02bc01b81e11f6e058414840ab80ae0f0c123805700621ccc00f80ab043e188a055c02700ae0f0c91080310e660f3400f8001093e1b3c25f80610a922adc31181af008a090c0b580ab06963eea0e4c09107961c420e2c655256a295c0b1c711028f170408ac11500e1015e117805725ea009c0a383f3027615d20a3d2212431025e06780d10d21017e19186410c6e035404b40578002009c02b805f028e468c03083f307be058c0c341618696066a02fc001004e015c0a384bf00c2061c0de83f280af00040138ce30e22015c10f8feb0a91015e02b801f005e00c4013854924420f2402f405780ae05820ddc1bb05ee18320ddc6910c561c720b0c027000215242a3813b06be0d3c30086bf0a3e12848188691019e101a02bc001005e009c2a481610a8e04ec910835f242a180428f84a10376015a075c2db11f603ac1ee8b3d00b9026e005850d1a2636746cc8d931b46026c66841af887a4c9414b4187835e46cc0c38dad085636a20e1c1af15ca14bc5b091b3030e0e646c941af880610146d5842d1b4d061e21b84251b6905ae00483f30806370c6d88d792042116c3dc828082b30bf4973414398e236742178d9882830fc43c9411b91f614cc07540ed81da061a075c8a116860e5c1cc8b0281970a643b2829480eb0264329852505e900ee06f811b0e39009e01d8027007a00dc08385ad004e00dc03a80cb0f96087c0138037019a000403a80cb02b21c643e5828b044a080408380d11d4200f401d86cf028605ac29e8e230dfa107c35f834f0fa20724811800f028211ec07589b7137626cc74389b481d705dc07581838846364a0bbc42d084e363a0b5c1590e321f2c10086cf00c2003c81186d9024e350466881831a61056619a82e0828709b40ac41278c4a184a065c027006e041c01d803d0a721ab2013c0cb0e02009c19a901303e6088c01d80cb0a7e049a0a0c98112fe25f474389848197009c19a901303e6088c09386cf2046009c809813518b607cc10b83350076032c11184f909ca113c1e1812d044a00042c381410286390c3f241418b5a4c8c0bb40cb804e0cd480981f30446032c093c6950281032e3679023004e404c271803b0a7207cc1128587024e168c06582a2824f009c8098135066a049c9aa8176824f009c19a9013007604d42d4828d02ed032e809813518b607cc10b844f066a4b1400086cf1f6e1bd42fb8126804f00ec00080cb0032009c06480d301ae076c0b58141035e14fc29e858f0b4d06be0658001106220a41ba885e83471d2c0914193883600d2065c0e91ffa032a0c2c91b030315544fa40cb830a032c0c2803b00021b3c09a813d035e13940c986a307ee0f0c0c0814303463b1c81181fc83473ce429e82eb065e01820c0c03b030a04d40d784e5027a064c3518f650d9e068c81185ad0b4e2f840c041af8d8a1c9a0d1c135030a00ec00086cf0a7a067c030819303de071400790230345062e0c5891a834700246388d99086636820c9c3e50325061601d80010a4214e429f818506a64814100822507ae1e1c030925f056e017438f418b8ac2272a0c2c1350316) (ReplayFast.packedGroup 6 0x152425f841b030d01562a989f48077115c32640139ffa004c970801326fa091c01d83e7045a004c123803b07de089408b87ca8077004c11281f3007501461f4844e8077004c112824726fa1dc40098225048e002c5dd8e1d00760d4402a88150a4a0ab434590028077004c1128247177638742da86cf0d8a1afc3d98074806b02fc29b402b8b5e3fe2013c5c7071d008619181150065004e278803506661d0c37b803500421484009802b00a238ac09a813d0002253c19988ef00760c8c32a80c924e2009c01e8563094634a4435405180421e640478223042e008401a80130a4213e4715844f025a1e02015c03500260084015808f042e088c0288fa124e100ae01a8013129e00ac10b82231fba014619986cf00de00bc33e402b804200d400983330d9e402409e81350f3201ba009c03506661d0c009402791c20bca009c0210a4200d4113833300021b3c0138c5b03e6404c10082170446004c01580c102a2170430c832280571bdc244833116aa25141d081590bc5004e376909322760d9c08c80130eb63edc0314027804200d4113833300021b3c0338051011e085c11180c10b82025c0158026812f1b3c0008035044e008403380510666023c10b822301821704360852114960c4c0bc80970caa00ec04d8128812f000404b409b823a1862028c6f70912149c5aa89450742178c933866700a1025e1008a2902821ca41cb80f080cf00d419986cf011e019c27a8097045e009a04bc0350fd600d4010821704461bb429083330d9e0f6428786c102aa14642bc8a4a80cf00845eb85510aa608bc4de40638a420a2c3d7800c80bb0c8c01983d30c8e193434582ac804300d41998743006a01744a7822706660004010806318b607cc8098201044604d481a832300be0a6c47781910df61fe43ba86b10f1e0ae43ca406380ba00d40478217000200841118201129e089c1998e2b026a018c477803b0646195406480d301aa21fc3c781db065214e469d406380c6017c3c7406383221bec3fb8dd10ffe1c943fc87cf00ce018c53040678b9e00dc81785af012e113c08a86b10f2a019c3cb40639406018c502409187ae4302010c08f040200d402e894f044e024401087d7012f21a42aa88ea812300d4047822300ba0ccc367806f026a0d3a01bc5cb0fa61ffc01b86fa811f3e9c01a406f8dda0c8c3638365049213e202ec03506661d0c02e402b86660d3410b8e2b026e04c432a8cbb005604542424063a4ce199c9088aba80bb00d4199834d0402089c117805d0fae1c6a02ec5e5165900de36a86d713c900d60008035006e47f4117806e806f01740058001006e3e8439a800c806f00d419a800b03e6085c000805d18b6088c809838d045e463437b86cf00c63e8409a844f09f21c0c2bf8323001218f401b80fb19ba1cbc0c48d38806f138c01b83d480c700041178668806b000436780611e6a1c0c037813b0ebe223c1a7931f00690186000872f0aaa266c1ba897880bb0004030805d00c6023c38783750f19023e0008ce302c5018e00082e700bb018402e813b1fd61d7c447834f0f66018a001c6550dd21a0c0018e090965022e4a485551201019e2308dca80c31b3c02e91fd1e6a2ee202fc6551c65017639180010d9e3cd45ef405789ca0c3c7a54051898e4842022cc711b2610ec6ce4035806a0144016403f8ea600fc63284351b1900fe220842718cd00f60db81db0b5900ee2e1802a806f40ec6b18659083d00ae191805f011e192a005c6cf2046002a013c8750e21005622084471b1d002e005802b066a07cc80980270002015c0988223044a4b1462d871123fa1b3c1918015007e3d7c79a803707e60e34154863d00b9005601d80270056404c09881f30446316c19183350002015c8ec8225258a1c448fe800b0a7a0184004801521de0fcc022803d22260a3c0338d871a820ebc4ca403d83e608941f983350106088c14b920b007900ee013802b202604c40f9822318b60c8c388800b066a000402b8225258a47f4367838d055200ec01f8f5f1e6a00dc31e83f300bb1bf438e86bd06521e741ea403f80560cd4013800103e608949628c5b0e2247f4005806100121bd42a28265002a05946d890ef034500ee0158335071a0aa40139013026207cc1118c5b06461c4400580830002015c8ec822504024b148fe86cf0a7a135403080090d8e005436890ef07e600f4889803b030e1484091874b00ba35241d589a4807b4b1400086cf0e3a0ca4068810d087e06ba01dd06112da16aa015c0010016009c015834d04020894007803b01361c4201dc001004e00ac1a7813b00ae022c1a682251ebe19541f9853d0016085c96285c10292003c01b822302621c0401d817d012200fc2454037806e00f488986ac8117009c015834f02760d3411280010156009c015834f02620d3411182170016015c04b871101ba02340458761032e1b0435d81928137216c43088551d0e213a04bc02700560d341a780010276089410092c5001600240308015012e43bc1f98d930e9a018204bc11b01d5011616280af008a05da048c5a3246501be39687908057009c00586c30ec21c4400f8063004e002c36187610e22007c19b802a80c70d2c10f8035867200b4085806317b500ae065862302a600da00ac00b000201ba005c0270016316c388800100ae0cd480991d903e6)) (q (ReplayFast.packedGroup 6 0x12c14a853b0c4500de105810a806b028c30385b1219e03cc01b86f704d62c4c113865d062a069c35786a911d212f401a83db230a2cc201bd0cf01e6181c2d880a30dee09ac5898227075a459401b87f90ffe08043e787d90e4a060c232835d07ae02c44748b310cc602fc09484b522f1028e37b8b13044e03ec07880a30de2094445c83ad0a8e433c07e84ab1b86375c25f40a3844e05dc37b80fb0c0e03c447b87f90f9e16c486788b711d2151c3ff872504d62c4c088841d1b7210040c483ad062a063405180f9042a030a0c6c1df2602354a0c4c5b10956450c2e48dc30d4208041eb82f90532444c27641878d9a0bfc316859483070934183416d8de205b2050c0a105a5031e199834d0436031c71540a18052006411a403d862a197400582270c0e16c436a818309721304332818701420b54061803d1d42148414886fb047648220c3c00b0c0e1b542d886f72406089c1008e330c8a14cc1ee93770df5060e00586f70cba23a42ae8e330c8902760aa919080af002c37b826b044e1714474818300c61574322863b0a72067c267827900ae195c11c8f65264214948b583010aee02720c1c00b0dee480c47483db094e171410082150442173c3e987cf0ffe1fb434e86651dd62cc445a855d0a42191435b86570a0e3f520bcc13f0eb905de0b580fa806700cc0b9c51102df0554807401780e2005a0b5c5570c8905a600586f704d602fc8c481a90d1e02720b3c6f10b7613cc1b286c5061d05965bb837b143d01c603883e508a60b0423a40a5a42e057204cc655014a026432a83e508a611ba0a9c0a92066054c0cb400582de001204fc65508e6191c7cd809f073d005e10a8221002e0bfa0b1c00100fb01f430f85c5038d03e6088851a80fb0184800935b00fa47748fa40eda32602aa059d25512f101f602f8061200202ac8c98061076a02ac5b5869901f207340e980b300fa22d43ff872501da0eca0aec8b50ffe1c943ec87f90f9e1b4c2d8902f2182472c8b086670bd2179c1418e81042103b632a81cd05f20e148ae86b501d902ce32a86b50d6602cc24c415995c22b8a0a9c11916fd03b622880ec829b00c48ba4099813205ca0a4cefd17d102ce32a80b326e90186030873706e21df207cc6f707c1025632a831d09721aac04a83b681330aac2b8409583a20262011c3330de61b3c011406380c6025437b80f911d1051624088f6828303cc9014129817e02cc7c541238c42241a015c19f005623ba08ec67106fe16e207cc0f900c73e9c03140f9812a1bdc2b0901c81db199432340d58b761632058d1cb0846435a04ac095077e03b204ac11d1f4e04a47f4811d012a0e2c22c80bf024e03e40724095812a035448e409580ca1c7c0a0911d0162048c08e8795012a083411388b50ff21f3c81781170de2094411388b50ff21f3c85c812107ae04ac59c84ea812b089c3bb877b128e02541068cc2828304747d3875882734da44ad412f926204b62a9892a82531d641be892b0ac223fa091c11d1f4e0194091911c824f1a2c7c541238a721ada08ec11d000202aa08ec11d06e21a0208ec00b0eb1046e91b870912c9045e31f8916822b002c3d440718b8201c2088c4d1025903f6364840a81bb1b347f140b19e5e03f406e80b082171bdc80e856111d103ee9ae896081e714b433d837b12b903c65ab837b23f503b60b4814c80eb47ec1be807481d71b0409c84ea81a7034c19640dd8b5216b429c8be081ab15844e640bb913209e426785390176186409f40d386fa1c5a05cd2b70a624db43b940af817224e2055c67f06ee0df44a8409983b203ca031c0630d020dc43ac407d8dee43f2032c6531fdd018e7d3800101550036246800c80bb1bb4266404182620ccc367821b00ca16541e88a56802324d41bf899e801b02bc199800b0d9e003481a907b0dda1c4c9a091de801b13c43678f350d9e3f8c36780af002203c402e80eb02761bb4199874f026e002c02085d7001a0444031400d8016003202ec6ed0666002c3678aed0456087432985b500ba18c494140418dda0ccc00586cf0e063cd432b8653021e0104027c13708d101063768041009d0176329937d00b9004600880af013201f419986cf1f16232c0f4850905c9026600880af0dda0ccc005807d013203c40f6866d01aa034c06e80eb018f1f4406340d3866618bc2fa409980fa004405786ed066623bc26781f901da1c4a008c0af066600440f181e880fb02bc37692ea80231b3c057833301d6026413a8011027a04d4078821b0cfa034c03e40f9906e158440b409981d602bc3768333001603c40f383670cda037c012401181d604f405786ed0666002c008846901e1004605780eb026a0ccc367801104ea41142708098802303ac09a80af0dda0ccc00586cf00221b1c26880f10fd213f2078cfa7015d0046057801101d502669be84fd01310046005801080fb056c0f4400d80fa093c00640ed80161b3c1728e2c81d738ac05740dd80161b2a064d26f018b49b495340c180160a9a006c00d0a4615043ed404f809e2f6a059c68b0d120392057c001001649bc055c0ab06fe487a055c00b0d19026e005825922624d7a04bc05b069a086c33e408fa48224ca03ac9330a5624ba033c97906e6266a009c53f1c51002e11780670016409c009406f8a9e266a033d0b70027004c92f4063801a) (ReplayFast.packedGroup 6 0x2401d902717861a5c32a87630b061ad41858385096a114404f8e448077409c021400980520024009800300be01b2004c0030052409c366800900763cd4523403b8d9a1bcc267805717aa01c4054803b03d501c62678ff70d9a408c038833f02dd01c60ce8021a36a008202bc33d049207c40fd81fe8013015c36685c5204600242a383610b0a01ac6e3405780ae1b3479a8e2300db40040c5405784a21bc41b286c51c4601b403886cd00ae03547fb8a5e80af16ec20a845300ad01c67118bd480db09443788365067a151c0b3811117a901764d5855d25da26a202bc3e507a900e691d8be6806f27842a789de8053409c014402b8a9e27c2014c003233a000c00586cd13ea154c79a88e88033000c92489fe802f1f343e78dd10fda199c1d4870a8007005c00180390b8a006401482331f4e00ac01b8002807300ac001800b006f1bdc1358cdf1fb900ae0bd80038006000401580e90006400401c402b800600e4015900100d900ae00180390056400401b87770aaa277c29689ae805700e40018017044e1714015805d00c6015c94388b50ff21ffc3e787750e4a173c02e8231044e01b4366817f0ec6408c17c80af0d420aec2108f9f188101b6243837d0ef9018e1068206805700e43668003044e01c445a87f90f9e01b419d8703212600ac80092930caa03fc031406d80e2000c01c801700da4004045406d844e22d43fc87cf00ea40043be820d008e40bc35e86c10d8a0d941268ddb04a2045c04a806c80e3000c01c807100eb116405f838b024e0392038c039000640043a0403980060004001849b00722ad401c81590072005c1138627159222d43fc87cf024242e426e89d10a9e274a01cc003093600e49b1854f007b156c48840398072148401e89ed0aa6270c0888343099e402c1878133068100f629a8614807300e401e806f92be153c4b0403d86fa178201cc017007201bc1138071007a01d48c484830132128c040854f116a1fdc3dd8ad715ee2be45bd815c81032bbc82d8af080eb01bc038803d00061b3404884ef099e3fdc040854f00ea464c57c4075802e089c0ae807515ed02062678ff709de000c366808123262bc2040c017044e0574040409180de01c401e8227116a1fdc3dd86d300061b3400b921b1ba6464c0488af915d2199c05b8af71fee01d2048c227116a1fdc3dd8dd10da61b3400b854f15ce2bc405b80a51fee02065778075828e035201ec227116a1fdc3dd87f90f9e1b4c37b820d007a011c817921b0d7a1b141b28251016e2792038c9f70a9e2802037d1d72399017649f837d123d015e24d800380ba000c02b800b0606048a02ec00300ae002c1bf847f0245015e001800b129e265c1bf804b925a154449840378de609e444c813f067e05541b482510175000e01b86f700060c0c80e403786f61bdc00186772039000e01b864500062fea01bc04b000600dc37b853904f22264099899b00ae154c474405782220d02025c00300962fec322404b8dee05040018955002e2504113804b13321fe489b404b8f9e1bdc5898227041a011c81786bd0d8a3a8c30340478f9e048488190b88007000c322837b2341000e1bd80370006226409982790a720d04088878a80071bdc0a0837b12ba1b5c3668037044e1bdc37d87f90fee1f3c6e8804700962cc402e8017044e000c32a81290c0e12ec0488e3080970dec4af895d0dee2c4c22e89532046462408d83ac808f0dec3c5403d8f9e048485c812b07ae4364805403781f601bc07d837b2495005e32b8016806b086c038867c802f401400b8035200203a400b8e33008e0eca01ac017007a0c4406e80350cc6034a01ac017007a0c442e280a1002e00f418880dd017200d48a780af05f200dc378822709364a1c06988b501521ffc1ca872506121a840e684a302a611da01ac03d008e00d452540478cc60b1c0314035802e00f418885c50142005c8a7803d06220c5c01b85c509364a1c025803500c61bc42dd8395014e011a01ac4cf0d9a1bc40a687fd057a095411a80e70069012e00b914f007a0c4405782f9006e1bc41138075116a1ffc39285bb22ba19947ea8e090bf1011e26786cd172205e42c64037802e453c113803d05f20c4405780370daa037405c86fb0ffe1c948ae86650cce3e2c943403d8766005a01dc221007605cc17f403b8cc601c201bc93706fa259201ac5bb072a00ea00bc2270dee2c4c1358035002e00dc12890cf013a09e411086450d3e012c1ee83ad1826375c02b4037802e00d437b8b13044e181c867803d075a00dc322853307ba051201bc6d509de1bdc7d0819f16620f5c333815d218202043e6842b0faa080a00bc0350dee09ac58980fb002e094404e8221052a011c2ab864501ee039c01b409d84a20a143118511013a0bfa01bc0170dee2c4c07b86cd219e03ec11382510a6a00d437988b9075a12ac13585c511d212fc1ed8dc31b5a0954990804b0382061a00bc0fb02d61bdc867860701f614d471787f90f9e0d7447486630ffe1c942d8826b1626089c0b280a9006e0eb418a80c30402005c2e640378956450c8a886a0806b1bdc58982270b8a00d412890cf01e600dc322854507ba36c4025822122ae3d242de8b14806f1bdc01b820b11d1005e1eb8016806f1bdc58980a3006a094407b80b1006e080486780f302d210343698b308163))) (q (q (ReplayFast.packedGroup 6 0x6e402b853d216e000c800808123e20e3c1c6817116ea163c2d485a103aa021c176901324b2318a040d00100361bf438081b900ae14f420f8003216e003c008807582ea24a44c9800b0c6500460a180111b2a10d4635401b83723a8400d8e791d2e002c012401b8dfa1c040dc80570d7e01d400d407d92fe0db44d0407580ea1daa00dcea1033637fc00d802c80eb3a84001819b033206cc0818f2d010614041494071801e0582027c04f130101ae001869880cb196c0328f5f0039019600189510cb601d40358e2300e225944b183b306320c7401482311242182c11e806480d701ac4b44075800612e48d28969015601f418e82a512c501c637e87010d761b94182854280db46844ad406b800603b400e401f8062007c11b40278e02009a01bd1e9006d01969158d5880bf25344b18205126901762358085203d016e2d1814b0dfa1af427540578dc61bbc2a24047800625dc497804706e600044cc405381de3952028c00b004d013e4b3836d1345011e497836f12b901160fb838c808311e41cd40218042011400184c5137100864db80450042202c37e86bb0d7a388c4da805d037226c42ac89a9060a26cc2588605008e250a010c0410dfa1b9471190b7137600844d89001037202f2022c0410002255a020c0410087264c00186328083000c005804102ea29b2020c00b00820dcc49440418006002c0ba8a7a807704ec39d403792a206ac490403384e20a1c623402780060322012c19b032e0464987401d8006452a009c013084e110461c4015808a0054635843918c900665348a6a8027350c21a8c368023111c2168c668013002c3b54007883e10740688c428007001c9be80070006213a003c0130012001c7d380d9043a00cc0d840098032001c37980130016000c37e8010800f001c0048013066600ec82283c104fd0026003801300121bc4005804f0006006498a80108013004c003803b02da001c0098333160e094c3678275089d001e00980070032468c00e40078026009400c83331c56002c7d3813100ae1aec376801d0ca60024013800b1f4e194c004821d00a638ac098800701be3b62012c013004a002c0008037023a00dc0128043070d00de0098037008200ec10e805104fd009600980370076010410e865f0666002c359802480a708ac7d34043806e004c3738333001638ac012821d1f4d01067d38012807738ac00940378026006400ec00b00060074008c011140d0076199800b0dce0074715813500ae3e9a00cc0010027000c00c9027002600da019c5b7006500de2a58a0680330064009d26500250066001801905ba4c5400940199fd2004e00980190dee00dc4748553008100de009801900063cec16c4019803240043bf80192002017c074401380ca004a01ac53900e500ae3df87088027004c00189d50aa227ba009c0030032004c50340198032180a010c9ad136e485c4da401980560064010936d12c1008600c802b006a03ea00cc0192346008201ad1930043166c010802b06fa2584010802b06fa492a015d027007627fa010c02b126600ac5f3802b239a00ac01a805b26c6133c32f83eb20223fdc8a480eb0266008201ac053005603ec24d802b00a601ac01a902700da148c02191630fee1eec90d89d3006e132c4fd406d8d2601ac813854706c2008c25f81b480d700ac02dc00313f1014e015902713fd010e36b86d517dd00ae2ef802b0a9e00ec020c99b06f6257a01dd027249100ae24d80190956409c01a854f0056456c29a8af50d260202015c035204e00ec91a85350956416c015403b8a9e300c2a7803500762ffc255860f0cce1a743f687830ab2153c02191c117a240441f580eb0cbe04ac2ec91b5040206fc5a7403b8a9e12ac133806b002e2ffa01ac6f10b66474c1288b15093e0ecc1c2803b0baa09fa011c111069208649ac40198a9e000c4f740178cce3c42004c1ed0c61000e001902710be005c378806d204e002400185c50032253c7d38e2b009e01045e14019802e1bc40368333022601b400c8333002e38ac3678275012d0066036833300121714365801700da0ccc00485c51c563e9c583813d1e2d005e03680191f4e080471581370262002402980010de60ccc813800d0d9e000c2e2902306b2283430884d502a2005c05681ed064a3a5c622401980a61bcc00c806d066600242e280230d961b3c44c8135099e09e41ac40238666195c0638fa700b600d401140538b8a00240368053129e007435d86bd1f4e08047158137026201d4813800d0d9e000c8118a0d0c22005c045821b00e2024406090348123195c0488c451e82419c3fd883881234a5c084408b8d9e408c09b8f17064a0252029d02700120244045806d0666002402986571f4e086c01286bb0c6238cc0f1836280a7022c03a806d204e00343678009000617147d3820120462834029801795062ac400b8aac80a71b3c811832500a63c5c04ac115188902462e2824e811738ac0364075800201b2038c657029e18c2036c009204e2c4c00180192002061200cd0270031018e496855d12550076199801d1c56009410d8fa6802f005c817401d8666013c00e8351021e015e1b2866d06ce037c0ad404f86663e9c0278e2a803b0074012c36706ca02d4012403b82ae0d8a014c063123e082449f400980060024813885e801300a424d80290006) (ReplayFast.packedGroup 6 0x25e2017c00300cd0066001922c8023000c1be837114e100260068009001a00643708003001a0044009836f105206b2016c05513961954719919c803b0dc400e400da16e003200ec00b00250046008893d009600741f685e08023012c00e86c9005200b449a800312463f8c008802f127240b449b8f3f0a7e24cc2ac92ed125500be241804a8053012c014812f103a00ea014c805000200a449d88ff0ab606e4499401d927600b449a8003003900b64988f3b025900ae0008012803b1bdc00e402980060312012c06b15fd008e0018244803f00cc638826f1ad500760b1801c8027004c4b18f3b0f15006e00e878b0026483c4b14013803e004a00bc6f70011004e0098009000b01b437f802912ce005c0028bf112c1001601489670036005c251806d0a7e08fc0db85ad12ae129c4ac8ec712d6258c0148967002624842b1821312ca208c06880048037005c251806d0052259c71189570956129c4b089590a7e08fc2d683eb069204445a98f2d0111005e4b5895d0dba01b40148967004a388c4ab8aeb002e2592009c0130036388c4b2401b802601b437f896b0db6255c0148967003625842558aeb002d006e009895700da00a44b3896b0a7e006c4b1802312ca00ac35e86e509ca25741eb802c8057004c89c806c80471b8c89c401b80da004c29f89570052259c4b58823004a008c25389588027255c03689690026258c017878b0d4e006c01a802a805f25a400989631e7646fa016c61b06f100ae4b2895d0052259c4b5895f246e00ac5bd402980ca1e2a012c53f0a7a009479f8964804b257436e8957246e005a00fc01312d2007c03740138dee004a00fc3ed00d9004e2e280130039006e4ab85210a5a04e4039895c802b00740008008802300a402f4007800e004400189ff011e476c0058960802300440038003216e00548f1836f1c461bf4500893313f61afc4d8801b073a263c1c6838f23262dd494889fd0c1e010200dc011002a001c00191e30dfa1b944f08e2313f61c044d884010a420dbc49990b71402464c4fe870b101a1ef416689ec802b00540038960802b0044003800b12660dcc000899c8027000c0b1924c8023001c001897b10520044009801d1306058c4be85590ab625cc482830507d603aa009c0110006001c4bd90b70dfe26144bb856912e2004c4be8893130212ac9a68e2312fd004e0018011002625cc7d583048027000c0038078802300e4003c0070026004448d81b901d1004e003801303724474976801383020046003800300c1001e001900100ea16440bf9001003a14f437e86e3000e006c38085a30b3a107c00882d70006037c0af80cf002a3b9400f81b9216e1b240098347004a183c02784b921924d4c5f44025800601f2009c0cf1dca000c06f815f003a1b240188013134225944bf8373001624da009cc2705ae05fc2c8860f0c2e1824012802f080200b46a58c811a3a068407780131e4a19ac6b882f71b7900c6023800b12b900be4b5800b127900b630b82d70ade15b40098c391caa03d463082f105de024a009c05900a6004c9998cc0804b216441088671099007e613801d216e000c016802f06e60db4012800b008e24f449b881b003d00be6138827130a25dc00f897e805b309c4d38999105e007c4d04025984e25744b589651042007e20083a51b7635340d2856d00a500660018036802b400400e80030dfa1afc1a680372002007437e86bf069a001c380801b0b4606e400a805705310056800801d0dfa004406780070dc61aec00d90b705da0c346f8904f09850046001800720020074380801b0dfa1b8c35f859d0b461acc008808d0032033408681070bda1c740168119026e0d3400a817c8033000c0039001003a006c38085a30dfa1acc008808d216e14f40dc86e3083e1afc2ce80e502e2007c0cd91130032008426b8467001e00fa00cc01d216e000c35280830e3a23d46228929003200fa00fcea1031e11ac1a784c30d4a00b2008c197009a040402e4009800602ac4b482611305001e8008009000e12dc07180d701c212d40688003003a06e437e86e300220cac12d8c4500c500561c682c30ca64412008c007003a1bf437180030e02168c0dc86c9001212dc07080d101c6002c38e832902923d7c0658295057e0b2402288388013001c0688ea11d6e3c540048b8d003a1c040dc805b0049001e06880e30006014437e90010d7e1b8c003838d1ebe2dd4008807f024a4962008c0512002038c7af80d1024a004400180510dfa1b8c80080e30d7e001c1c68b750a7a034492c8c45005a24a480982a3254a201a008c00300a21bf4371900101c61afc003838d16ea3d7c0dc80d1010a4964016834d0f660b0c2e89104800f014437e86e32002000c29e90b701a2038c00f800711ea1c7462280191252004492d8014800f1bf437190010a7a42dc0038eb70be604540388042805b000c47a871d18c5007e02886c90e06014437e80e320021b2404085a921d6002c37186bb000614f40dc90b700860214038841d000e00c40179177019600b4163801f216a4452038d001000601c2042c0d101c6020c194888507f9020e8d291d107e5020602890010e02000c0dc90b70b3e1274040800b00ae003c00883fe8103038406880e301ae43b427f832a80a3400400ec0510039015e75080248037006c37e86bf0e02)) (q (ReplayFast.packedGroup 4 0x8c0058a7c801b000c0068009016500360168701001a14fc4e8855f1221003601e89ec8013002c0148005800a0ddc01680030012005c711809a80130014004835b04c609c400a825f0006003408f8d0126220d4c009400d800a00241ab826904e2007c03d8d86801300540098001001a01a44588c4504be00ac19280150012007c0188012801b0054009800d004e008462a825f000600949889013001e35aa012c02100820012010c02b000a0ddc00a802f004200d40124021805600141b98015004200cc01ac27d000a097c01a8d55020a036c03b8352806b01241b5402f84be22c46228009003e00bc010802b000a0dcc00a825f064a00c4019cad10c522b32018c2bd00063fb4007402f803e097c0048c45116200ac002837706e60054001802f064a2b4c35c88fa805f0004015800506ee0054012cad90049008601580151c46008400086170c522bf2015c4f1002d009e015801586fa00ca002c02f0b2200e43828015007e00dc002401584be0054018802f006a000412f80268073000c01c801784be005c01d4039801a2612017c02f0a9e00e201fc25f002900ee01980128073000c4bd4033806600dc1b780030ab24bb44b9403786de000c017897b0e020dbc01ac0030a7e1ce2019c00306de260a017c03106de00ac01740318006) (q (ReplayFast.packedGroup 1 0x266a000c001000a15644f64005a0020032000c00125da2702001c00900320e9c00d4001805a000c0058979003a0014008800114cd002e0028003005a) (ReplayFast.packedGroup 0 0x10a9e001a000c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29784 : (runProg 6 (evenMask 217) (s29784,get4 s29784 0) p29784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h94 h95 h100 h109 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z4888 u12 12) u76 76),Z864,Z864⟩,⟨Z1773,(R Z5831 u109 109),Z1773,Z1773⟩,(R Z2664 u116 116)⟩,⟨⟨Z194,(R Z4160 u109 109),Z194,Z194⟩,⟨(R u28 Z987 28),Z5122,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1987 7),Z6866,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2860⟩,⟨⟨(R u71 Z364 71),(R (R Z4734 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1204,(R Z5419 u100 100),Z1204,Z1204⟩,⟨Z2222,(R Z7213 u116 116),Z2222,Z2222⟩,(R (R (R Z3123 u92 92) u116 116) u128 128)⟩,⟨⟨Z653,(R (R Z4810 u12 12) u76 76),Z653,Z653⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5653 u100 100),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2444,(R Z7698 u95 95),Z2444,Z2444⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3987 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z902,Z4955,Z902,Z902⟩,⟨Z1817,Z6726,Z1817,Z1817⟩,Z2681⟩,⟨⟨Z289,Z4316,Z289,Z289⟩,⟨Z1044,Z5173,Z1044,Z1044⟩,⟨(R u71 Z2023 71),(R Z6892 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4752 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1228,(R Z5452 u100 100),Z1228,Z1228⟩,⟨Z2242,Z7283,Z2242,Z2242⟩,Z3326⟩,⟨⟨(R u7 Z710 7),(R (R Z4833 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1576,(R (R Z5685 u100 100) u109 109),Z1576,Z1576⟩,⟨Z2489,(R (R Z7792 u95 95) u116 116),Z2489,Z2489⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4018 u12 12) u76 76) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z5005,Z940,Z940⟩,⟨Z1834,(R Z6804 u116 116),Z1834,Z1834⟩,(R u117 Z2758 117)⟩,⟨⟨(R u7 Z314 7),Z4464,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R Z5253 u100 100),Z1108,Z1108⟩,⟨(R Z2078 u100 100),Z6939,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z488 u76 76),(R (R Z4771 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5509 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u100 100),(R (R Z7459 u95 95) u116 116),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3390⟩,⟨⟨Z773,(R (R (R Z4851 u12 12) u76 76) u109 109),Z773,Z773⟩,⟨(R u1 Z1672 1),Z5714,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7843,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4048 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z5046,Z971,Z971⟩,⟨(R u46 Z1935 46),Z6832,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z331 71),Z4600,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5374 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z7055,Z2171,Z2171⟩,(R u121 Z3045 121)⟩,⟨⟨Z545,(R (R Z4792 u12 12) u76 76),Z545,Z545⟩,⟨Z1387,(R Z5596 u100 100),Z1387,Z1387⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7562 u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3495⟩,⟨⟨(R Z809 u76 76),(R (R Z4869 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1734,(R Z5766 u109 109),Z1734,Z1734⟩,Z2620,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R (R Z4895 u12 12) u76 76),Z879,Z879⟩,⟨Z1788,Z5855,Z1788,Z1788⟩,Z2669⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4179,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z997,(R Z5128 u100 100),Z997,Z997⟩,⟨(R u7 Z1995 7),Z6874,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z5431 u100 100),Z1210,Z1210⟩,⟨Z2228,(R Z7225 u116 116),Z2228,Z2228⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u46 Z661 46),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5661 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2450 u109 109),(R Z7725 u116 116),(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3992 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,Z4969,Z907,Z907⟩,⟨Z1822,(R Z6762 u116 116),Z1822,Z1822⟩,Z2685⟩,⟨⟨Z293,Z4346,Z293,Z293⟩,⟨(R u117 Z1064 117),Z5181,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2044,Z6896,Z2044,Z2044⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨Z436,(R (R (R Z4756 u12 12) u76 76) u100 100),Z436,Z436⟩,⟨Z1232,Z5457,Z1232,Z1232⟩,⟨Z2247,(R Z7298 u95 95),Z2247,Z2247⟩,Z3353⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1611 28),(R Z5692 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7801 u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4023 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z945,Z5011,Z945,Z945⟩,⟨Z1838,Z6810,Z1838,Z1838⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z318 71),(R Z4494 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z5285 u109 109),Z1118,Z1118⟩,⟨Z2083,(R Z6980 u116 116),Z2083,Z2083⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4776 u12 12) u76 76) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5531 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7466 u116 116),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3425⟩,⟨⟨Z782,(R (R Z4856 u12 12) u76 76),Z782,Z782⟩,⟨(R u65 Z1695 65),(R Z5725 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7850,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨Z141,Z4104,Z141,Z141⟩,⟨(R u28 Z975 28),Z5088,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1963,(R Z6850 u95 95),Z1963,Z1963⟩,Z2833⟩,⟨⟨(R u7 Z335 7),(R Z4628 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5383,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,Z7147,Z2186,Z2186⟩,(R u121 Z3055 121)⟩,⟨⟨Z609,(R (R Z4797 u12 12) u76 76),Z609,Z609⟩,⟨(R Z1391 u92 92),Z5601,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2407,(R Z7602 u95 95),Z2407,Z2407⟩,Z3503⟩,⟨⟨(R u1 Z817 1),(R (R Z4874 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5788,Z1746,Z1746⟩,Z2635,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R Z4909 u100 100),Z887,Z887⟩,⟨Z1802,Z6030,Z1802,Z1802⟩,Z2673⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4216,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1017 u92 92),(R Z5136 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2010 71),(R Z6881 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2876⟩,⟨⟨Z387,(R (R (R Z4743 u12 12) u76 76) u109 109),Z387,Z387⟩,⟨Z1219,Z5437,Z1219,Z1219⟩,⟨Z2234,(R Z7262 u95 95),Z2234,Z2234⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z689,(R (R Z4825 u12 12) u76 76),Z689,Z689⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5671 u100 100),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2454,(R Z7772 u95 95),Z2454,Z2454⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4000 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z912,(R Z4983 u109 109),Z912,Z912⟩,⟨Z1826,Z6772,Z1826,Z1826⟩,Z2689⟩,⟨⟨Z297,Z4364,Z297,Z297⟩,⟨Z1077,Z5192,Z1077,Z1077⟩,⟨Z2054,Z6900,Z2054,Z2054⟩,(R u57 Z2946 57)⟩,⟨⟨Z472,(R (R (R Z4760 u12 12) u76 76) u109 109),Z472,Z472⟩,⟨(R u57 Z1248 57),Z5471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R (R Z7368 u95 95) u116 116),Z2254,Z2254⟩,Z3373⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5699 u100 100),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u57 Z2509 57),(R Z7813 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4030 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z952,Z5018,Z952,Z952⟩,⟨(R u117 Z1900 117),Z6814,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z322 71),Z4516,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),Z5349,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R (R Z7007 u95 95) u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3018⟩,⟨⟨Z519,(R (R Z4784 u12 12) u76 76),Z519,Z519⟩,⟨(R Z1339 u94 94),Z5576,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7483,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3441⟩,⟨⟨Z794,(R (R (R Z4860 u12 12) u76 76) u109 109),Z794,Z794⟩,⟨(R u65 Z1703 65),(R Z5730 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2605,Z3778⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4128,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u28 Z979 28),(R Z5094 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1972 u110 110),(R (R Z6854 u95 95) u116 116),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2850⟩,⟨⟨(R u7 Z340 7),Z4668,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5394 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,(R Z7168 u116 116),Z2194,Z2194⟩,(R u121 Z3059 121)⟩,⟨⟨Z628,(R (R (R Z4801 u12 12) u76 76) u100 100),Z628,Z628⟩,⟨(R u28 Z1398 28),Z5615,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2425,Z7615,Z2425,Z2425⟩,Z3519⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4878 u12 12) u76 76) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5800,Z1758,Z1758⟩,Z2656,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3978 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z894,(R Z4929 u109 109),Z894,Z894⟩,⟨(R Z1813 u100 100),Z6718,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2677⟩,⟨⟨Z269,Z4256,Z269,Z269⟩,⟨(R (R Z1022 u92 92) u116 116),Z5142,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2018 71),Z6887,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2888⟩,⟨⟨(R u65 Z418 65),(R (R Z4748 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1223,(R Z5447 u100 100),Z1223,Z1223⟩,⟨Z2238,Z7268,Z2238,Z2238⟩,Z3318⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4829 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1560,(R Z5678 u100 100),Z1560,Z1560⟩,⟨(R u46 Z2469 46),(R (R Z7780 u95 95) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z916,(R (R Z4994 u100 100) u109 109),Z916,Z916⟩,⟨Z1830,Z6786,Z1830,Z1830⟩,(R u117 Z2748 117)⟩,⟨⟨(R u7 Z305 7),Z4416,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5222,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2070,Z6912,Z2070,Z2070⟩,(R u121 Z2953 121)⟩,⟨⟨Z484,(R (R Z4765 u12 12) u76 76),Z484,Z484⟩,⟨(R u121 Z1271 121),Z5492,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2269,(R Z7393 u116 116),Z2269,Z2269⟩,Z3384⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4847 u12 12) u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5709 u109 109),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2542 121),(R Z7828 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4039 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,(R Z5033 u109 109),Z967,Z967⟩,⟨Z1924,(R Z6820 u95 95),Z1924,Z1924⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z327 71),Z4541,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5361 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u109 109),(R Z7029 u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z540 u76 76),(R (R Z4788 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1347 28),(R (R Z5590 u100 100) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7499 u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3471⟩,⟨⟨Z804,(R (R Z4865 u12 12) u76 76),Z804,Z804⟩,⟨Z1723,Z5754,Z1723,Z1723⟩,Z2611,Z3789⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4140,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z983,Z5114,Z983,Z983⟩,⟨Z1977,Z6859,Z1977,Z1977⟩,(R u117 Z2854 117)⟩,⟨⟨(R u7 Z344 7),Z4704,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5400,Z1182,Z1182⟩,⟨Z2212,Z7185,Z2212,Z2212⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4805 u12 12) u76 76) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1405 28),(R Z5630 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2433,(R Z7628 u116 116),Z2433,Z2433⟩,Z3546⟩,⟨⟨(R u65 Z853 65),(R (R Z4883 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u100 100),(R Z5821 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2660 u116 116),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z869,(R (R Z4889 u12 12) u76 76),Z869,Z869⟩,⟨Z1779,(R Z5837 u109 109),Z1779,Z1779⟩,Z2665⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4168,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z988 28),Z5125,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1990 7),(R Z6867 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z365 71),(R (R Z4735 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1205,Z5421,Z1205,Z1205⟩,⟨Z2223,Z7220,Z2223,Z2223⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z654,(R (R Z4811 u12 12) u76 76),Z654,Z654⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5655 u100 100) u109 109),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2446,(R Z7699 u95 95),Z2446,Z2446⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3988 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,Z4956,Z904,Z904⟩,⟨Z1819,Z6751,Z1819,Z1819⟩,Z2682⟩,⟨⟨Z290,(R Z4322 u100 100),Z290,Z290⟩,⟨(R Z1046 u53 53),Z5175,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2030,Z6893,Z2030,Z2030⟩,Z2914⟩,⟨⟨(R u65 Z428 65),(R (R Z4753 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1229,(R Z5453 u100 100),Z1229,Z1229⟩,⟨Z2243,(R Z7285 u116 116),Z2243,Z2243⟩,Z3328⟩,⟨⟨(R u7 Z713 7),(R (R Z4835 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1578,(R (R Z5686 u100 100) u109 109),Z1578,Z1578⟩,⟨Z2498,(R (R Z7794 u95 95) u116 116),Z2498,Z2498⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4020 u12 12) u76 76) u109 109),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z941,Z5007,Z941,Z941⟩,⟨Z1835,Z6806,Z1835,Z1835⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z315 7),(R (R Z4484 u100 100) u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1109,(R Z5260 u109 109),Z1109,Z1109⟩,⟨(R Z2079 u100 100),(R Z6957 u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1280 121),Z5511,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7461,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3413⟩,⟨⟨Z774,(R (R Z4852 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7844 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z972 28),Z5066,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,(R Z6837 u116 116),Z1937,Z1937⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z332 71),Z4616,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5375,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,(R Z7059 u95 95),Z2177,Z2177⟩,(R u121 Z3046 121)⟩,⟨⟨Z599,(R (R Z4793 u12 12) u76 76),Z599,Z599⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5597 u100 100),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2401,(R Z7586 u116 116),Z2401,Z2401⟩,Z3498⟩,⟨⟨(R Z810 u76 76),(R (R Z4870 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1735,(R Z5767 u109 109),Z1735,Z1735⟩,Z2623,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z881,(R (R Z4896 u12 12) u76 76),Z881,Z881⟩,⟨Z1789,Z5860,Z1789,Z1789⟩,Z2670⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4180,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z999,(R Z5132 u100 100),Z999,Z999⟩,⟨(R u7 Z1996 7),(R Z6876 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u71 Z369 71),(R (R Z4740 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1213,Z5432,Z1213,Z1213⟩,⟨Z2230,(R Z7239 u95 95),Z2230,Z2230⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z663,(R (R Z4816 u12 12) u76 76),Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5664 u100 100) u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2451 u109 109),(R Z7728 u116 116),(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3997 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z4971 u109 109),Z908,Z908⟩,⟨Z1823,Z6765,Z1823,Z1823⟩,Z2686⟩,⟨⟨Z294,Z4348,Z294,Z294⟩,⟨(R u117 Z1067 117),Z5184,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2047,Z6897,Z2047,Z2047⟩,(R Z2928 u128 128)⟩,⟨⟨Z440,(R (R Z4757 u12 12) u76 76),Z440,Z440⟩,⟨Z1233,Z5458,Z1233,Z1233⟩,⟨Z2248,Z7329,Z2248,Z2248⟩,Z3355⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1612 28),(R Z5693 u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2505 u128 128),Z7808,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4024 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z947,(R Z5013 u109 109),Z947,Z947⟩,⟨Z1893,Z6811,Z1893,Z1893⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z319 71),(R Z4496 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R Z5319 u109 109),Z1121,Z1121⟩,⟨(R u57 Z2086 57),(R Z6983 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z515 u12 12),(R (R Z4777 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1322,(R Z5543 u109 109),Z1322,Z1322⟩,⟨(R u46 Z2299 46),Z7471,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3427⟩,⟨⟨(R Z783 u12 12),(R (R Z4857 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1698 65),(R Z5726 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2582 u54 54) u58 58),Z3763⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4112,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z976,Z5089,Z976,Z976⟩,⟨Z1966,(R Z6851 u95 95),Z1966,Z1966⟩,Z2842⟩,⟨⟨(R u7 Z336 7),(R Z4632 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5389,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2187 u110 110),(R Z7156 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 Z3056 121)⟩,⟨⟨Z620,(R (R Z4798 u12 12) u76 76),Z620,Z620⟩,⟨(R (R Z1392 u92 92) u95 95),Z5608,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2413,(R (R Z7603 u95 95) u116 116),Z2413,Z2413⟩,Z3505⟩,⟨⟨(R u1 Z823 1),(R (R Z4875 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5794 u109 109),Z1755,Z1755⟩,Z2651,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3927 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z888,Z4910,Z888,Z888⟩,⟨Z1803,(R Z6622 u116 116),Z1803,Z1803⟩,Z2674⟩,⟨⟨Z263,Z4236,Z263,Z263⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5137 u100 100),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2012 71),Z6884,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2878⟩,⟨⟨(R u1 Z389 1),(R (R Z4744 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1220,Z5441,Z1220,Z1220⟩,⟨Z2235,(R (R Z7263 u95 95) u116 116),Z2235,Z2235⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5672 u100 100) u109 109),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2459,(R (R Z7774 u95 95) u116 116),Z2459,Z2459⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z913,Z4984,Z913,Z913⟩,⟨Z1827,(R Z6777 u116 116),Z1827,Z1827⟩,Z2690⟩,⟨⟨Z298,Z4372,Z298,Z298⟩,⟨Z1079,Z5208,Z1079,Z1079⟩,⟨Z2055,Z6901,Z2055,Z2055⟩,(R u121 Z2949 121)⟩,⟨⟨Z473,(R (R Z4761 u12 12) u76 76),Z473,Z473⟩,⟨(R u121 Z1265 121),Z5472,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2256,(R Z7375 u116 116),Z2256,Z2256⟩,Z3375⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5700 u100 100),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2535 121),Z7823,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4031 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z5019,Z958,Z958⟩,⟨(R u117 Z1903 117),Z6815,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z324 71),(R Z4524 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),Z5350,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2119 121),Z7011,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3019 57)⟩,⟨⟨Z531,(R (R Z4785 u12 12) u76 76),Z531,Z531⟩,⟨(R (R Z1340 u92 92) u94 94),Z5586,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7484 u116 116),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3443⟩,⟨⟨Z798,(R (R Z4861 u12 12) u76 76),Z798,Z798⟩,⟨(R u65 Z1704 65),Z5735,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2607 u116 116),Z3780⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4130,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z980,Z5096,Z980,Z980⟩,⟨(R Z1974 u110 110),Z6856,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u7 Z341 7),Z4672,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5395 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2198,(R Z7172 u116 116),Z2198,Z2198⟩,(R u121 Z3060 121)⟩,⟨⟨Z631,(R (R Z4802 u12 12) u76 76),Z631,Z631⟩,⟨(R u28 Z1399 28),Z5616,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2426,Z7623,Z2426,Z2426⟩,Z3524⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u100 100),Z5809,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2657,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3979 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4941,Z895,Z895⟩,⟨(R Z1814 u100 100),(R Z6722 u95 95),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2678⟩,⟨⟨Z270,(R Z4266 u100 100),Z270,Z270⟩,⟨Z1023,Z5145,Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6888,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2897⟩,⟨⟨(R u65 Z421 65),(R (R Z4749 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1225,(R Z5448 u100 100),Z1225,Z1225⟩,⟨Z2239,(R Z7270 u116 116),Z2239,Z2239⟩,Z3319⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4830 u12 12) u76 76) u109 109),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1563,(R Z5679 u100 100),Z1563,Z1563⟩,⟨Z2472,(R Z7787 u95 95),Z2472,Z2472⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4012 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5000 u100 100),Z917,Z917⟩,⟨Z1831,Z6793,Z1831,Z1831⟩,(R u117 Z2749 117)⟩,⟨⟨(R u7 Z306 7),Z4420,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5229,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2071,Z6919,Z2071,Z2071⟩,(R u121 Z2955 121)⟩,⟨⟨Z485,(R (R Z4766 u12 12) u76 76),Z485,Z485⟩,⟨(R u121 Z1274 121),Z5498,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2271,Z7440,Z2271,Z2271⟩,Z3385⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4848 u12 12) u76 76) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z5710,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7830 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4040 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,(R Z5034 u109 109),Z968,Z968⟩,⟨Z1925,Z6822,Z1925,Z1925⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 Z328 71),Z4548,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5363,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z7031,Z2136,Z2136⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z541 u76 76),(R (R Z4789 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1349 28),(R Z5591 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7510 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3472⟩,⟨⟨(R Z805 u76 76),(R (R Z4866 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1724,(R Z5761 u109 109),Z1724,Z1724⟩,(R Z2612 u116 116),Z3793⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4142 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z984 28),(R Z5115 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),(R Z6861 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z361 71),Z4724,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1195,Z5401,Z1195,Z1195⟩,⟨Z2217,(R Z7200 u116 116),Z2217,Z2217⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z650 u109 109),(R (R Z4806 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1407 28),Z5636,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2434,(R Z7634 u95 95),Z2434,Z2434⟩,Z3547⟩,⟨⟨(R u65 Z854 65),(R (R Z4884 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z5822 u109 109),Z1763,Z1763⟩,(R Z2661 u116 116),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,(R (R Z4891 u12 12) u76 76),Z875,Z875⟩,⟨Z1782,Z5852,Z1782,Z1782⟩,Z2667⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4172,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z989,Z5126,Z989,Z989⟩,⟨(R u7 Z1992 7),Z6868,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z366 71),(R (R Z4736 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1207,Z5425,Z1207,Z1207⟩,⟨Z2224,Z7223,Z2224,Z2224⟩,Z3211⟩,⟨⟨(R u46 Z656 46),(R (R Z4812 u12 12) u76 76),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1447,(R Z5656 u100 100),Z1447,Z1447⟩,⟨(R Z2448 u109 109),(R Z7701 u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3990 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,(R Z4958 u109 109),Z905,Z905⟩,⟨Z1820,(R Z6755 u95 95),Z1820,Z1820⟩,Z2683⟩,⟨⟨Z291,Z4334,Z291,Z291⟩,⟨(R Z1049 u53 53),Z5178,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2041,Z6894,Z2041,Z2041⟩,Z2920⟩,⟨⟨(R u65 Z430 65),(R (R Z4754 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1230,Z5454,Z1230,Z1230⟩,⟨Z2244,(R Z7288 u116 116),Z2244,Z2244⟩,Z3335⟩,⟨⟨(R u7 Z714 7),(R (R Z4836 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1579,(R Z5688 u100 100),Z1579,Z1579⟩,⟨(R (R Z2501 u110 110) u128 128),Z7798,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4021 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z942,Z5009,Z942,Z942⟩,⟨Z1836,Z6807,Z1836,Z1836⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z316 7),(R Z4488 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5269 u109 109),Z1114,Z1114⟩,⟨(R Z2081 u100 100),Z6974,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z492 u76 76),(R (R Z4774 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1282,Z5515,Z1282,Z1282⟩,⟨(R (R Z2292 u76 76) u100 100),Z7464,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3422⟩,⟨⟨(R Z779 u12 12),(R (R Z4853 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1692 65),Z5716,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7846 u116 116),Z2560,Z2560⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4068,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,Z5067,Z973,Z973⟩,⟨Z1951,(R Z6848 u95 95),Z1951,Z1951⟩,Z2825⟩,⟨⟨(R u71 Z333 71),Z4619,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5380,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2183 u110 110),(R Z7073 u95 95),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z3047 121)⟩,⟨⟨Z602,(R (R Z4794 u12 12) u76 76),Z602,Z602⟩,⟨(R (R Z1389 u92 92) u95 95),Z5598,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2402,(R Z7598 u95 95),Z2402,Z2402⟩,Z3500⟩,⟨⟨Z811,(R (R Z4871 u12 12) u76 76),Z811,Z811⟩,⟨Z1743,Z5772,Z1743,Z1743⟩,Z2632,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R (R Z4901 u12 12) u76 76),Z882,Z882⟩,⟨Z1790,Z5866,Z1790,Z1790⟩,Z2671⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4184,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1002,(R Z5133 u100 100),Z1002,Z1002⟩,⟨(R u7 Z1997 7),Z6878,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2868⟩,⟨⟨(R u71 Z370 71),(R (R Z4741 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1215,Z5433,Z1215,Z1215⟩,⟨Z2232,(R Z7258 u95 95),Z2232,Z2232⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z679,(R (R Z4817 u12 12) u76 76),Z679,Z679⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5665 u100 100),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2452,(R Z7769 u95 95),Z2452,Z2452⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3998 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z4980,Z910,Z910⟩,⟨Z1824,Z6766,Z1824,Z1824⟩,Z2687⟩,⟨⟨Z295,Z4352,Z295,Z295⟩,⟨Z1070,Z5185,Z1070,Z1070⟩,⟨Z2052,Z6898,Z2052,Z2052⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨Z459,(R (R Z4758 u12 12) u76 76),Z459,Z459⟩,⟨Z1234,(R Z5465 u109 109),Z1234,Z1234⟩,⟨Z2250,(R Z7344 u95 95),Z2250,Z2250⟩,Z3357⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4840 u12 12) u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5695 u100 100),Z1614,Z1614⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7810 u116 116),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4027 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z948,Z5014,Z948,Z948⟩,⟨(R Z1894 u53 53),Z6812,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z4504 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R Z5340 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2095 57),(R Z6990 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z517 u12 12),(R (R Z4778 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5550,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2310,(R Z7472 u116 116),Z2310,Z2310⟩,Z3428⟩,⟨⟨Z787,(R (R Z4858 u12 12) u76 76),Z787,Z787⟩,⟨(R u65 Z1700 65),(R Z5727 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2584 u58 58),Z3775⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4116,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z977,(R Z5090 u100 100),Z977,Z977⟩,⟨Z1969,(R Z6852 u95 95),Z1969,Z1969⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z338 7),(R Z4644 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z5390 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2188 u110 110),Z7158,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 Z3057 121)⟩,⟨⟨Z621,(R (R Z4799 u12 12) u76 76),Z621,Z621⟩,⟨(R u28 Z1395 28),(R Z5609 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2418,Z7608,Z2418,Z2418⟩,Z3506⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5795 u109 109),Z1756,Z1756⟩,Z2652,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3974 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z891,Z4911,Z891,Z891⟩,⟨Z1805,(R Z6694 u116 116),Z1805,Z1805⟩,Z2675⟩,⟨⟨Z267,Z4248,Z267,Z267⟩,⟨(R (R Z1020 u92 92) u116 116),Z5138,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2013 71),Z6885,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2884⟩,⟨⟨(R u1 Z398 1),(R (R Z4745 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1221,(R Z5444 u100 100),Z1221,Z1221⟩,⟨Z2236,Z7266,Z2236,Z2236⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4827 u12 12) u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1554,(R Z5673 u100 100),Z1554,Z1554⟩,⟨Z2461,(R Z7777 u95 95),Z2461,Z2461⟩,Z3611⟩⟩,⟨⟨⟨Z35,(R (R (R Z4004 u12 12) u76 76) u100 100),Z35,Z35⟩,⟨Z914,(R Z4991 u100 100),Z914,Z914⟩,⟨Z1828,Z6780,Z1828,Z1828⟩,Z2691⟩,⟨⟨(R u7 Z302 7),(R Z4392 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5209,Z1082,Z1082⟩,⟨Z2058,Z6909,Z2058,Z2058⟩,(R u121 Z2951 121)⟩,⟨⟨Z476,(R (R Z4762 u12 12) u76 76),Z476,Z476⟩,⟨(R u121 Z1268 121),Z5480,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2259,(R Z7390 u116 116),Z2259,Z2259⟩,Z3380⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4844 u12 12) u76 76) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R Z5705 u100 100),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7825 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4032 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z964,Z5020,Z964,Z964⟩,⟨(R u117 Z1909 117),(R Z6816 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z325 71),Z4528,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R Z5353 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2123 121),(R Z7014 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z535,(R (R Z4786 u12 12) u76 76),Z535,Z535⟩,⟨Z1341,(R Z5588 u100 100),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7490,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3446⟩,⟨⟨Z799,(R (R Z4862 u12 12) u76 76),Z799,Z799⟩,⟨Z1706,Z5736,Z1706,Z1706⟩,(R Z2608 u116 116),Z3784⟩⟩,⟨⟨⟨Z179,Z4132,Z179,Z179⟩,⟨(R u28 Z981 28),Z5101,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1975 u110 110),Z6857,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u7 Z342 7),Z4688,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5396 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z7173,Z2207,Z2207⟩,Z3069⟩,⟨⟨Z646,(R (R Z4803 u12 12) u76 76),Z646,Z646⟩,⟨(R u28 Z1401 28),Z5618,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2427,(R Z7625 u116 116),Z2427,Z2427⟩,Z3528⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),Z5810,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2658,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3980 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R Z4944 u109 109),Z899,Z899⟩,⟨(R Z1815 u100 100),Z6723,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2679⟩,⟨⟨Z287,(R Z4268 u100 100),Z287,Z287⟩,⟨Z1025,Z5150,Z1025,Z1025⟩,⟨(R u71 Z2021 71),Z6889,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z4750 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1226,(R Z5449 u100 100),Z1226,Z1226⟩,⟨Z2240,Z7275,Z2240,Z2240⟩,Z3322⟩,⟨⟨Z705,(R (R Z4831 u12 12) u76 76),Z705,Z705⟩,⟨Z1566,(R (R Z5680 u100 100) u109 109),Z1566,Z1566⟩,⟨Z2485,(R (R Z7789 u95 95) u116 116),Z2485,Z2485⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4014 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,Z5002,Z926,Z926⟩,⟨Z1832,Z6794,Z1832,Z1832⟩,(R u117 Z2755 117)⟩,⟨⟨(R u7 Z309 7),(R Z4424 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,Z5234,Z1103,Z1103⟩,⟨Z2076,(R Z6923 u95 95),Z2076,Z2076⟩,(R u121 Z2956 121)⟩,⟨⟨Z486,(R (R Z4767 u12 12) u76 76),Z486,Z486⟩,⟨(R u121 Z1276 121),Z5502,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,(R Z7457 u95 95),Z2274,Z2274⟩,Z3386⟩,⟨⟨(R u71 Z749 71),(R (R Z4849 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5711,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2547 121),Z7831,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4042 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5039,Z969,Z969⟩,⟨Z1928,(R Z6827 u116 116),Z1928,Z1928⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z329 71),(R Z4560 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5365 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2154 46),(R Z7032 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z543 u76 76),(R (R Z4790 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1358,(R Z5592 u100 100),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z7520 u116 116),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3473⟩,⟨⟨(R Z806 u76 76),(R (R Z4867 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1726,(R Z5762 u109 109),Z1726,Z1726⟩,Z2613,Z3799⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4144 u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z985 28),(R Z5119 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1984 7),Z6864,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2856⟩,⟨⟨(R u71 Z362 71),Z4732,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,Z5409,Z1197,Z1197⟩,⟨Z2219,Z7202,Z2219,Z2219⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩,⟨⟨(R Z651 u109 109),(R (R Z4807 u12 12) u76 76),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 Z1409 28),Z5642,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2435,(R Z7641 u116 116),Z2435,Z2435⟩,Z3548⟩,⟨⟨(R u65 Z856 65),(R (R Z4886 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),(R Z5827 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2662 u116 116),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R (R Z4892 u12 12) u76 76),Z877,Z877⟩,⟨Z1787,Z5854,Z1787,Z1787⟩,Z2668⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4177,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z990 28),(R Z5127 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1993 7),Z6869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z367 71),(R (R Z4738 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1209,Z5429,Z1209,Z1209⟩,⟨Z2226,Z7224,Z2226,Z2226⟩,Z3231⟩,⟨⟨Z657,(R (R Z4813 u12 12) u76 76),Z657,Z657⟩,⟨Z1461,(R Z5657 u100 100),Z1461,Z1461⟩,⟨(R Z2449 u109 109),(R (R Z7703 u95 95) u116 116),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3991 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z906,Z4959,Z906,Z906⟩,⟨Z1821,Z6757,Z1821,Z1821⟩,Z2684⟩,⟨⟨Z292,(R Z4340 u109 109),Z292,Z292⟩,⟨(R u117 Z1058 117),Z5180,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2042,Z6895,Z2042,Z2042⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4755 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1231,(R Z5456 u109 109),Z1231,Z1231⟩,⟨Z2245,Z7294,Z2245,Z2245⟩,Z3351⟩,⟨⟨(R u7 Z716 7),(R (R Z4837 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5691 u100 100),Z1606,Z1606⟩,⟨(R (R Z2503 u110 110) u128 128),Z7799,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4022 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,Z5010,Z943,Z943⟩,⟨Z1837,(R Z6809 u95 95),Z1837,Z1837⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z4490 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,Z5270,Z1115,Z1115⟩,⟨(R Z2082 u100 100),Z6977,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z493,(R (R Z4775 u12 12) u76 76),Z493,Z493⟩,⟨Z1288,Z5519,Z1288,Z1288⟩,⟨(R (R Z2293 u76 76) u100 100),Z7465,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3424⟩,⟨⟨(R Z780 u12 12),(R (R Z4854 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1694 65),(R Z5717 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z7849 u116 116),Z2576,Z2576⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4100,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z974,(R Z5080 u109 109),Z974,Z974⟩,⟨Z1962,(R Z6849 u95 95),Z1962,Z1962⟩,Z2830⟩,⟨⟨Z334,(R Z4624 u109 109),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5382 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2185 u110 110),Z7146,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z3048 121)⟩,⟨⟨Z605,(R (R Z4796 u12 12) u76 76),Z605,Z605⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5600 u109 109),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2404,(R Z7601 u95 95),Z2404,Z2404⟩,Z3501⟩,⟨⟨(R u1 Z814 1),(R (R Z4873 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5773,Z1744,Z1744⟩,Z2634,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,(R (R Z4903 u12 12) u76 76),Z885,Z885⟩,⟨Z1791,Z5868,Z1791,Z1791⟩,Z2672⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4188,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1008,(R Z5135 u100 100),Z1008,Z1008⟩,⟨(R u71 Z2007 71),(R Z6879 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2869⟩,⟨⟨Z386,(R (R Z4742 u12 12) u76 76),Z386,Z386⟩,⟨Z1217,(R Z5435 u109 109),Z1217,Z1217⟩,⟨Z2233,(R Z7261 u95 95),Z2233,Z2233⟩,Z3254⟩,⟨⟨Z683,(R (R Z4819 u12 12) u76 76),Z683,Z683⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5670 u100 100),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2453 u109 109),(R Z7771 u95 95),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3999 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4981,Z911,Z911⟩,⟨Z1825,(R Z6770 u95 95),Z1825,Z1825⟩,Z2688⟩,⟨⟨Z296,Z4360,Z296,Z296⟩,⟨Z1076,Z5190,Z1076,Z1076⟩,⟨Z2053,(R Z6899 u116 116),Z2053,Z2053⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R Z464 u12 12),(R (R Z4759 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1242 57),Z5466,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,(R Z7367 u95 95),Z2253,Z2253⟩,Z3359⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1623 28),(R Z5696 u100 100),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2507,Z7812,Z2507,Z2507⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4028 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z950,Z5015,Z950,Z950⟩,⟨(R Z1897 u53 53),Z6813,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z321 71),(R Z4508 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),(R Z5344 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2112 121),(R Z7006 u95 95),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z518 u12 12),(R (R Z4782 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5564 u109 109),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7481 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3430⟩,⟨⟨Z788,(R (R Z4859 u12 12) u76 76),Z788,Z788⟩,⟨(R u65 Z1701 65),(R Z5729 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2586 u54 54) u58 58),Z3776⟩⟩,⟨⟨⟨Z164,Z4120,Z164,Z164⟩,⟨(R u28 Z978 28),Z5091,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1971 u110 110),(R Z6853 u95 95),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2849 u53 53)⟩,⟨⟨(R u7 Z339 7),(R Z4648 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5392 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,(R Z7165 u116 116),Z2189,Z2189⟩,(R u121 Z3058 121)⟩,⟨⟨Z625,(R (R Z4800 u12 12) u76 76),Z625,Z625⟩,⟨(R u28 Z1396 28),Z5610,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2420,(R Z7610 u116 116),Z2420,Z2420⟩,Z3517⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,Z5797,Z1757,Z1757⟩,Z2655,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3976 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z892,Z4926,Z892,Z892⟩,⟨Z1808,Z6713,Z1808,Z1808⟩,Z2676⟩,⟨⟨Z268,Z4254,Z268,Z268⟩,⟨(R (R Z1021 u92 92) u116 116),Z5141,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2016 71),Z6886,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2885⟩,⟨⟨(R u65 Z415 65),(R (R Z4746 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,(R (R Z5446 u100 100) u109 109),Z1222,Z1222⟩,⟨Z2237,Z7267,Z2237,Z2237⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4828 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1557,(R Z5674 u100 100),Z1557,Z1557⟩,⟨Z2463,(R Z7778 u95 95),Z2463,Z2463⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4008 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z915,(R Z4992 u100 100),Z915,Z915⟩,⟨Z1829,Z6785,Z1829,Z1829⟩,(R u117 Z2746 117)⟩,⟨⟨(R u7 Z304 7),Z4396,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5221,Z1088,Z1088⟩,⟨Z2064,Z6911,Z2064,Z2064⟩,(R u121 Z2952 121)⟩,⟨⟨Z483,(R (R Z4763 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5486 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2267 u12 12),Z7392,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3382⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5707 u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2541 121),Z7827,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4038 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z966,(R Z5029 u109 109),Z966,Z966⟩,⟨(R Z1919 u109 109),Z6817,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z326 71),Z4536,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5356 u100 100),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z7023,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z538,(R (R (R Z4787 u12 12) u76 76) u100 100),Z538,Z538⟩,⟨(R u28 Z1346 28),(R Z5589 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7492 u95 95),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3469⟩,⟨⟨Z800,(R (R Z4863 u12 12) u76 76),Z800,Z800⟩,⟨Z1712,(R Z5753 u109 109),Z1712,Z1712⟩,(R Z2610 u116 116),Z3787⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4136,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z982,Z5102,Z982,Z982⟩,⟨(R Z1976 u110 110),Z6858,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u117 Z2853 117)⟩,⟨⟨(R u7 Z343 7),Z4700,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5398,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2210,(R Z7179 u95 95),Z2210,Z2210⟩,Z3071⟩,⟨⟨(R Z647 u109 109),(R (R Z4804 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1403 28),(R Z5625 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2432,Z7627,Z2432,Z2432⟩,Z3545⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u100 100),Z5816,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2659,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3986 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,Z4945,Z901,Z901⟩,⟨(R Z1816 u100 100),Z6725,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2680⟩,⟨⟨Z288,Z4308,Z288,Z288⟩,⟨Z1028,Z5151,Z1028,Z1028⟩,⟨(R u71 Z2022 71),Z6890,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u65 Z424 65),(R (R Z4751 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1227,(R Z5451 u100 100),Z1227,Z1227⟩,⟨Z2241,Z7278,Z2241,Z2241⟩,Z3325⟩,⟨⟨(R u7 Z707 7),(R (R Z4832 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1574,(R (R Z5682 u100 100) u109 109),Z1574,Z1574⟩,⟨Z2487,(R Z7791 u95 95),Z2487,Z2487⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4016 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R Z5004 u109 109),Z938,Z938⟩,⟨Z1833,(R Z6797 u95 95),Z1833,Z1833⟩,(R u117 Z2757 117)⟩,⟨⟨(R u7 Z310 7),Z4457,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1106,Z5246,Z1106,Z1106⟩,⟨(R Z2077 u100 100),(R Z6937 u95 95),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z487 u76 76),(R (R Z4768 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1277 121),Z5508,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,(R Z7458 u95 95),Z2280,Z2280⟩,Z3388⟩,⟨⟨Z758,(R (R Z4850 u12 12) u76 76),Z758,Z758⟩,⟨(R u1 Z1666 1),Z5712,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2548 121),(R Z7838 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4044 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,Z5040,Z970,Z970⟩,⟨Z1931,(R Z6830 u95 95),Z1931,Z1931⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z330 71),Z4564,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5366,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2166,Z7037,Z2166,Z2166⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4791 u12 12) u76 76) u109 109),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1381,(R Z5593 u100 100),Z1381,Z1381⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7536 u95 95),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3489⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4868 u12 12) u76 76) u109 109),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1729,(R Z5763 u109 109),Z1729,Z1729⟩,Z2619,Z3800⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4156,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z986,Z5121,Z986,Z986⟩,⟨(R u7 Z1986 7),Z6865,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2859⟩,⟨⟨(R u71 Z363 71),(R (R Z4733 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,Z5415,Z1203,Z1203⟩,⟨Z2220,(R Z7206 u95 95),Z2220,Z2220⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z652,(R (R Z4808 u12 12) u76 76),Z652,Z652⟩,⟨(R u28 Z1412 28),Z5652,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2437,(R Z7657 u95 95),Z2437,Z2437⟩,Z3550⟩,⟨⟨Z859,(R (R Z4887 u12 12) u76 76),Z859,Z859⟩,⟨Z1765,(R Z5830 u109 109),Z1765,Z1765⟩,(R Z2663 u116 116),Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29784 ok29784)
