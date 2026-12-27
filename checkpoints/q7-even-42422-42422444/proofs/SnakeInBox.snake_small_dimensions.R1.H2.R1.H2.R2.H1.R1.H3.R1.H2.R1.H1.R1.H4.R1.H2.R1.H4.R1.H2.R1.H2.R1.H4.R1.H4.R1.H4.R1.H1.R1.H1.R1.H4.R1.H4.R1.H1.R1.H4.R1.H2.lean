import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s32969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 1319057) (lf 8412526040109193527340) (lf 1319057) (lf 1319057)) (node (lf 13624713411) (lf 1103512759717183496) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 130854232637544) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 96768164659336) (lf 9150503893848021368884) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698537163) (lf 1103478676869480486) (lf 14698537163) (lf 14698537163)) (lf 17114718439)) (node (node (lf 12013707411) (lf 981886979388424203) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 9150548933142830039098) (lf 16174686383) (lf 16174686383)) (node (lf 5704933443) (lf 675614717875765256) (lf 5704933443) (lf 5704933443)) (lf 16577781943)) (node (node (lf 101715631349897) (lf 9150359763266782461976) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 8412724221582542372950) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 891813891356016662) (lf 15101305051) (lf 15101305051)) (lf 3178773))) (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 8265060173910305767468) (lf 15235080355) (lf 15235080355)) (node (lf 14295802051) (lf 1103472078591655956) (lf 14295802051) (lf 14295802051)) (lf 66527500755045)) (node (node (lf 253969) (lf 1116976279532273688) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8412697181293080428596) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1103486374122078256) (lf 130305886871749) (lf 130305886871749)) (lf 132507192107217)) (node (node (lf 14295408787) (lf 1035944469373550603) (lf 14295408787) (lf 14295408787)) (node (lf 12148170915) (lf 9150666026733141884986) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 6124985642184786214924) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2089087)) (node (node (lf 14698111123) (lf 8043618169236979400728) (lf 14698111123) (lf 14698111123)) (node (lf 104466155389082) (lf 8486511200076538052698) (lf 104466155389082) (lf 104466155389082)) (node (lf 105785658228184424664186958) (lf 792718203121172506) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211553))) (node (node (node (lf 2483200005) (lf 3457383) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 8412697176895033917484) (lf 12148056197) (lf 12148056197)) (node (lf 12027736546106338197510) (lf 1103486372377247766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130857723052202)) (node (node (lf 1433759) (lf 819754097288069172) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 9150666023434607001652) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989323) (lf 1103489673596534846) (lf 6375989323) (lf 6375989323)) (lf 2007251)) (node (node (lf 84023517546408279781031942) (lf 1144034161180262490) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296204436) (lf 9150621000632472748108) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211594469526) (lf 7453178237092054122508) (lf 118211594469526) (lf 118211594469526)) (lf 17249018097)) (node (node (lf 120957017735308) (lf 8486457120597125791768) (lf 120957017735308) (lf 120957017735308)) (node (lf 17114325179) (lf 8855473106447699329120) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214430625952) (lf 855785095410728998) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3309867))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 15503581351) (lf 8264961099116549947444) (lf 15503581351) (lf 15503581351)) (node (lf 14027366537) (lf 1103490771094913056) (lf 14027366537) (lf 14027366537)) (lf 62129856897071)) (node (node (lf 10805715085) (lf 1116991671687872523) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 9150666024534118629430) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078771728) (lf 1103512764146368586) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 8121147479)) (node (node (lf 1677910037) (lf 1117019160485757030) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322647) (lf 9150593983432754987092) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549291054145634328) (lf 828744804740546580) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3227913)) (node (node (lf 12819112095) (lf 8486511163792654336024) (lf 12819112095) (lf 12819112095)) (node (lf 17248542881) (lf 1103458883646619656) (lf 17248542881) (lf 17248542881)) (node (lf 1603338648727339076) (lf 104465953439806) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178821)))) (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 15100813465) (lf 9371756731943835041836) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 1103472078054785036) (lf 14161600707) (lf 14161600707)) (lf 127008828350631)) (node (node (lf 1155085) (lf 774702707851493400) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 1103490771497566246) (lf 44535388921925) (lf 44535388921925)) (lf 17114718383)) (node (node (lf 14161207443) (lf 1080966172666970123) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 9371927876426256826426) (lf 16174686381) (lf 16174686381)) (node (lf 14698586323) (lf 720650714149552136) (lf 14698586323) (lf 14698586323)) (lf 206716307161192)) (node (node (lf 828746454143238280) (lf 7822230218754297856024) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2039993) (lf 9371954913417183887446) (lf 2039993) (lf 2039993)) (node (lf 15101305045) (lf 1071957876451164182) (lf 15101305045) (lf 15101305045)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8265096202707324796972) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 1103486372243030036) (lf 14295867589) (lf 14295867589)) (lf 1621361843598311524)) (node (node (lf 647179) (lf 837764092583575563) (lf 647179) (lf 647179)) (node (lf 24741897609229) (lf 9371927873127721943092) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 1103496269726875696) (lf 130306155323533) (lf 130306155323533)) (lf 1153054011731837136)) (node (node (lf 99516071190661) (lf 1008923973335646294) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 8486457149184428113996) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 7010429357724455305228) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1720444884563509310)) (node (node (lf 10805797013) (lf 8855274908481676066840) (lf 10805797013) (lf 10805797013)) (node (lf 483373) (lf 8855464095949909688410) (lf 483373) (lf 483373)) (node (lf 105785658223678075989245982) (lf 828753601639006240) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 8412724198492798189612) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893165251) (lf 1103496267982045206) (lf 13893165251) (lf 13893165251)) (lf 1941733)) (node (node (lf 1187857) (lf 954862082686615563) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 9371900852629469298742) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1103496271069052996) (lf 7449862223) (lf 7449862223)) (lf 2023603)) (node (node (lf 118208171548823) (lf 1035951066443415563) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437512784544503578646) (lf 8265105231896812109908) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108003719927611542) (lf 7453250294686092181516) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105585)) (node (node (lf 2214846491) (lf 8043744270026546003992) (lf 2214846491) (lf 2214846491)) (node (lf 17114325167) (lf 9372026976508780085344) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 936849888703545382) (lf 6913040483) (lf 6913040483)) (lf 3309873))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 11879637157) (lf 7822257255745224917044) (lf 11879637157) (lf 11879637157)) (node (lf 13289160840) (lf 134700912672800) (lf 13289160840) (lf 13289160840)) (lf 13503521126143398363182)) (node (node (lf 11879456905) (lf 954863185621057590) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 9150503897146556252218) (lf 16040452267) (lf 16040452267)) (node (lf 16174948559) (lf 16442523742) (lf 16174948559) (lf 16174948559)) (lf 8523800631)) (node (node (lf 18143619751945) (lf 1117024658043895920) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 9150611997831264501844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 101165002637332) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 1318945) (lf 8486529178191163850776) (lf 1318945) (lf 1318945)) (node (lf 17248428193) (lf 1103472077786349576) (lf 17248428193) (lf 17248428193)) (node (lf 130307497435301) (lf 936857586492899398) (lf 130307497435301) (lf 130307497435301)) (lf 3162439)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 8043618180232095678508) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 134702523580428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805189808295)) (node (node (lf 9887797121270329483274) (lf 954846689523597323) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 102816082665643) (lf 9371900851529957670964) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104516) (lf 1103512761730449446) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1974385)) (node (node (lf 1220629) (lf 1035940071326973963) (lf 1220629) (lf 1220629)) (node (lf 1974449) (lf 9150593969139103825978) (lf 1974449) (lf 1974449)) (node (lf 14430134467) (lf 101164197412872) (lf 14430134467) (lf 14430134467)) (lf 140754200461496)) (node (node (lf 50031738740763) (lf 8486313005409049673752) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341787) (lf 9371972927815693402198) (lf 4228341787) (lf 4228341787)) (node (lf 1810645) (lf 82470352175126) (lf 1810645) (lf 1810645)) (lf 3326231))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 9150539918246993887276) (lf 11611185315) (lf 11611185315)) (node (lf 14295801989) (lf 134700107284500) (lf 14295801989) (lf 14295801989)) (lf 16040960171)) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 9150593965840568942644) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 134702926594110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153054011731607728)) (node (node (lf 14295408773) (lf 1117010364392734806) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 8412697194487219961932) (lf 1482805) (lf 1482805)) (node (lf 6376054855) (lf 7674512144379207122956) (lf 6376054855) (lf 6376054855)) (lf 1153061708850118846)) (node (node (lf 14832328853) (lf 7896125281440327368728) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705583) (lf 9371981937213971415130) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332689952801) (lf 828753601907441700) (lf 53332689952801) (lf 53332689952801)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 9371954890327439704108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503843527) (lf 134700510019610) (lf 15503843527) (lf 15503843527)) (lf 16175177933)) (node (node (lf 5435957261) (lf 1008905279020367879) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8855446061760190873654) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 1103492972668338246) (lf 13893198023) (lf 13893198023)) (lf 1108019663920054450)) (node (node (lf 6715326495144419672198) (lf 1144037459715145824) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091735) (lf 9150548947436481200212) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967255) (lf 909828289194442764) (lf 8120967255) (lf 8120967255)) (lf 3195139)) (node (node (lf 2080595991) (lf 8855401009271242670104) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866551) (lf 9371981942711529554020) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789603) (lf 101166479032362) (lf 15369789603) (lf 15369789603)) (lf 3359031))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637129) (lf 8486340042399976734772) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 1103478676735262756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175194343)) (node (node (lf 14027202705) (lf 1080963975187660854) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 8412670162993851039802) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 5534689829625983565832) (lf 16175079633) (lf 16175079633)) (lf 17114800375)) (node (node (lf 88520954929301) (lf 1144050653250650123) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416639157) (lf 9371981933915436531796) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 6493974572352735019030) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293453)) (node (node (lf 10805829785) (lf 9150620972045170425880) (lf 10805829785) (lf 10805829785)) (node (lf 140750240481440) (lf 134702523547656) (lf 140750240481440) (lf 140750240481440)) (node (lf 1099008066820014244) (lf 936859785516154954) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3293511)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 8855274919476792344620) (lf 12013838499) (lf 12013838499)) (node (lf 11953940561512599404548) (lf 1103496267310956556) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1108012517094375590)) (node (node (lf 13758472325) (lf 1026904284635267083) (lf 13758472325) (lf 13758472325)) (node (lf 12550774955) (lf 8855401024664405458996) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082885) (lf 1103496269324222506) (lf 114912724082885) (lf 114912724082885)) (lf 62129454063665)) (node (node (lf 10268876947) (lf 1008922871206674439) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 9150611983537613340730) (lf 3691421747) (lf 3691421747)) (node (lf 8043744303020015894674) (lf 5534689831825006821388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007277)) (node (node (lf 10671579283) (lf 9150404799263056248856) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276699) (lf 9150666042126304673878) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 720660609083113498) (lf 69825498701911) (lf 69825498701911)) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 8412679162496524402732) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 1103472078725873686) (lf 125907840311429) (lf 125907840311429)) (lf 16040681643)) (node (node (lf 1695889) (lf 1035922479140667403) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 9150611980239078457396) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 134704134553680) (lf 5436465223) (lf 5436465223)) (lf 811059)) (node (node (lf 47832447000599) (lf 1026940568519524363) (lf 47832447000599) (lf 47832447000599)) (node (lf 99517816152213) (lf 8486529206778466173004) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 5903633720499123699724) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249067257)) (node (node (lf 14832377997) (lf 9150503878454858579992) (lf 14832377997) (lf 14832377997)) (node (lf 96114251522628260181950494) (lf 8486529217773582450784) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345375905) (lf 1071957877390688292) (lf 141302345375905) (lf 141302345375905)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3408241) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 9150666019036560490540) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 1103478676466827296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906480301)) (node (node (lf 3288604689) (lf 1035926877187244043) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 9150611981338590085174) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1103512763877933126) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 7896026205551422750854) (lf 1080989262411497483) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 9150566961834990714964) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510256153) (lf 1071957875780075532) (lf 6510256153) (lf 6510256153)) (lf 3350935)) (node (node (lf 6375596055) (lf 8412697165899917639704) (lf 6375596055) (lf 6375596055)) (node (lf 12819308705) (lf 9150666050922397696102) (lf 12819308705) (lf 12819308705)) (node (lf 1859779) (lf 101166881685552) (lf 1859779) (lf 1859779)) (lf 3277119))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 12416491657) (lf 7822338320538517733428) (lf 12416491657) (lf 12416491657)) (node (lf 13893214411) (lf 1103496268921569316) (lf 13893214411) (lf 13893214411)) (lf 132507192058063)) (node (node (lf 1812111379) (lf 918836583665713163) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660497424) (lf 9371900854828492554298) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8855446076609906966672) (lf 5903633718300100444168) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 17114783975)) (node (node (lf 101715631349911) (lf 8043555118842196099096) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622839) (lf 8412697199984778100822) (lf 16711622839) (lf 16711622839)) (node (lf 120960977617098) (lf 828753600967917590) (lf 120960977617098) (lf 120960977617098)) (lf 3244303)) (node (node (lf 123705863954585) (lf 7527082324569524437036) (lf 123705863954585) (lf 123705863954585)) (node (lf 5033730115) (lf 1103492968507588616) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 114361558171728) (lf 57731273252903) (lf 57731273252903)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 8486313016404165951532) (lf 15100813457) (lf 15100813457)) (node (lf 14161584323) (lf 1103463281961631756) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 108858631241798) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 221195) (lf 3473791) (lf 221195) (lf 221195)) (node (lf 101166211170440) (lf 7896161325630509187124) (lf 101166211170440) (lf 101166211170440)) (node (lf 14698504387) (lf 134702523793446) (lf 14698504387) (lf 14698504387)) (lf 16040911055)) (node (node (lf 14161191059) (lf 1008908580172857402) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 8265123232001670463546) (lf 16174686383) (lf 16174686383)) (node (lf 5704933395) (lf 693629115714191368) (lf 5704933395) (lf 5704933395)) (lf 16577650871)) (node (node (lf 6789122479188201341064) (lf 9371720692151699734552) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 8486511197877514797142) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 936849887629803542) (lf 14832853205) (lf 14832853205)) (lf 3195157))) (node (node (node (lf 1204359) (lf 3440987) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 9150503889449974857772) (lf 12013887651) (lf 12013887651)) (node (lf 15369543875) (lf 1103473178103300116) (lf 15369543875) (lf 15369543875)) (lf 66528037642343)) (node (node (lf 385041) (lf 1116976278524854283) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 8486484157588052852788) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1103489672657010736) (lf 112713566560397) (lf 112713566560397)) (lf 132507191877809)) (node (node (lf 10268876933) (lf 1117009264881107028) (lf 10268876933) (lf 10268876933)) (node (lf 12148170899) (lf 9372062984415078187066) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 6272559594774731063308) (lf 117112149942421) (lf 117112149942421)) (lf 69826438225983)) (node (node (lf 14698373275) (lf 8264979098121896673304) (lf 14698373275) (lf 14698373275)) (node (lf 102816283967642) (lf 8855446081551400173658) (lf 102816283967642) (lf 102816283967642)) (node (lf 105784551419033653416149022) (lf 909828290133966874) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 8855419034664868462636) (lf 15369412773) (lf 15369412773)) (node (lf 12027736550504384708614) (lf 1103489670912180246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 129757540335786)) (node (node (lf 1695903) (lf 819754091852234763) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 9372062981116543303732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731147) (lf 1103496270666399806) (lf 7449731147) (lf 7449731147)) (lf 2007219)) (node (node (lf 100615582834835) (lf 1026943869403299936) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 9150666036628746534988) (lf 1499191) (lf 1499191)) (node (lf 135254360342678) (lf 828753600296828940) (lf 135254360342678) (lf 135254360342678)) (lf 17249018081)) (node (node (lf 120956615032972) (lf 8855392002071987912728) (lf 120956615032972) (lf 120956615032972)) (node (lf 12819292335) (lf 9150621011627589025888) (lf 12819292335) (lf 12819292335)) (node (lf 140752589553824) (lf 882806693175001126) (lf 140752589553824) (lf 140752589553824)) (lf 3178801))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 15503646887) (lf 8486322028001467220020) (lf 15503646887) (lf 15503646887)) (node (lf 13960265924) (lf 1103492970118201376) (lf 13960265924) (lf 13960265924)) (lf 69826572574767)) (node (node (lf 11879456909) (lf 1144013269854748683) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 9372062982216054931510) (lf 16040468655) (lf 16040468655)) (node (lf 14027448525) (lf 134704133816400) (lf 14027448525) (lf 14027448525)) (lf 8121147447)) (node (node (lf 18143619768329) (lf 1117019159478976523) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 9371954912317672259668) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248285167640) (lf 828750302298767380) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3260681)) (node (node (lf 10671579287) (lf 8855446045267516456984) (lf 10671579287) (lf 10671579287)) (node (lf 12416589985) (lf 1103463281693196296) (lf 12416589985) (lf 12416589985)) (node (lf 1603338648727339044) (lf 104465953521726) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195205)))) (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 9150404810258172526636) (lf 15100813457) (lf 15100813457)) (node (lf 15235342531) (lf 1103473177566429196) (lf 15235342531) (lf 15235342531)) (lf 135805726941383)) (node (node (lf 9887652990688889487364) (lf 810731504870522904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 8486457135990288580660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1103496269055787046) (lf 44535388921869) (lf 44535388921869)) (lf 140203773452495)) (node (node (lf 12013756563) (lf 1116994970222805003) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 8412724206189379584058) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 828753600028393480) (lf 14295916739) (lf 14295916739)) (lf 140754200477940)) (node (node (lf 828750302635278472) (lf 7896017195049270280216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622809) (lf 8486529212276024311894) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 7453376400973216923670) (lf 15101305037) (lf 15101305037)) (lf 3227927))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 8412670155297269645356) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369609413) (lf 1103489670777962516) (lf 15369609413) (lf 15369609413)) (lf 1621361844068098150)) (node (node (lf 385055) (lf 918828887084204043) (lf 385055) (lf 385055)) (node (lf 3020251149) (lf 8412724202890844700724) (lf 3020251149) (lf 3020251149)) (node (lf 130305886822541) (lf 134701986332720) (lf 130305886822541) (lf 130305886822541)) (lf 1153054011731837104)) (node (node (lf 117108257235077) (lf 1026938369496236043) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 8855392030659290234956) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 7231790286609372577804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358887615)) (node (node (lf 10805797005) (lf 9150422813661565763608) (lf 10805797005) (lf 10805797005)) (node (lf 434221) (lf 9150612001129799385178) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 101165807943712) (lf 1843297) (lf 1843297)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 8486511174787770613804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036163) (lf 134700241502230) (lf 14430036163) (lf 14430036163)) (lf 1941709)) (node (node (lf 1140957193) (lf 963869285364187188) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 9150548930943806783542) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 134703328510020) (lf 14027448523) (lf 14027448523)) (lf 1859795)) (node (node (lf 118209782161559) (lf 1080987064931844192) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957927) (lf 8412679184486756958292) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510272597) (lf 765688908775505932) (lf 6510272597) (lf 6510272597)) (lf 2105569)) (node (node (lf 2214846487) (lf 8265105198911463276568) (lf 2214846487) (lf 2214846487)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 101166210596902) (lf 15504023779) (lf 15504023779)) (lf 3326257))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 12416508069) (lf 8043618184630142189620) (lf 12416508069) (lf 12416508069)) (node (lf 13960265864) (lf 1103512761327796256) (lf 13960265864) (lf 13960265864)) (lf 13503584177088541343790)) (node (node (lf 14026940553) (lf 1008906381149601846) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 7896161328929044070458) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 134706147213416) (lf 15101206733) (lf 15101206733)) (lf 7986798679)) (node (node (lf 2214797333) (lf 1117024657037197323) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651826838) (lf 9371972926716181774420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 101165002719252) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 1297054836638023696) (lf 8855464059666025971736) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 104465954111648) (lf 1103473177297993736) (lf 104465954111648) (lf 104465954111648)) (node (lf 1099008066820260036) (lf 108863999950918) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3211591)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 8264979109117012951084) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1103486371706159116) (lf 1613893) (lf 1613893)) (lf 1108016365720846534)) (node (node (lf 11611021453) (lf 963853892201398296) (lf 11611021453) (lf 11611021453)) (node (lf 11745468587) (lf 8043744285419708792884) (lf 11745468587) (lf 11745468587)) (node (lf 1495239061920104460) (lf 1103478677137915946) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856913489)) (node (node (lf 46732801155093) (lf 1117004866834595916) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686353) (lf 9371954898024021098554) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1071957875511640072) (lf 14430134419) (lf 14430134419)) (lf 2105589)) (node (node (lf 10404224882845061103626) (lf 8855247886883911794712) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638576050203) (lf 8855473100950141190230) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 6125039693076896153626) (lf 1810637) (lf 1810637)) (lf 3162395))) (node (node (node (lf 872488965) (lf 3342687) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 9371900847131911159852) (lf 12148056227) (lf 12148056227)) (node (lf 15369543813) (lf 134700107366420) (lf 15369543813) (lf 15369543813)) (lf 15906463915)) (node (node (lf 1187975) (lf 1008900883591462956) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 9371954894725486215220) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 134703329247300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1153054011597390000)) (node (node (lf 14295670933) (lf 1117010363385823243) (lf 14295670933) (lf 14295670933)) (node (lf 3557187621) (lf 9150566957436944203852) (lf 3557187621) (lf 3557187621)) (node (lf 6376054807) (lf 666609716973174796) (lf 6376054807) (lf 6376054807)) (lf 140754603131070)) (node (node (lf 14832328845) (lf 8265060162915189489688) (lf 14832328845) (lf 14832328845)) (node (lf 69823216705567) (lf 9150666044325327929434) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510223393) (lf 855785095276511268) (lf 6510223393) (lf 6510223393)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 9150611975841031946284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 1103472079396962336) (lf 15503909063) (lf 15503909063)) (lf 16175177901)) (node (node (lf 2214731785) (lf 1008905281637974068) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 9371954895824997842998) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1103496271203270726) (lf 16040714443) (lf 16040714443)) (lf 2040053)) (node (node (lf 7895918115861830975622) (lf 1035953267681312868) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107859607) (lf 9371909876321398472788) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510272537) (lf 936849886958714892) (lf 6510272537) (lf 6510272537)) (lf 3252619)) (node (node (lf 4228112411) (lf 9150548914451132366872) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866527) (lf 9150666049822886068324) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 101166479114282) (lf 1892579) (lf 1892579)) (lf 3391803))) (node (node (node (lf 1188959098322862084) (lf 3506553) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416508041) (lf 8855274923874838855732) (lf 12416508041) (lf 12416508041)) (node (lf 12175202411205714526218) (lf 1103489671851704356) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17114734831)) (node (node (lf 7674638256168252833928) (lf 1116992772206690358) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1369121227842879504) (lf 8486457139288823463994) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206673) (lf 5903624711100845686792) (lf 15101206673) (lf 15101206673)) (lf 16712130791)) (node (node (lf 84122774184073) (lf 6862963498122637312024) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107974297) (lf 9150666041026793046100) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 828750302432985110) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326221)) (node (node (lf 1319071) (lf 9371981900930087698456) (lf 1319071) (lf 1319071)) (node (lf 140749837828256) (lf 1103486371437723656) (lf 140749837828256) (lf 140749837828256)) (node (lf 1892455) (lf 111063023206474) (lf 1892455) (lf 1892455)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3293529) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 9150422824656682041388) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910645915652) (lf 134699570495500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1108016365720617126)) (node (node (lf 112711552835717) (lf 1035911484024225803) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550791339) (lf 9150548929844295155764) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 134701583761450) (lf 121510062301387) (lf 121510062301387)) (lf 1657386792662138960)) (node (node (lf 99516071190675) (lf 1008922873824018516) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 8855473085556978401338) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 5682263784414951669772) (lf 1744981) (lf 1744981)) (lf 2007261)) (node (node (lf 12550660251) (lf 7527109335172172431384) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 9372026971011221946454) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701903) (lf 720660609754202138) (lf 69825498701903) (lf 69825498701903)) (lf 3293467))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 9150548925446248644652) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 1103473178237517846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15235375275)) (node (node (lf 1302663) (lf 1080958476085461003) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 9371972909123995729972) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 16443179102) (lf 6376005711) (lf 6376005711)) (lf 1666396739890462770)) (node (node (lf 84022336846697872777953286) (lf 1035947767908483083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 8855464088253328293964) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 6493929530858903093260) (lf 118211661586583) (lf 118211661586583)) (lf 17249067249)) (node (node (lf 14832279693) (lf 7896161310237346398232) (lf 14832279693) (lf 14832279693)) (node (lf 12819325111) (lf 8855464099248444571744) (lf 12819325111) (lf 12819325111)) (node (lf 140752589652176) (lf 828755801064947750) (lf 140752589652176) (lf 140752589652176)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 12282290339) (lf 9372062976718496792620) (lf 12282290339) (lf 12282290339)) (node (lf 14027382981) (lf 134702523744288) (lf 14027382981) (lf 14027382981)) (lf 1957999)) (node (node (lf 5436088337) (lf 1080962874132037643) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 9371972910223507357750) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 1103496271471706186) (lf 62128917192781) (lf 62128917192781)) (lf 2023543)) (node (node (lf 1253401) (lf 1144039658134208523) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 8412724220483030745172) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120868889) (lf 7453376395475658784780) (lf 8120868889) (lf 8120868889)) (lf 3482023)) (node (node (lf 6375858207) (lf 9150566928849641881624) (lf 6375858207) (lf 6375858207)) (node (lf 17248542905) (lf 9372026979807314968678) (lf 17248542905) (lf 17248542905)) (node (lf 1859747) (lf 1071957878195994672) (lf 1859747) (lf 1859747)) (lf 3309887))) (node (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 8043699249423435006004) (lf 12416589961) (lf 12416589961)) (node (lf 13758980291) (lf 134701181026340) (lf 13758980291) (lf 13758980291)) (lf 132507192058031)) (node (node (lf 1812127763) (lf 954865381221548043) (lf 1812127763) (lf 1812127763)) (node (lf 1369155862660481040) (lf 8265105217603160948794) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (lf 17114783959)) (node (node (lf 101715094462601) (lf 8264916047727113371672) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639129) (lf 8486484176279750525014) (lf 12416639129) (lf 12416639129)) (node (lf 120960977617050) (lf 7305658333195195957270) (lf 120960977617050) (lf 120960977617050)) (lf 3260687)) (node (node (lf 10805780625) (lf 7822230229749414133804) (lf 10805780625) (lf 10805780625)) (node (lf 5033746499) (lf 1103496267042521096) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 1071971072872398928) (lf 61029808365607) (lf 61029808365607)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 1843361) (lf 8855247897879028072492) (lf 1843361) (lf 1843361)) (node (lf 15235326147) (lf 1103464381473275916) (lf 15235326147) (lf 15235326147)) (lf 131407143526599)) (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 101166882275464) (lf 8043735278220454035508) (lf 101166882275464) (lf 101166882275464)) (node (lf 981897982156300482) (lf 1103486373450989606) (lf 981897982156300482) (lf 981897982156300482)) (lf 16040911023)) (node (node (lf 10403111059) (lf 1026922976333217803) (lf 10403111059) (lf 10403111059)) (node (lf 1450157) (lf 8412697184591615311930) (lf 1450157) (lf 1450157)) (node (lf 6107619411) (lf 693629116385280008) (lf 6107619411) (lf 6107619411)) (lf 9372063017957162926262)) (node (node (lf 720660063086346376) (lf 6715425574329711493144) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416622745) (lf 8855446079352376918102) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 101165136855062) (lf 14832853197) (lf 14832853197)) (lf 3227925))) (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 7896161321232462676012) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 1103478675661520916) (lf 117111747289283) (lf 117111747289283)) (lf 66528037642341)) (node (node (lf 647185) (lf 1143997877296545816) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 8855419039062914973748) (lf 3288703019) (lf 3288703019)) (node (lf 130306155323589) (lf 1103490772168654896) (lf 130306155323589) (lf 130306155323589)) (lf 132507057660081)) (node (node (lf 12147957909) (lf 1117009263874179083) (lf 12147957909) (lf 12147957909)) (node (lf 12550856883) (lf 8043735291414593568844) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364932) (lf 6493920523659648335884) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1720444884563640414)) (node (node (lf 120409073868947) (lf 8412553050711841521688) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 9150593986731289870426) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105785658228184424664121374) (lf 101165405290522) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277089))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 9150566939844758159404) (lf 15369281669) (lf 15369281669)) (node (lf 12027736550504854511622) (lf 1103490770423824406) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 130857051963562)) (node (node (lf 1695919) (lf 837768490630152203) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 8043735279319965663286) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989319) (lf 134702925856830) (lf 6375989319) (lf 6375989319)) (lf 2023651)) (node (node (lf 118207768879251) (lf 1026943867054456843) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307581975) (lf 9372062994310682837068) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108003719927611542) (lf 7453232280287582666764) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105593)) (node (node (lf 120957017686156) (lf 9150539907251877609496) (lf 120957017686156) (lf 120957017686156)) (node (lf 12819292319) (lf 9371981940512506298464) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214430625952) (lf 891813892429758502) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3211569))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 9150404814656219037748) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362498449544) (lf 1103496268653133856) (lf 114362498449544) (lf 114362498449544)) (lf 69826438291535)) (node (node (lf 14026940557) (lf 837769590141796363) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 7822338323837052616762) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573325) (lf 134704133898320) (lf 123709085573325) (lf 123709085573325)) (lf 8523800679)) (node (node (lf 2214797335) (lf 1144040757645852683) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 8486529211176512684116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549304248956272664) (lf 828753600833699860) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3293449)) (node (node (lf 12819095707) (lf 9150593950447406153752) (lf 12819095707) (lf 12819095707)) (node (lf 17248493745) (lf 1103464381204840456) (lf 17248493745) (lf 17248493745)) (node (lf 1603338648727093284) (lf 909834889216999492) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3227973)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 7527109346167288709164) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 1103475376589717516) (lf 14161633475) (lf 14161633475)) (lf 135805726941351)) (node (node (lf 9887797105876965343236) (lf 810731499300257803) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994466657705893576714) (lf 8855392017465150701620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 134701315244070) (lf 42336231399437) (lf 42336231399437)) (lf 140203773452463)) (node (node (lf 14161240211) (lf 1144016568389681163) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 8486511182484352008250) (lf 16174686381) (lf 16174686381)) (node (lf 14295916691) (lf 936849886690279432) (lf 14295916691) (lf 14295916691)) (lf 1153058410315284664)) (node (node (lf 828750302635262088) (lf 8264952076524132401176) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16711622809) (lf 8855464093750886432854) (lf 16711622809) (lf 16711622809)) (node (lf 1843421) (lf 891795195900248086) (lf 1843421) (lf 1843421)) (lf 3277079))) (node (node (node (lf 1597603) (lf 3244383) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 8486457131592242069548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758931077) (lf 1103490770289606676) (lf 13758931077) (lf 13758931077)) (lf 1621361844068098148)) (node (node (lf 647199) (lf 954857684640038923) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 8486511179185817124916) (lf 3288703013) (lf 3288703013)) (node (lf 8707854109071898132676) (lf 134701986414640) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1085498367919390896)) (node (node (lf 117110136316053) (lf 1035945571099918422) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 9371900864724097204300) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653250196) (lf 7305577262904345001996) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310388927)) (node (node (lf 14832378011) (lf 9371783742546483036184) (lf 14832378011) (lf 14832378011)) (node (lf 1564735) (lf 9371972930014716657754) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 101165808025632) (lf 6510338129) (lf 6510338129)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3162479) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 8855446056262632734764) (lf 1368103) (lf 1368103)) (node (lf 15503777987) (lf 134700241584150) (lf 15503777987) (lf 15503777987)) (lf 1941677)) (node (node (lf 2214731789) (lf 963869282075574283) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 9371909859828724056118) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 134703328591940) (lf 14027448519) (lf 14027448519)) (lf 1859763)) (node (node (lf 118209782145171) (lf 1117015861950873696) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957911) (lf 8486466160781729382484) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120885333) (lf 855785093665898508) (lf 8120885333) (lf 8120885333)) (lf 3162371)) (node (node (lf 4228128799) (lf 8412679151501408124952) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 8855473108646722584676) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 101166210678822) (lf 1876195) (lf 1876195)) (lf 3375413))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 11208532105) (lf 8264979113515059462196) (lf 11208532105) (lf 11208532105)) (node (lf 13960249480) (lf 1103473179177041956) (lf 13960249480) (lf 13960249480)) (lf 110621361578709332299202606)) (node (node (lf 11879587985) (lf 1026920777309929483) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 8043735281518988918842) (lf 16040452263) (lf 16040452263)) (node (lf 16174948557) (lf 5460866824533992112136) (lf 16174948557) (lf 16174948557)) (lf 7986798647)) (node (node (lf 1677893641) (lf 1144046255204073483) (lf 1677893641) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 8855473099850629562452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 7674755343157132083220) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244301)) (node (node (lf 10625756950164884619280) (lf 9150611964845915668504) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140750240546992) (lf 1103475376321282056) (lf 140750240546992) (lf 140750240546992)) (node (lf 1099008066820260004) (lf 108864000032838) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227975)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 8412553061706957799468) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1103490769752735756) (lf 55531042086981) (lf 55531042086981)) (lf 1108016365720846502)) (node (node (lf 13758505101) (lf 1008889888475185176) (lf 13758505101) (lf 13758505101)) (node (lf 102815948431523) (lf 8265105214304626065460) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495237412451287052) (lf 134702523826218) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856913457)) (node (node (lf 10182836929063844724740) (lf 1117004865827602443) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 8486529196882861523002) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 891787499318853640) (lf 14698569923) (lf 14698569923)) (lf 2105581)) (node (node (lf 10404368998033136959498) (lf 9150395792063801491480) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11584834533905444192282) (lf 9150621006130030886998) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690034775) (lf 6493974574551758274586) (lf 53332690034775) (lf 53332690034775)) (lf 3195163))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 8043744281021662281772) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 1103512760522489876) (lf 125908377247941) (lf 125908377247941)) (lf 16040878283)) (node (node (lf 1302673) (lf 1008900880973791243) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 8486529193584326639668) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 134703463465030) (lf 1695823) (lf 1695823)) (lf 974947)) (node (node (lf 7822230218758660702340) (lf 1144031962157006934) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557072917) (lf 8855446073854818779212) (lf 3557072917) (lf 3557072917)) (node (lf 5839052823) (lf 666609717644263436) (lf 5839052823) (lf 5839052823)) (lf 140754603065534)) (node (node (lf 10805747853) (lf 8412634115505134338072) (lf 10805747853) (lf 10805747853)) (node (lf 11732412989545260630046) (lf 9372026973210245202010) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1585320401457250336) (lf 101166076379172) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 8855473077860397006892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044291) (lf 1103473178908606496) (lf 127008023044291) (lf 127008023044291)) (lf 15906676941)) (node (node (lf 3288473609) (lf 1008905279020367883) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 134703462727750) (lf 16040714439) (lf 16040714439)) (lf 2007269)) (node (node (lf 7896026202252887867526) (lf 1035953265466703883) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 8265123246295321624660) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120885273) (lf 101164465766412) (lf 8120885273) (lf 8120885273)) (lf 3318163)) (node (node (lf 6375596059) (lf 9371909843336049639448) (lf 6375596059) (lf 6375596059)) (node (lf 9371806279240076607646) (lf 9372026978707803340900) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007363) (lf 855785096081817648) (lf 15504007363) (lf 15504007363)) (lf 3211583))) (node (node (node (lf 1188963496369373188) (lf 3187075) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416589989) (lf 9150422829054728552500) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 1103490771363348516) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16175194319)) (node (node (lf 1204243) (lf 1116992771199516683) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 8855392020763685584954) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16174948497) (lf 828743704423596040) (lf 16174948497) (lf 16174948497)) (lf 16712130775)) (node (node (lf 101715094462613) (lf 7822194189957278826520) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515703) (lf 9372062998708729348180) (lf 1515703) (lf 1515703)) (node (lf 12765570287405265141786) (lf 720658410059857942) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162383)) (node (node (lf 15100813471) (lf 9150666008041444212760) (lf 15100813471) (lf 15100813471)) (node (lf 1597507) (lf 1103489669972656136) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 111063023288394) (lf 61029942616135) (lf 61029942616135)) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 9371783753541599313964) (lf 11476983971) (lf 11476983971)) (node (lf 11953940565911115702276) (lf 1103464382010146836) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 9076870067985174806694)) (node (node (lf 13758734477) (lf 1080947482513244184) (lf 13758734477) (lf 13758734477)) (node (lf 12550758563) (lf 9371909858729212428340) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323595) (lf 1103512761998884906) (lf 130306155323595) (lf 130306155323595)) (lf 1657386792662138928)) (node (node (lf 117108257235091) (lf 1008922871206674443) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 9150620990736868098106) (lf 12282405043) (lf 12282405043)) (node (lf 5704933397) (lf 5903624713299868942348) (lf 5704933397) (lf 5704933397)) (lf 1941725)) (node (node (lf 14698143899) (lf 7822257240352062128152) (lf 14698143899) (lf 14698143899)) (node (lf 104466155454634) (lf 9372062999808240975958) (lf 104466155454634) (lf 104466155454634)) (node (lf 69825498701855) (lf 828753601236353050) (lf 69825498701855) (lf 69825498701855)) (lf 3326235))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 9371909854331165917228) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1103478675795738646) (lf 1630279) (lf 1630279)) (lf 130857723248842)) (node (node (lf 1433735) (lf 1116987273641295883) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 8855473082258443518004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 16443179112) (lf 7449747535) (lf 7449747535)) (lf 2023669)) (node (node (lf 84023517438318590189256710) (lf 1117012562409111559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296319140) (lf 9150611993433217990732) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116066455) (lf 5903651734897633214476) (lf 135804116066455) (lf 135804116066455)) (lf 17249067233)) (node (node (lf 87971266199692) (lf 8265096191712208519192) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819325103) (lf 9150612004428334268512) (lf 12819325103) (lf 12819325103)) (node (lf 123709823778976) (lf 8781415882289246978086) (lf 123709823778976) (lf 123709823778976)) (lf 3195179))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 7822239241346715402292) (lf 15503515811) (lf 15503515811)) (node (lf 13356277897) (lf 1103486373048336416) (lf 13356277897) (lf 13356277897)) (lf 69826572574823)) (node (node (lf 5436219409) (lf 1116991671687872519) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 8855473083357955145782) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 134703731163210) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8523817079)) (node (node (lf 18143619768341) (lf 1080990363466727526) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 8486511196778003169364) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967193) (lf 909804097522712588) (lf 8120967193) (lf 8120967193)) (lf 3178761)) (node (node (lf 10805829787) (lf 9371927857734559154200) (lf 10805829787) (lf 10805829787)) (node (lf 12819243169) (lf 9372063008604333998182) (lf 12819243169) (lf 12819243169)) (node (lf 1876069) (lf 96764003336240) (lf 1876069) (lf 1876069)) (lf 3326271))) (node (node (node (lf 1187977) (lf 3383707) (lf 1187977) (lf 1187977)) (node (lf 828759099600830600) (lf 8265060178308352278580) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698520779) (lf 134701181108260) (lf 14698520779) (lf 14698520779)) (lf 140203907735759)) (node (node (lf 10134659219) (lf 963872583899070522) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 8486466146488078221370) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 7305586267904576503816) (lf 5839167571) (lf 5839167571)) (lf 17114783927)) (node (node (lf 88520954912905) (lf 8412490000317058220056) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622839) (lf 8855419057754612645974) (lf 16711622839) (lf 16711622839)) (node (lf 120960977551514) (lf 747680008495218710) (lf 120960977551514) (lf 120960977551514)) (lf 3293455)) (node (node (lf 1319065) (lf 8043591158634331406380) (lf 1319065) (lf 1319065)) (node (lf 5570617411) (lf 134699301978120) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 12348883038) (lf 65428391780423) (lf 65428391780423)) (lf 3391821))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 9150395803058917769260) (lf 10805780625) (lf 10805780625)) (node (lf 13624729795) (lf 1103469879031496716) (lf 13624729795) (lf 13624729795)) (lf 131407143526567)) (node (node (lf 614411) (lf 126452897726475) (lf 614411) (lf 614411)) (node (lf 101166882259080) (lf 8265096207105371308084) (lf 101166882259080) (lf 101166882259080)) (node (lf 1679437) (lf 1103489671985922086) (lf 1679437) (lf 1679437)) (lf 17114718415)) (node (node (lf 12013723795) (lf 1035930175722176523) (lf 12013723795) (lf 12013723795)) (node (lf 11879686289) (lf 9150566947541339553850) (lf 11879686289) (lf 11879686289)) (node (lf 14430150867) (lf 828750301493461000) (lf 14430150867) (lf 14430150867)) (lf 2039929)) (node (node (lf 828750302635278484) (lf 7527082313574408159256) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515673) (lf 9150593984532266614870) (lf 1515673) (lf 1515673)) (node (lf 1810651) (lf 101165136936982) (lf 1810651) (lf 1810651)) (lf 3326229))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 8043735273822407524396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 134702523645972) (lf 125908377182403) (lf 125908377182403)) (lf 1621357445551800420)) (node (node (lf 385035) (lf 810742494416699403) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 9150566944242804670516) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1103492971191943216) (lf 114912724033677) (lf 114912724033677)) (lf 141303419117745)) (node (node (lf 14295441557) (lf 981902375571374166) (lf 14295441557) (lf 14295441557)) (node (lf 12282388643) (lf 8265096220299510841420) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364884) (lf 828743704692031500) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1720444884563640382)) (node (node (lf 981886983952621714) (lf 8486340027006813945880) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 483381) (lf 8486529214475047567450) (lf 483381) (lf 483381)) (node (lf 105785658228184424395685918) (lf 101165405372442) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326241))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 9371927868729675431980) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1103492969447112726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1974509)) (node (node (lf 927837191354318982) (lf 918833285130780683) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 8855392018564662329398) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 134702925938750) (lf 7449731143) (lf 7449731143)) (lf 2023635)) (node (node (lf 100615985504407) (lf 1035951068658057312) (lf 100615985504407) (lf 100615985504407)) (node (lf 11437512784544503578662) (lf 8043744303011894837332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254360244374) (lf 828755799320117260) (lf 135254360244374) (lf 135254360244374)) (lf 17248952545)) (node (node (lf 1302559) (lf 9371900836136794882072) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9150666047623862812768) (lf 17114325175) (lf 17114325175)) (node (lf 1859683) (lf 909828290939273254) (lf 1859683) (lf 1859683)) (lf 3244337))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 7527109350565335220276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362498449544) (lf 134700912590880) (lf 114362498449544) (lf 114362498449544)) (lf 69826438291503)) (node (node (lf 10805715081) (lf 918834388602028086) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8265060181606887161914) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 1103512764549021776) (lf 15101206735) (lf 15101206735)) (lf 8523800663)) (node (node (lf 1677910025) (lf 1117024657037197319) (lf 1677910025) (lf 1677910025)) (node (lf 9076653869361651925142) (lf 8855464092651374805076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248956256280) (lf 936849887495585812) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 3326217)) (node (node (lf 12819095703) (lf 9371954879332323426328) (lf 12819095703) (lf 12819095703)) (node (lf 17248493729) (lf 1103469878763061256) (lf 17248493729) (lf 17248493729)) (node (lf 125909316706469) (lf 936856486981271620) (lf 125909316706469) (lf 125909316706469)) (lf 3342661)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 7822257251347178405932) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1103478675124649996) (lf 15235375299) (lf 15235375299)) (lf 131407143297191)) (node (node (lf 81000834017446539126980612) (lf 819738704125280280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994520702000933650442) (lf 9150539922645040398388) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 134701315325990) (lf 44535388872717) (lf 44535388872717)) (lf 9372026984762097385646)) (node (node (lf 7748434236364146507923) (lf 1026932871938015243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450129) (lf 8855446063959214129210) (lf 1450129) (lf 1450129)) (node (lf 14698602707) (lf 101164197330952) (lf 14698602707) (lf 14698602707)) (lf 136905708437688)) (node (node (lf 1269787) (lf 8412526029114077249560) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150611998930776129622) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 909809594409762838) (lf 14832804045) (lf 14832804045)) (lf 3293463))) (node (node (node (lf 873787397950718084) (lf 3277151) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348923200854310916) (lf 8855392013067104190508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369674949) (lf 1103496267847827476) (lf 15369674949) (lf 15369674949)) (lf 16040960203)) (node (node (lf 647215) (lf 963864884028997643) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 8855446060660679245876) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 1103512762401538096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445818464107209818288)) (node (node (lf 12147925125) (lf 1035945568885194763) (lf 12147925125) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 9150548943038434689100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 7453151215494289850380) (lf 1761367) (lf 1761367)) (lf 140754603131118)) (node (node (lf 10403094669) (lf 7822338305145354944536) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 9150621008329054142554) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338081) (lf 1071957877122252832) (lf 6510338081) (lf 6510338081)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3260783) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 9150593961442522431532) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430101703) (lf 134702523695130) (lf 14430101703) (lf 14430101703)) (lf 16175177957)) (node (node (lf 3288473613) (lf 981883680853491723) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 8412697182392592056374) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1103512763743715396) (lf 16040730831) (lf 16040730831)) (lf 1728691)) (node (node (lf 118209782210711) (lf 1117015860944044043) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 8855401042256591503444) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839167513) (lf 882806691430170636) (lf 5839167513) (lf 5839167513)) (lf 3187075)) (node (node (lf 6375612447) (lf 8486466127796380549144) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 9150621013826612281444) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 1071957877524906022) (lf 15369789635) (lf 15369789635)) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589991) (lf 8412553066105004310580) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 1103475378200330276) (lf 1663051) (lf 1663051)) (lf 13503584176538181550126)) (node (node (lf 14027071633) (lf 1035927978913873974) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 8265096210403906191418) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 5903588682303826657288) (lf 14027432081) (lf 14027432081)) (lf 7986667575)) (node (node (lf 2214797321) (lf 1144050653854679160) (lf 2214797321) (lf 2214797321)) (node (lf 12416639157) (lf 9150621005030519259220) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 936830092662407188) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260685)) (node (node (lf 10625756950164884619280) (lf 8855473066865280729112) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140750240546976) (lf 1103478674856214536) (lf 140750240546976) (lf 140750240546976)) (node (lf 9003074083391570215076) (lf 1071965575314260038) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260743)))) (node (node (node (node (lf 548899) (lf 3227993) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 8486340038001930223660) (lf 11476967587) (lf 11476967587)) (node (lf 11953868503918561476612) (lf 1103492968776024076) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1071983720075411622)) (node (node (lf 11610988677) (lf 1026904286984699928) (lf 11610988677) (lf 11610988677)) (node (lf 11611234467) (lf 8486466143189543338036) (lf 11611234467) (lf 11611234467)) (node (lf 1495239061920055308) (lf 1103489672254357546) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 62129856716849)) (node (node (lf 10182981044251920580612) (lf 963886877550231636) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 8855464078357723643962) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 74773770780680) (lf 14698569875) (lf 14698569875)) (lf 2105565)) (node (node (lf 85232590957989897410068490) (lf 9371756720948718764056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276715) (lf 9371981935014948159574) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825498701915) (lf 7453205266386399789082) (lf 69825498701915) (lf 69825498701915)) (lf 3244315))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 8265105209906579554348) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289221) (lf 1103469879702585366) (lf 117111747289221) (lf 117111747289221)) (lf 16040878251)) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8855464075059188760628) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 134703731900490) (lf 5436465227) (lf 5436465227)) (lf 811091)) (node (node (lf 1237015) (lf 1144031961552699403) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 9150593979034708475980) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (lf 140204243271870)) (node (node (lf 14832378005) (lf 8486421091800106762264) (lf 14832378005) (lf 14832378005)) (node (lf 11732696719070564040734) (lf 9372063002007264231514) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123709890896033) (lf 101166076461092) (lf 123709890896033) (lf 123709890896033)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 9150620983040286703660) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023109831) (lf 1103475377931894816) (lf 127008023109831) (lf 127008023109831)) (lf 15906676909)) (node (node (lf 5435957257) (lf 1026919677798285323) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 8855464076158700388406) (lf 4228243495) (lf 4228243495)) (node (lf 1071971074416656582) (lf 134703462809670) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2007253)) (node (node (lf 7896026205551489900678) (lf 1080989263955099748) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802102669463) (lf 8412697198885266473044) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967253) (lf 101164465848332) (lf 8120967253) (lf 8120967253)) (lf 3326211)) (node (node (lf 4228112407) (lf 8265123213309972791320) (lf 4228112407) (lf 4228112407)) (node (lf 12819308721) (lf 9372063007504822370404) (lf 12819308721) (lf 12819308721)) (node (lf 15504007331) (lf 936849889374634032) (lf 15504007331) (lf 15504007331)) (lf 3244351))) (node (node (node (lf 1188963496839159814) (lf 3219847) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879620745) (lf 9371783757939645825076) (lf 11879620745) (lf 11879620745)) (node (lf 120410416455883) (lf 1103492970386636836) (lf 120410416455883) (lf 120410416455883)) (lf 16175194287)) (node (node (lf 1543675923) (lf 1144014369366392843) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 9150539925943575281722) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 5682272789415183171592) (lf 132506252353681) (lf 132506252353681)) (lf 16712130743)) (node (node (lf 88520954929289) (lf 7895981166252251250712) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416639129) (lf 8265123247394833252438) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 720658410730946582) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 10805829785) (lf 9372062965723380514840) (lf 10805829785) (lf 10805829785)) (node (lf 4765294659) (lf 1103490769484300296) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 114361558089808) (lf 61029942616103) (lf 61029942616103)) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 13758931139) (lf 1103469879568367636) (lf 13758931139) (lf 13758931139)) (lf 62129454243941)) (node (node (lf 918828891648401540) (lf 1116976278524854279) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 837765199746654370) (lf 8265123228703135580212) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912724082829) (lf 134702523875376) (lf 114912724082829) (lf 114912724082829)) (lf 1657386792259289136)) (node (node (lf 12147925139) (lf 1026937269984591883) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 9371981919621785370682) (lf 12550840499) (lf 12550840499)) (node (lf 5704818709) (lf 6051198665889813790732) (lf 5704818709) (lf 5704818709)) (lf 140753864851676)) (node (node (lf 12550627475) (lf 7896044216647034552344) (lf 12550627475) (lf 12550627475)) (node (lf 104466155454618) (lf 8412724223781565628506) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825364451415) (lf 828755800259641370) (lf 69825364451415) (lf 69825364451415)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 8265123224305089069100) (lf 15369347237) (lf 15369347237)) (node (lf 12027664488512300269574) (lf 134702523662358) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 130857723248810)) (node (node (lf 1695879) (lf 1144008871808172043) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 9150620987438333214772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5302214727) (lf 134706147819630) (lf 5302214727) (lf 5302214727)) (lf 2007267)) (node (node (lf 84023517546408279848181766) (lf 1117012562409111563) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1098979476296319124) (lf 8855473095452583051340) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135254360342726) (lf 6272586616372495335436) (lf 135254360342726) (lf 135254360342726)) (lf 2105599)) (node (node (lf 120957017735316) (lf 8412670144302153367576) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819325087) (lf 9371972933313251541088) (lf 12819325087) (lf 12819325087)) (node (lf 140752589652128) (lf 828759099599880230) (lf 140752589652128) (lf 140752589652128)) (lf 3244331))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 8043600170231632674868) (lf 12282355879) (lf 12282355879)) (node (lf 14027382921) (lf 1103489671583268896) (lf 14027382921) (lf 14027382921)) (lf 62129856897103)) (node (node (lf 9731940489) (lf 1116991672695062580) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 9371981917422762115126) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540220432) (lf 134703731245130) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147495)) (node (node (lf 13745439023113) (lf 1080990361923141643) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 8855446078252865290324) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549304248956272724) (lf 5903633724897170210836) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3211529)) (node (node (lf 10805829783) (lf 8412724187497681911832) (lf 10805829783) (lf 10805829783)) (node (lf 17248542897) (lf 9372063014101892137072) (lf 17248542897) (lf 17248542897)) (node (lf 57731139018789) (lf 936853188446388286) (lf 57731139018789) (lf 57731139018789)) (lf 3350935))) (node (node (node (lf 1253513) (lf 3408255) (lf 1253513) (lf 1253513)) (node (lf 101166882275492) (lf 8855355988668131672116) (lf 101166882275492) (lf 101166882275492)) (node (lf 13893198019) (lf 1103512761596231716) (lf 13893198019) (lf 13893198019)) (lf 140203907735727)) (node (node (lf 10403094675) (lf 963872580610506763) (lf 10403094675) (lf 10403094675)) (node (lf 1450159) (lf 8855401027962940342330) (lf 1450159) (lf 1450159)) (node (lf 6107603027) (lf 675614717204676616) (lf 6107603027) (lf 6107603027)) (lf 16577781975)) (node (node (lf 101715631349909) (lf 8486276976612030644248) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515701) (lf 9150566962934502342742) (lf 1515701) (lf 1515701)) (node (lf 990912328639266970) (lf 792716004769005590) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326223)) (node (node (lf 15100813465) (lf 8264952087519248678956) (lf 15100813465) (lf 15100813465)) (node (lf 13356277955) (lf 134699302060040) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 130854232637534) (lf 61029808136231) (lf 61029808136231)) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p32969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bb60e98061068a3bb203bc0d500ed1f563de88770faa3c3222cc06b08b13d9632682c09ec719cc39d87349ceb3aa43edc8310fb51ece16b806103a63c343d98e749ec31c5c1f643b985ae074c1c98e7507721ece3d988670fad28d62cc8a348ff31f7c3fc479390ea1e4a7afc081019e0abc01e808a9ebb00ac21d4f5b80d2077c1a981509eb3077c0634f57805a10ea743ce87051d1dee34c84e084a7018412940b18ef602c27aac0f11ea713340634f5181d2031a7a7c4d5018d3d36182809e9e971a5c26f4f498fd21d727a3c2ff018d38f602e8e3c9e8b1a5c17c4f439dca07ba7a0c3fb08e93a7674e80b09e7f0b4473a4f3d81e23cea3fbc8770fed3cee16e80c69e73020c16b877580ba02c43ba88750eba01cc0038e769d3f1c8c2d447ed81623a7c09e477981621dd43bc887510ce1d743f68071001210fa79bc35d07a93cd603482df018d3cce03b8f319d9207ba797c1d301063cba3dbc3450f6d3cbe07d83451d853cb627780c69e5700cc0474f299d8e1efa793c0d5097e1d4a71ec2f91c7a39d2756c4b700ba3ab2792c05d08813c8e06a84c50bf21d4a790c0b10eea21d440284de9e3f13143a94f1d80ba0024038477f8efe02c2787c05d1e1d3c6e39183b89e3301740b1813c9e2f16c4713475380ba1d4a77cc0b10a6e3be23acc75908893b9e0b18ee69e2b1dd405847618ec2219c789c7c705f13c4618883f09e1f02c43ba88750eba01ca73bce7704a5218e43c88630d753c0e02e8f029e1b0e4c1da4f0b9d8e1f1a784c1631e0f034c782c05d00ed3c0e01b806e9e03058c06982cb0f6d3bfe02e803900e13a0e2d884e08f6f017475488310f6e094400980071d053aa602e87650f1e3aa274ece9d04ad1f6642887d88f8320c43e04ef783a6020c77b47e590ce1f9277ec21705813bee07e8ecc9df31dfc22287f38fbe1fca77bc3b503261f6c418879a9d6f3adc05847778eee02c2744c39301623a240c94e278162138471387749deb0b8c3544ef39d9207aa778c05d0196022c0388eef9d8e1db2776c0fb02750a2e1c9828a9dd716545df4ee9810a0a2a3e9c8790fa53b9e02e80d3039607ac09d8ee58f161e8a771c80d0fbe1dca3b8c7c110621dc2770c4530a913b7e36e87089dbb21fc410c879104121b6437886c8efb1df4058480f90f2203a76dc26906c93b6610283f09daf07941ea4ed58c42385a769c4a7013d21ee43e887b1cc51e0e3c188770ebd3a8675083d49da303bc767c4cf018d3b3603381e706a20542743c0b11d0e1ef23ddc8750f753b2e43387b29d931e8c763c8670ec13b160b181ea9d87017c0588e9f02813a3e06183d48e9f0a343dd874f1d1d3b063de8ea505e93afe34a82f88ed721dc3b54ebd9c1620e275dc8770f793a7674e87b29d7308141f94eaf80c23aba75bc77510ea1da274cc051013d1ebe023804903851d663f980b10eb21dfa3aac7af0f6e1d3c3aa875d0fe23a6275ac77901611d4e05887750ef21d3c3a9875d0fda3a6674c80729d67219c3f64eb18f6e20c43f84eaf8426094a756c3fb08813aae1fd8537088d3aa6037800502750bde17b80b09d4f022c179876b1d4b21dc3e24ea38996031a750c1e107e53a6e74d80b08f17219c3c54e9f8f163a7643387789d371dec71b813a85ef1df417b87c98eaa1f2274cc00908811e2643a87889d2f017c01b80d302c63a560378e6f816239bc3ae479990a21e62749c2a105e539fe73f87ae9d23074409d4e8f8f860bca746c8750f5d1e5643b87948fd321d43f44e8b81623a263ca8e8790ee1dda742c0fd02a11e363c688510f693a0e09d806f1d031e2473fc8750eb91e863d08e7d90ee1e0a73dc45f0a7d39e63aa87b69cef1edc05887550ef939d610982509ce704140d34e7185e602c43e18e6f90ea1dd2441c0b5016e0f5242ec8830d3a1d6e3ad885c9cdb090c59e4e0d8dba3832735c6d70852163c2924e69843e08843684e498b263922733c07b040e062a732c0950965398e36e87288f9f21e43e74e618db20c7419f43798dee1b4c3a283790e19397e10c802e9cbb1ba439447d190fa1f4272dc6d70a0e164409385269cb301fc2354e5782720d2272ac6f51ca71d14726486590ca1aea408c86f10213946086810b0da1207e43e881e9c9f207c43e88689c9b1b4c385481390fa204a725c3150606031a724c201012a0702723c6bf1c353916173829e9c871c9434d887b10fa215a720c6d50bd61c742924b3f87820e7a000c4b90d3200022a3c4070a8d2cf636c837f06792cee59d8b3d0c3e18945a04b3d9686188459f4b3b967a2cec3118b388e231d0c3884e3f85ea38f63d788750f8538ee39f871e9c731fbc71bc8510f1938a618f833c843702fc01742198432086c36840018012000421f8e2909bd38d63a287109c671bcc3874e3197961bec5c3482990ea20a2717c6d30e2138b636986f10e1938ae26e8e298fd2389e43a88049c4b0b8c347454789a212122a0c5470d8e1502711c5b90b6e1c7a710c45b0a81387e20084990493132c2424239849208e40174e1d8cb21b0470dc5930e3d386610e829e9c2f1c242f18e1590d620ee43c883a9c271b3c36381e303ca0d9a708c60f1c09383e27384f3018d3836384872710d2382e43e887a9c1338245af854d170938262a88557169d381e285850d005d381610e82e504cd) (ReplayFast.packedGroup 6 0xeac48388b9208b0a641ce503b8e3e1b6446c83a720891abe81d86af120e0f04398867312be020c04385910b0e164c490893b122240d4823904d90022092357d0490106021c04083a9117216442c38593124224ec4889035104a2004823849312be1364339830d0d5d412e323895ea09340ec8215047810e020481e50458782241a821c64d11720ea41d5890711b20c7c1e087310c620e72820c3c10e6540fe18283eca07b136c249503b8df624bc378855112c540e62c3871ea06f1d2c38f439586360ebc1ca503589fe15ca76bc2e707363b5a819c6fb0e6d40c603087f11d6639e475a800f04a540be07080c6a05b1dac3f5502b87f640a622090279e9201ca43ac05f0a6e21d471c8140a04b0b341da50238072408606a8072a03f174c31e501d8b1a071280dc039088240667a48070a02f04147b350158a1e15e22e1c659096116f62e187170b79404e0ba8150a0230734037500f86f60562806c1d7068a04ea7e2c6491f893b0615182111d81402e29981409ed7176c7b550098c0a182c36850078b221c7a802ceaf0726400e80087b08817102c20486d09d1302141698e889d0f021416983931d0d400675d828e9fff39fc1294eed868a3bb43c682509ffb0d1407b8f3f0f1a04ea7fdc3e90e3d213642688230ad90f961f2871e9ff313fc2b64ff7863a0cf27fac4bb10953fce03381e7018d3fc637d8fef8e7a1cca7f6c033091e3fae0388fe99dde02327f3c767101a13827f2c64b0c853f8e343872e9fc317342f54f5980ce3d62155c2ab01153f7e35386a50e3d3f76065803300e13f6e16a8eb49fb3194438f4fd787be1c7a7eac58f0e3d3f4e1df80c69fa31a3c2e986429f9f141c7354fcd87ee10fa7e5c675018d3f2607e81589ee3079c0338f709f8f0b2c2fb86950cd13f162e686429abb123c0464d5b9ab617e46ae4fc38eba01ca7e0c1150756022a7dfc5b303d90aee15d871e9f7b1a647ddc76100e53ee63b08f049dcb16bc29981ed1dca04f271fc2cb0bee1a5471f82529f6f14dc0a04fb585de1a3a7d9c71507e53ec6014824a9f5f047c119802e9f5b147c08b4fab8d320be27d4c6430b9a176c1254fa78b66278a7d2c3ff08b13e8e2978fa18be611627cfc38f03253e761ed871e9f3708641254f9980e639fc79f4f97806e01ca7cace790eca3c12794c2c905463ca27c9c3f708813e4626684589f1f193415f4f8d83ce3e2e07e81509c2f172470b4f8989e21aca760c2c91d820a327c3c64b0e3d3e160148107067e092a7c1c42b0caa391c2f54f818f123a427bfc75d1e093b4e0728ed29efb058c0374f29842200dc1468f2900e11d3e04282a304221d3a7bdc40508061b427bcc1d5109538b60388e811d211ce639c8e2c9eef1cf437d872e9eb703541648037054608441468f190f7d3d5628a857e9c5f1d047174f4b87c21c7a7a0c2cb1e67033c01e82af1d4d3cbe1b581529e57022c78c876c9e4f3c643e34f2582c63a42791ce790eca01ca1b5c70306c90d8e1b186c906d53ac612b8eb108813c66763807280ef017403b4f1580ba3cca3a7c2c90e9d3a9e0408ea69cef018473b4e9d80c23a72780c0dd1e953bc60438f269d570b2c7914e3d859638f23aac0630ea93a5e0e58e96877301841dc428b810a0a2a741c4bb1d053a7e16682f890fb021c7a0487989923a7a43bc2d71e5d21d62608eaa90df0204778400181ba0002433c06b1ea921960e58f1890c3072c780485f89723c9242ac0811e5501ce02e807280eb017403a407180ba01c20c9c083032509460308250811f0204047428d810a0a320cac0830329065e04181968887018c221444180c61102045c081011511ce0438472887f018c21f444780c6111a222c06308890956030825484b3018412c425780c2095a0a0c05f028104f602f813c827f017c09f413b80be04ea238c08708e10236040808c81230204048485389b61242147c085051d11d604384748e171b4c385485182f23d6a426c86f10c920f6437883c8ffb21e43fe484790ce211a40bc867102d1eae43387aa8f0b219c3c2484b90ea3c523a6c8750e9920de43a884c8feb21d43fa4827906e209a401c8371005210642f88409003217c40046bb90fa1aea41fc87d107d1f7e3ef885490931f7c42548338fbe20ca40ec7df103920363ef880c8fcf1f7c3f348319062214a417c83110911eb641887ac9033214441747e390a220623d2c8510f491d4643b87508f5321dc3f1475790ee1ea235dc8610d7500663ab80188ea31d4400c474d8e9a0062037c0d300ba01ba7bac39303a60b4c1da4f3f80c23cfa748c0fb00be3a42388c6d30e2138ce3698e329c6b1b4c71a45ed8daa17b2708c0691c21099e03482668a4f1b5c293415180ce05420abc06702ad0566033815882ab019c0aa415380ce054a2f5c6d50bd517c636a85f08bdf1b542f7452d8dae14b2294c6d70a51149636b85248a571b5c295433f8db20cfa1a0c6d906810cf636c833c8e1f1b4c387470d8da61c3277dc1751df538a636c8e289c0b01a47024f738e7a1c7a7b8c2ef1d9d3dbe0b781ec9edb019c0ef817902a101be779806e9d0b077c03381711d093cce2d98f329ed717640174f698952388a7b3c06703be05dc0a84f0d8b2606fa385c6f50e153a9616680d905e51ef675287bc8fab020c0e9839305ae084c1a287d5051d)) (q (ReplayFast.packedGroup 6 0x427a87ec71d21f707040df804d013d43e623e84b0a1ef172c2f550f58e0614fa2b6c5970ad943ce32c809d058143c62118433005d3d7600e8f5ca1df0fb442dc2f10d3920f641e885a9fff3ffc03950ed80fe0a1a875c20907e512be2c984aea1d30c4435950e78cb61c9a872c07f08a611a2871c6710d553b8637f8ee0a1c319b4418877c9caf0ebc70646ef8dde395a86fc71d0381437609b8348a1b71cfc39950d9806640ae25f902aa1af165c2b74855806601c47778854844b3a0409d42238446089436850d581e213e23a6c061041e1d32869c0fb0fd9434604384c11095433e16b81db1d6933be06780d919dd04a61c081290681433602682b2a19716b42d342b381c60acc04f50c98dca1c9a863c0ed218b078406342b185ba0ac4861c217053d21ee43d8868a18313fc2b750bf8c4a179470ace150e1142c603390b0a0b3143c82c50bd8916122469550bb8d3a42e63ad8870a033406421f50b782ce346285acedd0add42ce322864b090942c60358540a15f03bc0708d30a15b12e481384449dd30a8c77450ab8066122c04650a98bfe1112853c56b08e1428e15390a29b7b0b3c6de50a580a604d2851c08b0ee23ba2850c60f04cd3eb60218faca13f0b9c063509d8c9618fa84dc76300e1426628f85608f07147c3c18070a12f03dc07d8d1a8f071e0c08b50959fce01c23a8c7510ebd424e01a80708fdb017c3f6509180ae00ba847c73d0e5d42362ea87010da11ef616482f30f7a3ba2845c2c904220a8c1465089898e17d4220508783c604140ac50778736391215cc2b920cb038c04f4f5587de06dc38f4e2987760c941ce4a778b2602740e2496585c20f524b1ca77075628724afca6d0756284a4aac5c90bc52526301883f107124ee18283f2925f0e2471a492184760cf2483c125120d2446096890787020cfa27dc589206d12562c485248927143c2bd4383870625242c684fb12c61d0c8404383870624ec27d89630926259404180870ae220944008495124238a44838955125e1d044af85cd0bd6104c2158853122124be27d89630e16152c4974907870624ec0438083092625942b88825100238a424a89210102241c2c9907b122138a6323864b12be411c488490789f6258c46cc6d3210d12560438083092625941c1893b0ae2209440084fb12c61b4c2c8849520ee419438f48b98a4a1b2c2f54495810e0204296841308521254488438389f6258c36985870706421a443c5091cd50e0e32683829007142429243839006161c27d8963110e22e41d583a911b2241c1c1811f025e068c18f8e290746085c3198f55005d200e2c384fb12c61b4c40190878e8a1c7a842c6470e3d420e07284f887171d141c5870ca10308142df507d8c9e1aca83bc4fb0e8a258a44dc0e5013d200e3269077117113ee27d88031136248483f893b0926259404180870b1e162448889490aa215c449788250a0e200483e44fb9006226c4908087010214b42938413085213ec48888251002125283fc5830a12149a834c2090e96171244dc5570ab62524834889aa0fb021c04085290826125283dc415092915d62cf8574a0f31424295507787560ea446c8907063e068c19f81bf07b20e7a83ac70306cd41ce3a483110d5541a640181ff20d141c61c3818ca0df090c1a0506d8e9616ea835c7470e3d41a61c3906780fe0632831c74709e2171282dc5070a4d412e381814b06cd200e401904b1276416c4a481110106021c2c6874b040a1c7c36b86d51242255481a84ff104620442e2852109d61054488504ba0c6200e401904aa0c7418c82d894920ce241c2c09058a0cf16041d388d90e961b6438f487385320e8a401c8731006419604380810c961924326891112aa22e424a83ab082a2364099892090e7124c4b286dd10e619244aa86250e11418e284850f1242153449750618b9a18f282fc20507dd416e82d8557124141562c29054a0bb161c82c505b824e157444d5059834615ea720c42f1c8141462c885248ae3165c2b844fb8106021c27d850920a1415e3a4831107e5410e3a4871e89271cfc249503b826214aa357c5d10b9e00ba318c5090af1124e357903b0d5e415c4af8493104a2004411886d010e020432489550c96410c48886c7092a18c420a89208d5f1abc2c68948a0af1abc4a490570b12248433990590e5d415e32386730e5e414e35e871ea0a315cc49d44938926414436386730e5d4146041808720ae248481a893b09261abc4a49051110e15ec0ce905b0e5e1af4829505b8cfe19f4063820309ef13dc2e050578dae414a101c20303ea031a829c4930d5e2524828871f20a6194c49d88b90af60ea40d189069a93049c29346318db61bc44b190570e11124e357894920a2414c49d84930afa15e436387330e5e079417786af1292221c0438081010a1a1c063903b0c623524072902f0b81124e249892120b21cbc317903aa0b31bec378892f0a9a258a82ac47d0af1124e357894912be14242bc90550db61bc44b190570e1221ac3fe849308fa244282bc62512aa10bc2924493810e020424984d90b75415628485790dae1cbc317871ea0a71abc4a490510106021c81a8573124213ec282892f0df614fc2dd845b0a49414604180870b02162449d90351241413e14c863ea09317342f646af8d5e412481dd03b0e3e1b6436188d9074e) (ReplayFast.packedGroup 6 0x81490bc4eb2205485601580210269484e01481a6866f0c6419b52118856452a907c22923d148363658612a4171444017520982961502903c18f206948160f880c6a4071af439748818e7e1cba207c40f080217aa436c62323ee21b444052018a2600ba8ffc6cb0d8a14fa8fec42b21ed172e2e58612a3f7189434e51f990d61c228ecc73f078247628fbc6e50cba1c925a3c5970b322d1a8fac8210ad947ce017832d23e3144c36851ef86121ab28f6c59f170547ae06e8f209f933f240c551e9860a0b128f3c0570965479621684b2887313bc07942478872091c2f7486d90da3b7a8f1c65d219147860ee80c6a3bf414c39951dd847e17ba8bfc5570a9645fa8edc23f0bd9476631c8734a3af15444dd4307860e0b128eac5ad0b66319a8e9c5570a962a6a8e8c5570ab22652893c0d7224d44362c6910c8f370b343cd4faf84823eba772c1cf1dc93a260e98e889d0f074c7434f1581ae3c527c2c0fd1f093a9e0678ea6a333035c8d349498c3e2522884c621221145a637291689e3b035c78e4f4581ba3d12867c061219d3dbe0698f6ea19712ec86550ad81ae42b243ac1d910e93ff60eb8ffc9ddb0b5c7764f01897a3c0271ec0d51c7945ee3269198a2e703e48bd408f807a023a87cc06122e5065e0ea81968b0b161487c51078dae441a805c1d9201542a626390a89abb03446ae50c785c2431a8e7c73d0b7d15d628285749f131d1c7c44fed81a23fb2145c2d305153a0e06d8e829d3f036474f51cd898611d243cc1db10f146ce2c391b2a373160c8dc514b8b26452a88ac1df22293cde0f38f3699df035467751cb8c3e2552850c2ed214141662c39058a0df0dfc83750a38e7e428a830c64920c10dce09283729c330b9470c47fb911a1fec323864d11754726027824aa38308041f851bf8bfe1d528dbc6b70ae546ce0d1857c903f068c2bd86cf07451ffe17480c68ff722348db87152366470482387ff0ff621b440f91c90c9a47348e583c10e660eac8df51cd8e3a068c2bd857d0d9e18cc1d151cb8756020c04388bf0ae222c28e4c64d238f0e9c1d588a8a38b1b241ce51c38c9a192445b51c18c9a0eac45a51bf8db61be43788383117a46f63118708a377081488151b98346469245dc3ab117546de1d5864d0c9622aa8dac32506c9223638e91b311aa24bc47085510aba155c466888d1192049c82d51b38e3a1c548404e2188b63884729d0f51d091bce3798e52892b142424a51b187821cc2851c3c721451de63bc800300224062814d02904a946be3668618a35b173432485eca16742cc31f51ab863e0e7a221c3f708853f260ab8fc9031946a61518ea48eab40a43aa46b184261ac258ac6250c462c52375c6eb0dc21b9c5ee486f806621ba8d3c5b309c14696284857aa347175c01751a1874e2c628cfc3a307a9106602285df083146760828ecca253192c2ec847b0c794466010840122320c74894501381fa0d34809519b842a099a8ccc299057d25262e489550cba25228cbc1fd0e7e0fba713c2cd01ba1a6471351958a9e154c2aa8b60a2131b7c2e491090e11464e8c9891b0aa2245a8c9c5570a9a24a28c8c89500d6019c2a58541112544ae2ff912aa31f164c0e2518d8b163dca8c5c6710c2d462632a8e1aa30f07648c2c5370279460e13a85ec9e63072c0698f30a3030b2c058517fa16224c28bec59120b545ee01d8116a2f3123404651778bd61b2c29551758bf20b2c06c9031088e004400b9130a2e7020416580cf0efd45c603580690dfe18628b7c5930a553cc60b18f3100e145b63ae8070811f0abc047516b841e09428b4c65d0c01459e03580670d961b142a451658d9e1b242a45163842639da757c2d11d5d21ee43d8edea2c31d5c3e2515f82ca45760e581eea2b7008c00d86d90dae04d28acc3a7078223f28abcf311e05186e16b87b68c2f186c3628616a2ab004422351539fbe0a128a8c7890275453e36e8724a29b11f431e514b8cb202742595149841e44c28a3c3fb08e1434e0e890d2a053005c0039028a28b10643d4875e99eb019c0328cf4a05b40b404651438cae1c7a8a0c4d9203701ac032846a9ac70fdc80d4d619e160bd268ac06b00ce141c2a2492d871224b267fc06b00ce019467f85351a2924b6033806b0a8201a46f58d851b9614d438786f3125a17e46fe4cfb82ca33ea67acd611ac633d4033806502ba33ea6b1c0671ac201946834d619ac6058c0b48d609ac7358c0af8d72a27f09643c68140a27b058c6d5513b8de2394a89cc3c107e144de0358069226b172c30c4f1d8ec61fbc78e843ea26718e431d8612a04b07348125131859639da3aac75504a544be0858101037d44b6107912b85b2094a894d0510269449e26e8f199e322022892c6830ba6184a79bc2eb1e6d448e251912188021212851c6fd0e611e6e1c982a70f36064c002801321451e6e3cd87990f821dbc14580070115065e2b581969e37076c16d8f1aa1470b24851511f83a203ec0a0511d80be07643be511b87b20e7288cc511222f103c368511582e2054a358c2d104b11ab635687150d61444e3ef8668a2233fc47bb82ef0e7a16fc0f0910f8b7642c4707510d83824074885c0ff034d4426435883b0bc1441e28391058e061b427c8c4691f2211b235cc6b9066d440e2c685c086e70dcc73051018dfa0f1c86d50ff83c2))) (q (q (ReplayFast.packedGroup 6 0x4e361d583a714254e2e1d483a714114e261d38b068fbb19ac3ef87dca70f04f4006884aa70b03dc09e53838aae26729c0c40d09094dfe1b4836526fb079c0a952d18daa3cbc36a937325a14c66169839326314c961b9831d16b13cbe18e910496b33cbc1b144fda64a13f45ac537b833a15ea9bcc70126b61b429bbc36926eb042436853738e0647c29b8c11f005d4dbe1908323005d4d6e193935a9da701447694a4794a2291c2ca8a3ca6b70ca40174f1582de3c525bfc59916fd2d1e5a3935aa6db05442a0494192a225042ca89348333066408c81f103794dae381851306521b429b4c5911c0e00bc0908526a0d71634835536795f20e9c5485365813a12ba9b1c14b06c54d8687a870326bf1b3c1b2535d83fe16f29adcb490b3e2d5296dd2db13ae167c4e549dd93ba16544ea477980c61de29acc587033a15fa080c10102061b42902c1fb2409170e2c985c2a6af161c2bc53558b9a476e32691daa69b041c2a24e8784263a1a975c0930381443610180c7012644328eec5170af544de36f8b96903f1eec3cf42478532207c8ee86d50532173432686430c7e134c9a5934d0d92164c12390f308f64bac71d928d226e38928eec2990b9a1934321863f09a647742424fd3877a3f4a9a9c19b07414d46326934f8b1a40da9a6c3a3073a066c0d183bd018e009c2428f8307be43ca9a5c09306160b029a4c01b004e0194035843b08d14d1e2aa89c2a68b2dcc4fa854f17314d0e9a1854d0ab625da9a1ca250aaa25d29a0c44b08d54cfe5188a3b0a9e2602840c58d0e96420299ed087037d4cee310862515794ce62c6842909d614b48dd8715096606d42de5337855e21ba99ac22904f94cce27886aca6634c2419e532f81a601ca996c41322114c6e088931aa6571cf42dd532994b208ac5605327a5e628c285ac6e70b3e141485a872487a70f4c0cd839ea64b13fc2828b50a647277c2aa8b80a63f154498f53218aba26fa98fc55d13994c762a88b4aa63702240e2531981f23bda98bc1fd2605468e37f86d10bab17548d152b58bae4ad298ac54d17114c4e22985d50c314c462aa89e6a61f4424556530d884a14aa985c3752481498e32884ed24c549063a49240a5ef15442ab8a24948b4bdc52252ff82664bfa4e4c5510aba2722984c233048200ba983c70104c617542268618a60b114430c5303870e415a980c45308c549a628885d524d14bfe1bf833e9dbb165c86b8edd1cb94bae3a492eaa5fb0eac55c52fb9dc6137297cc07f08d14bde1d58aa6a5eb1fd43b452f387562a3a978c3ab150d4bbe2ad854d13954bb62ae91d6a5d7194470d4fd98e763f624ccc5570ab22662974d1c1018d4b9e1d58aaaa5bf0eb496f52e5816220642d152e3946e0eac54a52e194a20eac55952df8dce14142cf90b50e514b7604c918e948329045504fb180a63ec252ac3ab14a92df62cb859916f928d62cb8a34a5b7165c2cc89c8a5b3112420852d788524a02796c4e31e593d3e0358f4e8817102c22c52d5837e0704969c04d02694b462888238a59f0ba439f8734a59b04240aa52cb818613e2964c51108961042963c5110da1481e2379206a58b39f43f552c38b3247da960d2a9257f01440e152bd90e2210430152bb8df2410295cc201061e0fc2957c6ff255d4ade229846aa56b097430c52b386ee412a911c45324454ac638092af88a61862956c387232d4aae38e92a9837e070c070809ea1af13fc86b52a7848a17c2952c6e90e4d4a8e1d58a28a5434a341ce4adf8dba1b8c36f8ade95272a4c554859515392a4e2cc859715254a7e032806b016602fc94b529da53226342aa8a94a5370fbc13a83f0a53315742a8898aa52f13e4233529583c206fa949c09f03894a46946839ea51f26042a98a3a93b7276c2a98b7ea51b0cac196802ea5170f041f752898df64102943c6c720831cfc82043d18d9e1b1c1e88366a50b193c2f550518a0e4142941c5070a494a062c881270a59496e093925aa4ff167c8a7527da1763b7a927c65d0c461a6a8fec65523f947668ec873f249d49ee0a88548a4f3063c2ba4b798b2e2de293bc1af074149d61388616a4e71c042eb86d0a4e3167c2cb8b868c3b1b2c363861ca4df1b5c328858f20851876132861ca4db167c5c0526b8d9a0e722e8c5d1046a17b2934c6ff0da1499e2c1850900ae4996029852aa4c71d24874520da41a14fa27ec4fd16fd39962c98e64a4c30eac51b525f875625f292ec8310fe1496e0fe81c4a4b30eac52252578756294a520c3ab148148be131922ea4ab0eac52352538d7a1afc30952518a6e34ca927c3c12389493641787f0a49716643925249907e21a276ac5c90dbe3b52923c3190dda1aea922c3130d65490e2ab8aaca4830c441f64ef59dea1aca3a0c70106d10df63a0837ca47f1bfc91ec4530a7d0df637b837d0e1948ae36f922a903f161c40f5117881a445a91dc4f10b7548e62a68557170128ae1d58a2aa46f161c0d1871f0d8215ea91ac4d3018d48ce192923187760e7a917c701236948b687885eaa4571884384522987a21bf4399522786121aca912cbbd0a962e3a911c6ff0c254886025846aa3bb10048ee51c5a38a1cca90fc8c9074e23ea753c03f1d4d394e72985409c9f1bec36845739c9e15ca5bcc59916f140ee2c78437207548761ba8362a437081488652198e96) (ReplayFast.packedGroup 6 0x1ca9fcc2ed23354fde02b8f5704954fd625b84dea7e7141c29f53f180ae092a9f7c6f50e1d4fb6323907282374dbc017811b067d4fae03f92b6a7d304b42944e61826639829f2d3e512f6155c4ba53e79462293c2ac8980a7cb15742ad8a28a67f4d0c99f508d8db24232415c5a3032a1e544154e578cba188c72b50ef8cba43ba41ec69b107a17829f1c2630e024f862e98614a7bb381c29253d1878a0faa9d8c4830af14e1614c83a0a1df472c75e883b075a2164877529f8c463b7a8ecc5130a89464e1d083f103ba3b4275ed1e31d7a472a8c8c60f08d145fe1bb81fd07d545c61b78e60a2cf037425d8e70a2b30c348a0c74907e144f602b938ea107127c8414feb8ca6410a7dbc56b1b3937b62ff85f71bd93bce41d880f0bca0cd42904deb873e1b0c6f4c64b1c35377e266853e9b0307740778ea29af706e438f4d498fe6006267fc0dd05ea137c40687ca92df00d407c80d3032a4ec40384969891210624a5c1d90a664e1249ac4c51f9924c625f83fb087d24b62468fea924716bc0e78f6e8f0700d43c1491b83a204f2489c1d91f6d23f61fb88f38a3e105a469c5cd0c7d232e33986aa906b160c8d245b587161cfc24e85b5106a1cca452c4291d3120d68ac88ca8b6b0e2c89d80bd0aa235221c6c5d3209d0e2e24e80bd00ce01941c5838d031216d441a8553114223cc49648358e1e24c22dac06700ca06242a8855d11250e361c680bd0716019c03285510aba224c0fe8184871b02f4452838b00ce01941c685990aa6152c4968cff1142248c46f818503d2450494085b5106a1ff420984291226125c1d5886e871b02f41c58931125a246c83f89170ab20e348c848a5914a234c1c6896e91a725a449a48a5926a02f42a988a48717234c49a849d017a15442a9896f07162292469c0bd11fa234c2cc892d27a1234e011801b11fa04d405e849d122e252c2ab838b11a5252e05e892d22fd23f605e88fd123624b46bd89310aba252a6bdc8fd123625a449680bd024e35262a988a092d3154405e48fd9a9223f44968509017a15444b448fd8a1223f26a4c509017a166447ec8cb074e23f24b4c0bd27a2154c49488a092c3361489e8d0e92a311bc31e494d8d8e24a224ed0b1093a02f42a886c72326157449488929297049c4494947824e41fa47ed05d11f9250e2c3857a92833bcc78249298b223522493d1d90af123c6363905c91cf23c426d88e692070ab473848eb920625a224ed0b111d612749e88930893b42c43638027003624b4378891b0b0e4d5c46c849d0942192421d449d8c8e01ac0328467093a4a7a48dc0bd128216642cb892691e722942cc889291d724bc85888eb070e23cc450490389b6244a479c9310aa602f2475d0b1126202f4035806722e223ac4698deb0a6a3612475c6c71cd61bf447986f912c225a405e80bf016601ac0348067122613e426d8de91b92360c1a285ff1bbe1cb46fd48d392de166449848b3870e062a44ac749210902f605f80bd1af625346c0892922ce251c459894b0c46250c46988950e061bec47589510d1e19747068e57075a0eac48148959af625346c0892927ba141c48d855b112a4f7e0338065070e07f40c5494392861b244a186cf27bb360449493db80d6019c2a449439af62534459894b22ce251c31186df0e1221ac41d8e6d167a250c11491ca916701ac034806522e211a4188828108260dfc4699167128e35ec4a683ab221222cc11f8942a2e301a403293daa2cf3604494916722e142e685c8708a7b70c4414253d98a6e372a9ebc6cd0d8a0da27e1c31d16791d3601b874d1f8536066c083871af64f5c4a64d819af625346c093d78aaa22526c0cd7b129a14bc8c9806700ca049c0c447518ea201ca6bdc06b00d2019c4968d81216224a49eb85311af536066c093d7925a42c429989289b030e2403580671b0e36042fc86f3128d4f563298749061a1aaa9d5c06b00d2019c38093ab0d9a0db2481c8b312064f4e827829924d5413e326904ea7a314bc8c989230a9625324a4c6e512913d161678f44a5171cfc94545c3813a170a8ddc74b2375023e067808e8b0b192c2c251dd8b02124a8abc58723b9200e2c18802a22b03f488a5119881a446274dc05f1d3540660699156808301041fb85df0a3e106a78ec1631e3a38dc4328015000a4062869c08321a54f3e18582fd018d4f3639e85810b814f2e1308614a79317ac2e890f0a78f196c34d53c584164f0a23bc4770af14f0e1e583c9018d39762cb8e5c860f024c18353c1829a0da28a3c4c10ad6451a9dfd35b26e54ef636386c9021d4eee18086770d594e76946802f0232067c289939ca773037c04f53b78b9e109c2f5479b819e1e6a9dac1bd210e060a9d9c6cd0d8a0d9a9d8c7950ebd4ebe30686d0a03b081480e53ad89fe14829d5c7010c314ea6284850d034d4e9e0ee81a6a74b07140e080ff21494e8e02a813496ff49c45bf8ba4a74307840de539f805e067c948539d828a043a963c1a7017600ba89bc703258d1bae3759136a11b0c748464b278aba2c9a947d28f149d47c637f91f0a737193c2f65213a4260a7a882d35b220947760d091dca20b143c8824dd585ba0b8c31f4db383c6054a6a6cdd51a9a0abc6d9539980ae17aa6aec03f1ab94e5e18f833ea72b078c0828150a72707940d35391863e241a9c7c401005d)) (q (ReplayFast.packedGroup 6 0x2b04a2e8b72a0c7180c114824d04f9385e23c863c933313547ac498b8e261c6435948e98c4227ba460d33b156a188c55b48938dae1b64474888f0226230241fc4151501206e06b80d51951180679a861484ab083c12a456f8fd2205228ec1a324650e461c8856e866b4f3c97441fba4ba11120f8c1f10e361b5435e87130d82491419a851f0a3a1804089881b0aae07ec4e689df0a7e33342dd41fb866a07c4922851f0a3a1804089881b0aae1c6c35e8713107e07ec4e5889313aa16fc2dd8fef0e5e07d41778e0e83f71c6c35e87130d8214fc0fd8ccd0b76385c4f0483f866a07c4922851f0a3a1804089881b0dba3bcc8fc481b8c021b4c4e9881b03f627c44c589f5074e26ac36986d513da17242f08839107e1af438986c10a7e10f48b4924713ee48a44cc498b931631a42d78ce89fe301d477acf491261262e83186bd0d8251dc77a8ccd0a7d206e36989e528ca1b4c36a89ed0c0227d477988590da6274c45089e51eee27dc0fd94730aca27c4163881b0cba1f2434d869d122f0eac46fc0dd05e5180636a86bd0da61b6436091d1122e237c54d8ab9156251940fd8f7715822afc56185c90dca19742f08839107e523430049178db21b542ad898b2916263a19ad24503e21b5436986d70db2245c19a898915062a3c544855d150e3ddca3281fb15222a347f88a8a866b49140f886d50da61b5c19a89bb137e27140fd8e1713810cd60f8816d197a07c45ff8279066a31f248bc6d70cf2245a7f8c5c9291e3b7a70bc3351c2d3dde38d8ff11eee4cac8e782ef28ee3b42a48c2991c51523e43888410d7a1b048b4948d887a14faa45c6d90da626540fd91091321522610794878596094aa40cf4900e947568ea948118c952162d584f8a90738ac49852a3a5462a1aa40c5af0b66338aa3fc4a30875333622d8ccca05b0344498848b205951f606b8efea8f7122c89354798e361c4ca2dc1f90b7d4f6ea3b86790d7a1b046ef80c69deb1c4c38c86a91dea19e435e86c1018e3c4626a853e83e307c436a86d30db249140fd93211e2251ac9ed945aa8d71b5436986d728cd3c4678887130e320c04a30c6770d553c460fd932128e651ac831946128ee1af436080c30e26150c7f98f10a8ef1af436081df0a85518633c9461018d51ce38d8713279607d488753cb8e361c4c2df53218daa4c842ad947328ca4f2c4f494758c4627aaa39c55b0aae51b431089dea6431b5436b923b28ca51c4310932116b551c65ae855d13814f6e9ed8ab90c3e2b02a37c995045627b2a36c5570ab62782a35c6d50da61b5ca3386d30db24f6c8e88ab0a79748ec3128621279551a62ab855b13c5519e5b48b730c3e2dba9edc6d50da6516c08989f50c3e27b29e5c55b13dd2bce57983a715154bb61c38284a48b01fc088923d870e07f40c6523b8daa1b5c91d86230c4a2d9291dc6d50dae43a65b3862116d9418e389871909ea491233cc6bd0d824f6a0fdc6bd0d8248f20f8c1110da61b5c36c81f115362d4408989d300fe07f497641f1822243a42ad871b0daa07c40fd807f0cf206340c2837b267919e636a90e90ab607ec2ab86790c4a07fc91c467983fe2e120fdc9cd0c4a27420f8d0e90ab6155c83181f128ca272a0f8c71b0e2648ec36a86bf0d7a2e0405e862103e207ec5c1867909d219ec9e580c6a0c7155c088871b20c64bbc03f92eda86206340c2837b210d43a636a87130dae1c645a586250c422d3c5a6946516924bb487486d7122e1b6454183a715d64c0c36187130e320c44355867b03c207741cf54658e361c4c91d54638ab62732a30c6bd0d82113c29f545f89ea1acaa2ec11313e9516e36986d928b327c40898abe8cf719ec76846798e261c6477a86a90cf2481247ec04311f94b6e29a853319a9277696d89dd13cd515e32694558ba618faa29cdcd1b0e0d146f15451874e2632803c6d7200d513e340944d8df22202a25c73f078e40faa24c3c107d9511e37c86810e5d51163408612a88704cc1d5898ca8831a0485153bfa77e00ba8d9c47d236550fe37d8732a87b1be43408614a877143c9c04d7583a207240ea8d7499fb017402f806319f93c2e7858f02a29f165c8a753dd8b224f729dcc047277150e6027889aa86f015429245f18caa17c2a1ac0ff020615ea721c61f0cba1b94721543385d23b42a18c71b037d50be75e89f6972b2e544f8854f16dd50b616b8256a6bf1b1c9af542b8bf25012758c5f905ae3ac2a14c6ff256a4c4c01751bf898e46fa8a2c03907f212348a29427819601caa12c73f27861ccaa11c58f0a59504e1389412a17342e434f4cfb82de33eaa10c0fb0279507e3d18eb312615076111829e9efb072c7be541b854e0b24179422d874e08b2785cf0b05e550661fd84bf088133de0b7816519ed505e50283a7143150563e48e9ea8270d741a983ea9a7f02140418d3e8f7b084415187bc8e9f349468f874f1a451f566948d191a3634843ea8d22a82300b4015832f1ef53d0e0e5940f1e8604eaa07c15d1a4d39c61518e70a81b1f9c3b94fbf81b63efa6d9c1051b65502e0248134979f2ee45b28557179d5026268840708b1501e2fb912d0f7221243135405a0621104a01c011002e39da92ed25d0cd15006327907291a71924469466f899219ba9ffc5810af54ff60a5818a9c2f1b7c70b53fb8c9243da6b0c0d51ac2) (q (ReplayFast.packedGroup 6 0x135422c515f8592457c6925029815e028c16383fb205217cc133919b0052347c01b80730eba1fa421f852f29fa44fe0f38158a053028c815803729e1402e2fc90289d6303b47ac4e27896e0fe423949999a560fdc92647d584e234947a28d348f670a2412c444385da2662144c2731a4d09668058d211a6a039c032913f1a56096469884cf0faa34b41fb82891a4643fc1748d291eb234cc68c84c51d610a266908d350faa34b42fc900b04b234c489f8d2b01ce019414480c105de34a4a6c8e271d5e34643dc87f3088614bc0ab8db306861ecc68d4e27868a3cfc3dc87f30a6a110a3eac25908be34c2144c289099e1f547684259a27e402c6908d3501ce01947138d2d09aa09646919161018e1f567ac81e103ba1f528b0d00b1a4234d41718d2501ba1a64a5f821305a234ac68f932b008a0a8ca699161045d402e805913f9a6a118422e8d311c4e34b2805cd351a4234dc89f94bf201544fe69a869529ad402e68f932b280d25a61fc896884b31354073806521fe0ba469480c71eb20b5c0ee8d191a660d1484b900b0f1e39e48b594ee8027075c02f8345227e3ad47618ecb0026096289fc00d001e44fa898c085042644c288fc2590f1a447a8f5c69723d546660e581cd06bb34641ae8d289d2f02143078d2d00c634d406480b9016a02dc74b8ced01d6039c7a88d311a3a349425c869905920a8ca6082f69d2f032401b80730eba1eec74b908b1a493a5e0788d311d2e12e425e8d2d0c1e34da74bc0ed1a3a03c469880c9016a00dc2f980851806466469690ad0a5e3a5c16982d51a5234dc303860d26ea53f69288d18a6eb0d740ac810726e93a5e02e8e97109634640e481cd1a3634a41ae9086a33303b468e80f11a6200dca6d85f30eba1d9c746880d29fa34843078d371a6a1a4c8cc54fd84220b44129515f819203a467680f11a6203b468e81631e0616cc3b187a522bd53ee69394f987ae34a280bc15b02c6054468c4fbb83b207540e78d191a36347480b8fbb19d953de3f494cb1c22381469685f308893c5e25d8f16a9eb032469890af01d63474676816f1e0953ce25e8d30a9e3349c1358d1ea9df52fc68f5387901220143c593869ea301947a854ab9a6614c469987e9030a056c064843f00220024693807106a60d447638d21219e34a27cac08505a63ad20c2cf95030a50b60bc8d269cff39fc12b4f3d85960b446928f3d1a453e56a768d3108be3bfea6f8d2c830b06341a98d2119da052c0ad8343014a12d4601818d06ae0d341a88d29030a34c425c8d2d1e0a102c3ae85f3285906160a58143028e3bfc07581849dff052c0a3806702b60d0c05284b5180652ac676818d06a60d5c1a68d211f2a34b420585f308b634ac77f875d285b3a34a164f95814a02bc25a84c71a6e031c1748d2304263e5412854ed897634ca848cf7b212153ae0348c031e0601c468f8031042a00e40178f7b1a5553a669383531a31539e2fc8d349f77349406e803700e61d743f48fbb1a6e134c6998d2f0a6224c2a72c0e7215e33b4a71c03729b5538625e8d36a9bf131469954dd87c6349aa6dc0d700e553660c08d269c4f039c03284b900c6537400883fb1a5e537ca6c84d329b617e469082ed018e071c0f08d331a5216b471394d6a9b712e4a6d8444a9bf34dc7a294d6a9bb12e4a6c843f29b714c469954d99d66202425c8d330b5a1deca6bcd2529ab09ec693477b81ba1deaa69c2a305e953461a98d26a49b17d49959089249a189aa67c40b1a5953360ee8d1ca9970d3c6934e7780c21dfc73b87f9002e11d28b1c08522c545b612b8e9d1d1a000c8b654c9802e44aaa63c5f71d5e1ee43ef8fc79f8e53162648d32a2271a542fb82cb2986003c12991130f71530e16580610efa20c433452db8bee3ffc96d54c1839e34caa5fc2791a4d52f668d94bb83aa34ca7ffc003001e3ffaa5cc087096e1dd2a5bcf0519d91ede68c90b70f6d3d167a285f5059e1a5c06e84b90f8e1f0c3e58eb3106e2034222866d09c216646994fbb9a4a0b3c06e91bf1a423eeca5ac26b1a4d3eee69282cf0d2e037468f80371f7552c6a588d1d1eda041468d81d329670f6469454b18392346ca57c387272952b68958d2ca95705ec69354a98d261a546988d2505c2219aa53c093038952962ad855d16b5528e57b85591621528615f809e9ae7466c1434d079a0e059c6b9549f94b628ce52885571465357e0b3816d02de357a762c0d31d894f9e9f293e6a93b14f4368549b829e1c0c2a1537b8b0e4dea256c593095935b6a4d8d6d091a34c2a4dc48f091234ba9fac393051d3c6606b8f1927e952664d283a7131d525e1fb9088a34f12e48d3549599d6335c2ff8c8ea927015c21d485581962152a3fc0510daa1b5c200947ea7eb12249fa4f578daa1b5c00f8f56a5b70b643ba509581ae425266ccc45185a4b6c0f84c89991217dc2fc8cd8991332442fa8c889dc73b8c26f53e18ce24f82a47c015087d51863668637233d3ff60af8ffca01f191c6ea9460830b06348078184a91b098c1424f738b1a3dcaa45c42f2505386e32c8e1aa8cb1b243668612a8bb3f44320544584e618628d7c6c9235d4cae68f85df1a553ac61a28eb0a5d31be42e99444a4bb00b4015832e823b04740a28188a48b07f40938a76a4530bbc31f51f989a63ed241fc83f151d473e36986d70db2) (ReplayFast.packedGroup 6 0x34dc05182c701ea004c6018d332152432c1ea83dd06860ca468e83d70c6e16c49bb83611e863462865c2d91a6e134c69784d51a5a0fec69982d11a460b5c69480af01ea0e3c1cd8d1b0ad6065c3ce87f908e942a616c86871a6d3cf616c8d370026133c79e50978e5e1b1431e502582de349c79cc3d91a391f7e0ed94b106a234a23dcc1cf1e2d19b62fb82d904a61ee440687df0cd93c9e193861d24e53c7616c85370bfe447a776c4bd098e34c44338d2c9dcb058c0e5800500dd3aa60eb805f0eb21d74006884b05ae0b34a638d209d2300dc6b6c2691a3d246e2d98d330976240e3bd8d34876f1354009825985c63d4205dc2e31d9d029e0b7807080270edc69894ed076e34c43ac82591a3a004c69481e703ca346484b8d3300db05947724013876e34c43ac80bb0026096468e806d1a4201840e382d701621e9469985b1120607ba009c3b71a621d640368d210106029c68d81e303ca34646948d330a66004a12cc3b71a621d6405d806d1a42071c12c81dd03c233b468d8f391a511d6606b80db204902ee2f987591a5a0edc698806d1a4202ec67687b31a3a117469a8d2b0bee16cc69b88770eb234b41db8d3100da348403081c7123650242978d6d0162212c40c880509ba121c2a385690b4634ca6b6c06d299a348248dc3b71a6234bc6b683f9049f137440387f708e502ee05d806d1a420b5c1278d2929fe540475440bb8176246c0018f2690ef021404388651a451d661db8d3109721d6468c81e31a36020c0e3806d1a4201840ef8d1d01b6079c69482d70162206475a8eb31a66030c0608f170d2214c4865844521521c842f9868f1a6d1d6692883b71a6221dc68e80db097201b46908061038e3a4469481e51a36020ca6a875900da34841658d25076e34c443b8d1d0972036c78e8eeca9ab01b4a738d209d230edc69888771a3a12e406d806d1a420b5ca73801290ef0edc69884b900da348412c81dd03c233b468d8d331a52035c29b8876876f3a4469283b71ddb53546764e919a6a0edc67687b31a3a01b469081c70596036422f8d2d0bf2537ca0243b79a6a01b469083b701a634740ef81dd03c2346468d8d29068a02ec7488eed1c6e001c8c2c76300e90ede1db806d1a42071ca7e8d2d0bf2501416b8d2929fe4614a80ce811e0953fe0f081e71a3a058c68c491b80da348448d8d32a9fb53f4697808700da348469983b70176246e782875d1d8e1e248678d2903ce079468c8d1b0a66425c48d54fd80da34841db81c708b634ac01c92db1a6e3c9ca66c2d127eb18e46914f27817601b46908061038e3a540418d1b03c6079479352db85b24b6a1dbd4c51a6e029469984c51a5a0edc3ae80bb1e093c9e3db8d28876f3a340368d21076e17cc7578d231a661304432c6391a5d0ede3c487bb10ca34a41db8d3290cb07840f381e51a3a346484b8d3310ca130429794091a5d0ede05280af00da34840e384c11a5e1edc0f18d1b0c72348c10993f480db0edc0368d1d0f66077c78fd0b719d901b6a6983b702c63464693835304d6347c01b81e31a36020c1378d2503ce34a41668d3300da34dc06981c71e4e46a46918e051c2217cc78f8d2c876f531c1db932b81b20354812cd1d0f6633b21dbd4ff038e349c139826b19da34d468f805d29fa1d9469987c9265634a416690d11a5e0edc68c81df1a3a46a475f8d230c7234da1dbcd2704e64cac69482cd19da53f43b287c91a6a34cca66826b1a3e53fc3c49025076e34dc68e81dd212e0bcc8c382a31a5a3844691532ba9fe1e24a6681c703ce07948c28d19212e34b4812813d1a6e4cac8505185838e079c0f28d19212e461469954ff8eba53f4a694ebf859e3afaa7ec077298d5336a5a8d1f299a531a748c1df03ba34647488d1aa99b0a24676803706860354038875d0f123aa469383531a6a346471683b7299a346a754c1e103ce079468e8ea91a315366a658d28920702ec67681c70f6634740b28d191a4e078c139827b04f2346c6908d251a3e020c03082d701b2240a05dd0b702de077c68e406da98a34d40368d21216e0b640e381df1a3a034c96d406d80ba01b40e39025017634640f181df1a36347404180d305ab212c69387c305a9434e29b8444a04b434c0f08d1d204a058ca69c28919d9434e1448ced29a6020c68d81dd1a3a058c86954d399da34a416d81c71a4e09bc1358d251a3e34cc06a803709923c3aa63ce751a49434e1db8d34a04b0a2469984c903ca346c67680d30176434a1dbce75076d3aa67928d1a876f534c69b8ced01a634a40e380c3018234941668f0b06860edc75487210fb61f248128ea505f20e3c15086911c321a3c3078d2d0e9e531c6994f0b99da34a416680d3296a347c01b8f0b0546348c7088e051a5a17cc31c902b1a5d534e67680d31a5239d469286951d3e1f1ca5a8ec71e06347a73ac26f1a4d0ede0698e75076d531e06981c70a6e13143bc82cd04d2349216ac26f1d7e349205dc0c3016a02ec67680a305aa0b6c1678d231a52349487f81e703ca347468c90971a66058c1348d1f006e01c43ae87890a662192869c53321a5530603580c7213e0bac1708d231a42531c692466d85b212d426684d10cda34cc6988d2f01ae52e42ce84e0a90317d4a408444a6eb035c787532ba6ea183c99553758a5e00b48b0932ba4a234b2926c60f22c3))))) (q (q (q (ReplayFast.packedGroup 6 0xe9469b82e305de0ba41768d251a52348c690932b0726018430887bd1a5a34cca4e8d2f032e130474547bd83220e9469b82ed1a421ef41748d2304260b44a7382528f7b06441d28d3705da34840828d1b05de34a41748d230726084c16890028c2306441d28d3705da34841748d2305de34a40828d1b0be640121d2c1910c22349416e82df1a4634843de87b1074a17cc75743a58f7a1ec40c886111a4a0b7c69082dd1a46084ca5681910c22349416f8d21020a346c1708d2905ba348c1c98107074a196c062802b08b240cc6998d350e4617dc58f47bd820a346c0c886111a4a0b8469482dd1a460e4c16f8d2104260b4480046118c2233b402e81051a364cac220808305a253143be87c9265619a675f8d348c23041468d81910c2234841758d2905ca348c1c9932b0f7a09b468f4611a65611040828d1b010634cc264861119da4ebc99586688cdf4cac2ff8669a29253ba308c44108eb4b6c69a4441820a52f20c8c1051a3652ec01180130882031c23a8d1d215e064469b8eb11a4a1a5c25e80c90c2234840828d1b010619a4a614475832234dca6284748cd3064469b8611275e348223ac1051a3607243088d21032234dc9d786111a4201840828d1b01060b4401180130882031c064877d106211d469681911a6e19bc6948669295234d223ac1911a6e008c0098441018e03243088d21020a346c16885ff098e11d468e81c9280911d606487b3237e33b20c8c0230026110406380c90cde34a43088d2100c2041468d80830212041c168802b1806409443e8d2f20123a1ca6c86d10c6e51846918343029a084c79f87b11d963aec3fb8eb5051e064423a4e87a04a1104804868f0d22300c0098105020e04243378d2910fa34bc01180c70192346c16880f506c20f541c78e4b1a4a0be43e287951d0d40266018013020a041c084866f1a5221f469785f32012447c696487d8c6a18e443e86d0a23f008c0098441018e03243088d21020a346c16884bf280a072468e87b30eaa33b2812c0230026110406380c90cde34a43088d2100c2041468d80830212041c168802b18061c8439686d11a66075431a8d2f098215ac058877f10321fe42d4852f08eb174c23a916107f634b243ec72d06c2467a220c4410cde34a4082887d19da03540698d251cef0f7468e487d8f6606f2220c66f1a52110469383512961110625a86111a4201840828d1b01060b443be8eb50efe39e475987f910fa34dc73b84d11a5a17fca6484b5088139de0828d1b0c2234843378e771a513a1e0cb8d329cef34bc25a808305a201843bf87f91d6a3b1c73b856b1a6539de25a847507f60fe46968d2b08ba33b48128f0490fb12d426a84d31a5a34cc697856b10f919be337884f020a346c0e986111a42020c084810705a2300c74385f3201234b48028d230c7234cc69784c50ad639da802c2d104264012743c66f109e041468d808305a2074c3088d2100c200ac083810929b21dfc3fc911f0f3203d46018d331d0e34bc2b581970726348c31b86d108ea0fec696853d22c13a1e68d80610c723a1c69154d9980634cc26284c11a5a34bca4ed1610c6a527288fc66f109e041468d81d30c223484030808305a2008c0098763016212d40638d33097653d2427c023002603243ac80c7099e34c2337c1051a36074c3088d2105a203d401180131a6e447c0648759018e34c42668d2d1a6617fc39194d9109e19baa6cc7591a6234cc2658d2f0ad61e640ca511f9a6e041468d808305a2074c3088d2100c253143be88311a66447c9d7c5f71a69447e39182d10cdd1846a6886109e8700dc7874f1999da1d4c3eac5f51a69184608481070052300c13387d51a5a182630486110da11f566018109020e00a4133830b1a6e17cc0828d1b05a21f547a194bb1e313d0e26387591a62132c6978d3307f615ac22087eb0fee11d278ccc0306160a246768d37098e17cc04187528fab300c08481070052099c1858d370046004c0638f1919da1f540758d309e33008c00980c70192300c08481070052099c1858d37098e17cc0828d1b01060b44a5d875285a300a460182c705a23d0c69b911f04ce3c6468c810702120c2a78cc2c70046004c7a18d3700520b4488f82670d06031c2f98f191a5a02bc07a93af299a01f467694d50272058c2228d271a3a1fcc135876729ca347aa6ad1871a6553364898d32a75f0b1c01482d1223e099c2f98f191a5a02bc3c887f321a634ca9b9cd31215e03ac68e8ced02c63c1288fc2d11cea349416694d89e330b446018f191a5e432c7a18d36a19700ac01490a10c1e18d419490ca9e873d0c1684f1985a23c64a6c832905a200ac60182db05a634dc691860f0c6e432e9b99160a153008c0758f529e3311bc16882c70056007401180290026300c13390a10ba6407c3088d3720c21914325864d1a6a0b6c167829f1a52349494694a910ce09a413886d11a62347c6768e07006e3c6421d8d2a9e870b3ca634797832e34ba303c1411c7224c2185c607275d0b466998d2105a2348c16c8d370c7234bc16b8d2906160e6c68d838f0596349400982c71e863d446768023218e347405780f50ad6065c3cb879d1d8e1fe423a8009265d0c2e69082cb1a4a004c1638f4305ae34a401180c705a2348c014830b1c893d0e0118d211e7a34c41688d230596349416b8d2905b2) (ReplayFast.packedGroup 6 0xb8c42781911a3207640a08d2d0a6e0b4407a87ed02c6503c13d8cec85ab064468c81d9028234b429b82d519da1ecc68e91751a690b5699581911a3207640a08d2d0a6e0b4412885ff1a6e21dc0c88d1905a2076469381411a5a14dc07a87ed1d86058c1a294b31a3909468189403088d02c612883a51a6e02c469081911a32074404181411a5a0b4407a802300260b8c42782d5018e3d4407680f119da347469881630972349c74d834529f10b561d28d37032234640e88083028234b402f82d1096a134c3bf8d2f1a661fcc24d4251874a34dc0c88d1903a2020c0a08d2d00be0b44692932b04a21dfc3f982d509a634bc699849b87f614dc21f42d59a4a4cac0c88d1903a20b44041805f04a21dfc41980b11a42182469383451a520d0c16a818f0056007401180131a661d4c30581411a5a064468c8537074a34dc0e8802b18061c8439585a90b4e15a42b58d2f090a18bc1ec8d1d0e3e16c424d8d308ea7050469681911a320e9469b8d2505aa18241a180b11a420d146948d330a6e4cac0e882d10106017c128877f10661ddc3ca80f50ea61c842d4856b10c91d4e00983d50c720e3c3cb460b87aa4a348cf4609828234b4a6f8d252656064468c81d10106050469682d101ea494476142d5a6560e9469b80b11a42064468c81411a5a0bbc1748d291a460d14a6f82d4874b02c469081911a3207440a08d2d05a217fc26386090ea6349499583a5068a182c69447538c12050469680b11a42064468c82dd05c2348c6948213068a3c746994609828234b40588d210bfe064468c86092656043c692866f868a53ea304c1411a5a131c0588d210bfe064468c81d10106017c168877d0efe39e43f983a50c123494337912b19da005c003844702723a52304c1911a3202c46908d27028234b426381d105a2020c02f877d1cf217fc13a912d1a3d0e960a08d2d098e064468c81d105a2020c0588d210bfe3a72087c1411a5a064468c80f50046004c0648759018e34c42658d3310ea34ba058c1411a5a064468c80f5004600a4009810f016203243ac932b1a62349416f8f350176099c2658d371a660d0c6978d350bea21d2058c251032234640e88083028234b416880b11a6e349c1398f188163020c0c88d1903a20b4402f810f04a202c471b81411a5a03d401482ed04ce0d0ca66425182823bfa087c18f0322050408786091a62063c12882eb074a064468c81411a5a03d40118013099e3b440638d1d26e603ac3ae8ced0f12058ca6a46099cea34940c7825105d60e940c88d1903a2020c0a08d2d00be0b4425c877d0c0b1f247d58d34874b05040c8884f021d0b560c88d1901060744168805f0efa1f6c7ba4251831e050469681911a32008c009810f05da213c12884b50972031c69890af26e603c40758d1d0eba349467687891e4a058c1a18f0a84a306440a0818f021e0bb442785f3032234640e88083028234b41688d2704e61d4c676410fa77a519430986cb021d05060c88d1900be0b4460183a504a20504690860f1a6e34d43028d1b0106074416a83a5028234841308023002603243ac80c7099a34c2302c10b021a18220a0c141032234641a286051a52349c0e58f388c0b064468c8141068a34a469386050deb0f5c69246058c0a33b412883a50be60b449958fff0ee9182e17082e71a4a348c99591628c0b05040c88d190f1e0a2400983a504a2064468c87b31a3a072c37a90a91a621d642f98c031a4e09ec13c8d251a3e34d48a49113010634dc68d860b0c0a394237ac5f305c209841738d251a42348c995913084a3094467681410322346437a878f9a520d14144c2891a411bd61288ced096a008c009807d018e0bbc69b845f29e509460c890b704a202947824611a9da34c2128c0f5015a064468c875d0f12094409e43a580560e943088d3108be33b422d8d2b0072064485b84590a5e346407a8d3303b204f471b91848c23184469946b1aa0204f2308c75909b200ac1d284590a2614bc0c88d1900be0b4407a81d90976184467687b30d62347469a85430b7a1fb49c38e830b5e1bd41c18623129d184601583a508b214bc0c88d1905a203d43c7813d0c221fb23c7c191216d0ede1688e051a46021478743a582820d0c0c88d1905a203d401480c5096a134426684d504ce34cc6978d311a6e34840ec80870eb20e943f68d190d6211d467643a583223464128c5331a6505060c88d1905a203d40a084b509a213346998d2f1a62076404387590a663b0a0a0c191106238dc3b183b719da094469081411a4a42dc9958f048283004c601814105be219c77683a51a6109461db8ced106238dc3b1878f1cf20b4443e82511a4a02940a043b790621e4440687b308be3474698891b1a4a05041db94e084a30b44128807290fb4084128c00704a120c60c88d191062076469948318322346407a813b0d623c7a3decfff1d391ac63d981651a3905060c88d1900be0b4407a802b0f7a0b8c16f82e105ba34dc6908d291a46075c04281411d6a1d646988d350bee1ac473c845f0f1e33b485b900c8f1b1e3435847bd8322346416880f50046004c0638f51019203b46768d1d02c6072c09d8e9b0c2338dc001909a888339d469043a5896e34dc8658d2e82831e2c76581411f461ac20cbc34504a1064616880f50056300c08281070212346c04181910882)) (q (ReplayFast.packedGroup 6 0x349c05483d7001e33b40348d2100ce07bc68c8011002634a49d581d70c36405c12840a9888202a469b800f002605ec79d80c71a4608841708eaf1a521ed474687d910321d740078ced1e0a056c0a090b682f70b640078ced0026031425a817b0eaa34b443384d11a6234cc6978693297219b40ea81db0426346c6948d2307360ac41078d1e82f7003c11040a9801e33b400980bb05c634c40638759096a13542698d2d1a5e34cc75680870fe23acc3f98e790ece40ac01b8d1f04d234840078ced0022004c867900b1e0a34a41a190171ced003ea6b94bf02f634dc032800f1a6203ac00980a9099a031c68f82891a6a1a54163932b0f6634742fb820f04a638fc76582a30f8e348c74f82e71a5105ee032800f1a6203ac00980a9099a031c99582f105d252fc3a740a9801e34c407587b31a3a01940098d2d015205ec69b84cf018e0bb417482ef1a42348c6948eaf1d961f1c8d494ee82f734b40078d311a6a1a54a5f8461133102a60758d3500ca004c2fc85f51a4234dc1768ece801f0a2469a86990f6634740078d1901521f2c4068e831a6502a63d98d1d00223a7c6948d2702f63b32007c2cb265634d43d98d1d0396003c69684b92855003e1dc800f0f6634740e582cb00c234d434c932b1e2e34ca007c7b31a3a072c1658061265634d404380a9001e34bc20384d102ca1dec40493871d9614bc7d0825284b3134c12c44479dae0faa1dcc7b31a3a16c469943b789723e4a1d2c2f11a6e134c6978d33010e018c3ac84b5042a087468f8d23059239c41ae8fba8727349434c932b0726085410e8d1f1d82348a1c9c4d11a5e34cc26a8d3726560044133835d0616534a1aec1d903b60d72185c05d010e0b3c25a91eb1e1e42f401883ff043506460c891990686349499580111a4e0d4c1aa834b1a3253ac77282248323058ca74413f84d6347c3b287c900220c2c694813f1a320d4c4288191039a347209fc75d061634a41358d1f0eca1f243c480b91806075c0c8834306aa0d2c09f852f0a6a533a0c8c0c9016e064470294ed1a4642bc8d48d1c861709ac68f80c9069e381416acf291a450b460648072851f0b2c995801100263b1c7658f0510fa056c85b834302a1095e68c81d70f6d0946a6e8d1c844307bc67641418022004c0a981510a5e0d0c69987231e3621e41dc838f0ad205020f7c0d31a3a4caca6e8d2483230174702919b1a46347c04282d3006e3a520a0c1a71a35016622d8d2b19da017403580110026348479e80591a5e050469b80bb1a4a0a14811875d1d1a07bc69481911a3a50cc6918f3f06860d147b68d1883234cac02e819083df004c03580bb1a4a4cac1778ed11a3a064669981cf21a1050602c8d2f00d6348479e8ced08b634ac26684d90026130c0a080c710ce0324857828508ea34740e681cb039234a468c8d1b06a252ba0a0cd351a4217dc26183f919da00e400980b7298234a40a08d2305ba3494142932b204611d43ae81d71d1a346412b83432961050600982131d5e1ec47468ebb0fee1d7414791cd00ea0e3c1c98569216e39cc68d40599a4233b422d8d2b00b234dc0a0819105fe34920c8cd3519da4cac81187650f923afa0a0c45b1a5600e469a84cd00d6004c063886701923494039875d106e3f1a02cc40700d63cf422d8d2b19da13340088013180602ec02c8d252612408c3ae87bb1d1a05040638f2d09ea121431a86391a46084c7578f3f051e17cc1a1838f22c21a3c28786fb1c9e0864197414199da116c695801300d602ec69290231d8e4cac17782e91a52348c0428d33219e33b4052845b1a5600e403987630f4a1d7474680ad015e01ac0088013180613242608d371a5e02ec02c94b51a420a140a082ef05d234a469187b71e7e0d0c7b681511a3a056c0874141802601ac2648d37014a116c695803900e61d8c3d280ad1da234740b7810f8b5e07ba02cc40700d602ec22d84cd05020164176860f005e031c79691610442087c27a943b1c9e1a3a05dc0f10175043630d8d2082171e8c058cec7265d00460a08d2d29be34cc1288d2100224caca6340118162346c16a8011068600a41288d2105d6099c601810d02160c2c0878d23010a17cc0c88d1903b20504696805f05a23be2087d44d1dad00461288d2105aa0bac0c88d1903b2050469685370162346c086810b05a203d40148c0312261e443f9810f1d86021404380111a4634bc22385f304ce18ec1af86d0821f0504696884f021d0b561288d21028234b4011801305aa0e940648759265634c469280bb05be043e69b87d5021d0e9669483a5028234b407a81911a320b5448987910fe61e2c1288d2103b214dc0588d1b0216017c16880291d863e540088d23088e0b942f9887704ce34dc1b390750dfa1c8c49b43a585aa050469680f50322346448987910fe6094469081d90a6e0b441378d25087e4cac0088ec285ab094469081911a3207640a08d2d0a6e0b441a18e751a4a349c995827304d633b468f803700e61d9c1db8f0f0fe617cc8aa425185aa34940a08d2d074a34dc2ff8251028234b40c88d1901ea0b741708d231a520d143c6891284a3064468c82510cde043a128c1411a5a0e9469b85ff032234640ec853705a209421d2c2d51a4a064468c81d9028234b429b82d101ea0b8c42788771d860e941a28d1d07ba34a21d2c2d51a4a) (ReplayFast.packedGroup 6 0x33b402c8d25059e0b240868d371a4634b470290290c1a44cc6974011830a34840878d19001e33b409d8d1d02c6016405480c90022004c0558d2505920b346918d29043a3c140c8875d1f02346a055c1851a4201640878d19015202ac691915f1ad902ae0558d29030a34840878d19001e33b409d8d1d02c602a40648011002608740c88d1b1d2238b2055c0a901e234c40c28d21021e34640078ced027634740b18059015e02ac0648e9100e21d74754915083230e6c83b81a70b0e529a0c2cd2700b20b5c69482cb0de904ee02c80a901da34941668d290592348c1678d3705963484057810f1a320434696813b0eba4944a7b413b815203b4692805905963484a7294f0821b01641668d290592348c1678d3705963484a658e1080b302a4086805929da42ba02cc10d001e061405480f31a3a537c696805929e2043c68c800f19da058c0c28d250152032478182d50eca1f240c28d2502760434a6f8d2d0152032470886691a6d061608680a901e2184209dc10d068604ec69094ed021e3464054800f19da34c485780f11a3a2184692413b8152003c67694ed1a6242bc07881911a390436086800f19da043c68c813b1a4e058c79c413b821a043c68c800f19da04ec3b181850f4a34740f7c1cb1d8906161ec8d26827702a4064800f296d04360878d19015203240078ced1a52075c09d8d2501da34740b1810d298e04ee05480c9001e33b402e810f1a3234a40eb81851d6a3b2c425875d027634841a2887c827704ec0878d191a52075c0078ced00ba02a4064818510961d740f78d2b042600c401b8d1f042a02a405b80b3001e33b400882670be600bc9c783ff1a5e3bc46964213821e346469481d7001e33b402e80a901920614425875d044907be0078ced007202a4064800f19da0044009825700e242bc1094185815234a40c28d1d215e003c676800301923ef469a4185801e33b4001810f1a32058c808413b9a52061469081ef044234ac00880851a4608740438d2f015202cc89e8d1f001a0d0c0878d1903ae03240078ced216e04ea112c00f19da0b44054413b82763a04781422183de00340018343021e34640eb80a90192003c67682211a4a03b468e8163044a01c2110c1ef001a0d0c0878d190152003c6768221215e3b9c68e42218152032411086050ec90886007825719d907be0878d1903ae02a4064800f19da0174425875d0f3e08840f782571a5508860878d1903ae02a40078ced215e3b1468e41ef821e34640eb800f19da02a406480b30022300c693834b06aa07bc7a18d1e83df08548484185821e346469481d7015203240078ced0c36043c0078f1e821f02a4187810e827f16c42d3410f9a66003c6768d25027e348414787a31012043c69884bb0b5a240a087cd33001e33b405480c901de34740b781cf021d04fe0088013027e53440a8413f9a4a061405480c9016e02cc0078ced0022300c0a5813f1a5a14ec29e8e691a66099c85084551a6e00bc69a84c900621a540f790af20e104fe0ad80a90192003c6768f7f030a056c692852f015203240078ced0fd2349c13589311a3e34bc781813f0be611142638d371d2e4fd20c2c1851a5a0044009815902a6056c05480c9001e33b478294ab0eb90616008801302b2054c0c2815b068602a406480b9001e33b460182211a6242bc0788d1d031a34941a9835106ae0d346908d2908160b2c0e685f322d90886008801302b2054c0c283430152032405c800f19da300c1108d2501da34740c6826f06a20d5c1a68d211a52102c16b81cd0be61ef2110c00f09b20044009815301520bc4a1680f2815302a41288d3281530b9c691825504a634b403580a904423484165800f19da4cac02e801305123ad40438d2f09a2031c1748d37061617cc7ff430b844234849d7838285cf095405482211a420b2c0078ced265601740428eb50513003c67680a904420a3c69042578072536a12acd330152088469082cb2656003c676825504ae34a41298d2d00d6004c25d84c9098234c469b8d2f05de3a8a12ac2531a5a01ac0078ced015208846908011002609540a883431a6612ec26484c11a6234dc6978ea305d2348c79f8e8d0eba408c22d8d2a84ab02b40078ced01520884690932b02b634cc14787a31a4e05e40878d1c84a70954056825284ab088469094e701520b2c0078ced26561d52129c0a904423484165800f19da4cac12985f329be1d52129c0a9044234840078ced1a6a17e41c18eab1a65088611082e51a460bb469b80a9265634d434a94b51d82347a110c069002608846988ea31a5e09541298d2c84ab0884698806900263d4a129cd33044234c40348d350152003c6768013018e133c69b85f5059e3bc4128c2511a4d088603480a905e2003c67680131a6a031c11083931a5a3d1469b83a509a6099c6998d2f06860d74a7485370c0e24c400287f30ece536a110c00f19da34d4054932b0022004c1298d2d0c1e134422b8d371a6634bc131825d02b20884185425381523d143418d3684a31f7c110c1d91a3102a669280a91a69084e80b8d1c83df16b47f394da82f7083c01b94db045e1eb43b240a9888202a400985f70bf234dc696814185c63d3a054c0a900ce01a468c8d21028205ec33788ee82f702a40078ced00d234840f7834302f6347c13a8d2682f7095401b8f228283))) (q (q (ReplayFast.packedGroup 6 0x1a7a738c42b1a5d39b69ad802f0bb6441a734c4d3090933c60b28cf09ccf1a1480f4e5f810615ac26092e49ca308c411e802e9c9f183c278868e9c831b34194922c964f156c5934d15978e15645b942d385ae0b4c6dd449d893a345271fcb07074e2a9a716cb7f176d25be2e9896e832303bc0c847f183921fc2713c3871ccd384601c810a832f0b5c0cb4daf898a434a6cdc0db234d3626373924a8cf319e47bb4d83819e506a3cdc1d30f3535ce2448e269adb163c9864d6786ea512a69fc5d3287934de91d946a9a6b00cca134d338dfe4c4a698c4cb2105252e0b0894a926b14c449a46eb8e0e1baa318c5830c6134be3248fe09a5b020469f4d2b83c639ca694c7032231349e194937693b70f2496749c99392276a692c0d52055348e00e8f849a431b6479746eb8dba1baa68fc32724e51ffe31e864309aa1ffa68ecd730509346e0298e5e9a330744a104d1383ee0faa24dc067042e03f4029802f1c8a079c1cb8f8b0936054a686c39b016a02dc9c9921301fe529a683c1e5213d34160ed872321c1175609881210ba933ee6cd816f1a0933b6329900698070bc45c04bb5861e2e8e10083f2929b4f544a6876e974311b47d2846a825704ac5cdc4310a511bbe18d86ee970342ec3844b7b8dfe114c9064b558cba38325a8c26324392d260ff9102968f1b548a14191899e064225ac74909692c8643c8e0507392c7e6d78d8902c6344a57fc6ff0a89286e5ac8150935f1a1c4404999a6ae12049bd80c692df1a0480f86450c9a38624a6c4cf2482415c0778190926f1734215928492372d4c2ad89d49227190c31e890785d21a3a481c65d08ad23be2c7852490fb36a46bc81631a1521e6175826690ef19743be46f5a772060a1e3c3c70de921d618e92d090cf0eec192904a90cb0e9c50d48618df62202103c2071031216e0fe83f290a31cfca24484f9ca60faa41ec03f082e503404646b58b8e1ad4873863e9063392c8a04819861e0fca40acac1074e2c823fcc16b1f591fc60b4896e8fdb1a2c39747df867642923edc673214502b62b08815102e1fa43d1843f015a02940f6456f898a16bc298843f0ade1582085c10b12451e860b58fbf0f423eb23c1c0f90f051f6626090a68fab070402681be8f7b014c02781c28f6f409c49847b58206482a3d9c37b04be0f0c9b142c38c860b0c26991228f632dfc5e547ad8c9645323cec02d053e0ba489447978bb6094a3c7c6251c191e36326829905851df626d869a8d7320ec3e786b90bc51dd69e485d10d5e43c4953476f8e92194c91347598cee3f2a3aac4150bc11d4e7e1805322e10c2618486531f111d3e22991348e57196416246f5863a3f0c1b78edb07d919be52c8a4f09b6288a30dd1950c36156c2ae8b488cdb01a417692348cd351b4a38462f8e2a0fb230dd195170e46542ac8b508c23360c6b3815f1a19182e58783a7155d182657f83a71531181e2ca8b9a8c0b2dec2cc8ba08bdf2e8c5be8bb48b5316a44f289c50a96274a2d4c5a925de26f22d4c55723ad169e4d789b30aae26e229ec6c70d9e0d9a29dc74b20bd130e1678f32896b0c341f6449b8bb244da23ac08105920a9c17b44578c3e172441e43b999f6341a1aec42928450d3632b85ee85131b143638e40844b1b1c112835d051216442aa89292886149a144c35d0d8e08941448555125225ea144c2890d8e1b24112834d20ba0d742c880bd0aaa24a429284210862275c9b4829507460e740c792de86bb1b2437f822506ba4bfc54a435d8dfe1b1c364834d044a1b6c35e83b910d20d741d6839d053249821dcc5910e1214941d5842f146e2e047f5862517090d761a682891c161b6c393865b0dfe0eac1c68a36869b089437f835d15f60ee4099834c87731644363852686bb0d741dc84418aaa268a205c67127d90ee64a68224874b193431e435d844a1b1c2aa892906b90e4e3c2811686bb1644293813328a10d5e1d3929c844b089437f835724722d6a1abc3570d9215342aa89bd26aa241c9514357844a1bfc5c086c91cda4d5497143558c920a748788fe0869b0e9c54a42258dfe1b6c112886b0e121894704834d16924c5c977434d8a9a155498b89bc844b0a2437f834d044a153414483550dfe0d3411286c906ae1bfc9774357874e241c54a43558dfe0a241a6822510420d542a68a3715f62ddc36286c90532095490383a286ab1bfc363854d20ba2bea112c821169228a41ab8b55168e0d5457786c9044a0eb482242258d8a1b2443d862516be194c14c822486af2d24363905d15de0d562aa89bd06aa0e9c54343558d92241a1a8c54d15290d3637f83ab069a2a542a68a86869b1bfc364834d1692241c977434d8d921534483855513790d2e3269457057e196c42d430b8ca61d2480342e78d8e415216ac3a914d90b4699e8182851f113420842898d8e1be437f8b890a9a15545b1892913cd095632682990c85094e23e8fe484a3077490981a9272d089632183a308de49e2110c65926c9087636686c506c9084e25d81db1095064617790c4830b01949b4413b89760344245856b032a1e743cc87f90ede11c4004808c821f1c5c0e2410d83ca4e82057c0db1fe902ae34784d30c8502a604c939e80b311e4009c64b203d00462518e98801f01640c28d21001e34a416694c6801f06146908e7500220d0c0c28d21001e) (ReplayFast.packedGroup 6 0x394600d8e508fff006c3ff4e41803639022eac01b0ba9266600d89988323006c0c84d078036341a4a6c01b12990d5600d83548f6b006c3da50018036468a418c01b10611d6600d87588153006c0544ea380363a8a7ffc01b21213fd600d913c8177006c05d433580360cd27f3c01b26f11abe00d86ae9fc3006c8f94f4780363d1a7eac01b28493f4e00d93dc9f7b006ca14467b803619ea7d7c01b28653e5600d92a09ef3006c9e74f6b80364f0a79dc01b2789360600d8d808237006c08d477580361dd2796c01b23253c5e00d939e9d9b006c9ce4ec18036481274ac01b271d392e00d910490eb006c43a4e0f80363f4a703c01b26d133d600d936e988f006c9ad4c4580364432620c01b1e592e8e00d930892df006c946495d80364a424abc01b21e1254e00d90fe924f006c79d48ef8036427a475c01b218d239e00d902e8407006c10148cb80363eba450c01b1c9508e600d8238818f006c063489d8036383a017c01b005d225e00d8e06912736cc1b3488f8716413a445c6591c75222635b8754878f1bf41e3473b8c8e19cc39d90968ee3006c86d83cb284a4f3c5d14107820e3b32308d2e91a7e151c4b744ab8d8e3f8c9c0449d853249ac12a4457882a115a1f2c01b0a2e4ec401743b98da20e2e00d8f6a8517006c78b908e82bb16042df40bf80364cc205ec647119502ce82086c70b02249a035c64d0e3d01a60cf8ec080cf4e9c0e24065884a23ba02dc03d0552084404587710515009e00d812f26e1009607e81528047187c877401b925e127400d80bd004e01ac21d859327be00948ad838b0046192c7eb402380b6006c9ef80bd0046009409a837f00d2019c032921d0772223a02dc38b017a4f7c012915b00d6016c24e406b80364f7c05e8023004a04d41bf806900ca090c1414025893a02f41c58027003602cc13a8025235a10ea012c0b300d6009424e838b0b26463c25583e4816701ac67a888900d6009424e80bd0716009c00d837f22e241bc67a843b0b26463c44784ab1fad01ae102838b004a127418880bf00d60194059842b21aa11aa059c38b093a02f402dc0270036222c21d402587160c1403480650036009436c86d50496016c1f1828280b70e2c1828025093a1c6c35f8719016650c40e2801100b641dc321405b81660e2c182849d0e36071400886d927be01a40338065243a016c44b889302ba1842449cc1f18ba0d14449489780361b641c58305004a1b54125806900ca31545f58c6d006e3df202dc06b00d2019c032805b188e30dc60e8c4517ca310404384bf01a600d40b481cd1d2a0b5c61d488b87d237a2444c38b060a4f7c308c8890756222a05ec0bd093b01ac0328468817b4f7c05e837f2102127205ec429085e0e2c182806900ca006c01280bd04960a0a05ec38b060a006c059809f0b220c4405f806b00d2019c032813322e20d0419f81c5203a46bc1ee80bd21aa223c30888e711d60e2c034806712a6514a447d3df1142225c7bc888e912f4f7c1c58311113a0dfc03480650c4a0a0c121889692a7090c188895d12ae254c4aec6210c4a25724abc3110486255a1c5c38b00d2019497645b58dae1624326903687173ef480d838b216216d21c5c0b30046006c275838b026a3e5404f901c871701ac032846900d20a0401286d7085e16241c593f09f971d2483e4fc78eb6459c34d438b8c9a38ec81b90b107153ef6034806506fe0a127ddc71707e53ae63a58eb882bb058c0ae8be29d870c7c7614fab8b0641e27d2c4b9087d3e8e2b48484893b12742da49538c46254a7d0c41309b2240a395c09d0e553e56035806900ca11ac14084eb047e4d22740ce811a313e4e0e781ec9f0b04cc29486cf067d3e062e492bc9ef301a403394529eef10bc6974f758b92187c2f04f4f84024baa792c6cf0a2e244614e83a28703015495f4207870e081a096c12d0702244403280670311244648886cf07023d3c7924f538c7a190c174941c8deb421c37a4f258256046c2108f249e9f0c844884e4d8caa10d42c79176917310bc72687150e2e22e27a2c5910a593d0e97b8a370a9a28a2768c02b004645c47d78fc295272a4c7688a9e9e7f1c4c38d85ba9e7b1c4c1f94a0f874e283a79ccbab0b2e2ef2799c88107a9350604080871a81363e26384449b1b16242964d719c0e14aa69dd137277d16a630d85a89a7334ec6b880cf1a7134ee06c80cd1a75362e6c78d8b098236326c7c4c5097e363a797c51f0add3ca628f804308353c9670393e89e3f1b4428bc5171e3d3c8e770851124013c7e28a802e881b10348464d75826e072c6ba81d91b313c760e58fbe9e3312f434b84e09e2f1cf47f785bf032216ea785c25509a6413a1a6c5cd06993c0e7048bc71732152c5b94eff8c9a176c14b863e8d6314d40b386b09df31a4c4f588e913e93bc6702863e9ddb0a647b24ee78a9a4d1a772c0831ef13b6e2998d189da32acc2cf8a949d9f49b45df4ec58dae3f52761c3c107393b0608c81bc9d5f012c21d4eab9c0237b46e64ea98bb2120c3224e9f97ba2f7c30f8bd69d3b2dd42ac8bca9d37295c52c861f14a53a5e240857c9d2306f40e2858727253a2e01a80d302d201c2743c08505923ad273cc73f2271232e39d88ca9cef0a644694e758d921b3430a434d847e0d32739c4d32241004e23e8012844f176c113469f89b6)) (q (ReplayFast.packedGroup 6 0x15345c65139955e44d62ab8a8ca267063407e818aa2630b2c6b0512d8bbe501a895c43100a614b288fc4531f7944665bc8ecea2271b8c36f8ad48b9f173c2ab9314a21b114c0a48540a20b4b9c52449cd8c42273287fc3f103e62e8a1e7d239079d1816302859723d925fe4bf855d14953e161bf8f84a1e319a431090ae93e72f142ae89f296e32dc42ab8bc4a1df490c54550afa94a42ba841c311050e0a148cd82ed05d6420a7c2c1331f0a0cfc218842119e9258e9c58962a1d71bfc22993f2a1c304bc120823321c12b26367853e86832b4c2ab8ac8825f0cf41a0812f19e943860138cf5067d42f60f38540942b07cc1f84a01942a2802682c4c91a0911062208afaa1432c547b090a10d651d3e1c390ec886b1bfc3a74355886a0d52760c3a70756285a37ac3870b22396c09381fd038a1bd40df4a05a1c22812726cbad0b2a2e4250ac3a707562852581c8d31f8a1a1c2424a73809e014c0e24a199d8207122f8c6690c4642da1b2c287069e0a021aac5910caa39342f881211605090e1b28d2f235a091412186490ba217348ed835514e6188c50c90bc94e729cc1b250bd9406108c1d490eb14e129ce69791ad048a090c32485d10b9a476c85e8355140a108c1d48a7321d70eec78b4a1994320d921aac3550c460d941d583a70b9a19248ed85d11432285c3ba8e41033e48c250cc6490b9a34bc36a870104c644d41ff904906ea349a1aac3650b9a476c85e836507560e9c50c8e292466067c1aa50e7860a3ae2870c3a914e542dea348b5f0aba270a7ffc7030daa173432491ad1a5e42dc8ed85d121a63fd47ff8403064a3d4a869c245046a00ba824d0490ba2091401750cb87860d8a863c1032745431605b80c509f12c0e9db86d50bd61b2c3628b02a17b42c41b250bb80fe0dec14350b78daa17349b550b186ea41be1888fcb20de4902357c9570d5e17aa5a9c6752241051e1bb83c5028e0d8a43acaeb0aa22bba2e7cb630aa22d4a11cc2390b9e21d25a5c3111f95175e2eb946316952d368588b4d0aaa2702858c55b0a9a273a857c9df0aae26fa854c4211c0d428e2c0871ea1230eec98546ad803a027a1b2c3650d5a424418887492146429e32386b2a1470dd41888749214306441f95091a6160d92356c36521220c4483786ac9d9f3b3c5cf509fa22a0d8a848c3752121388628392831c42416a84dc50f26f542461b283112105423e0f983eea1071d2431786aaa0df0f141e18ba2a0971b5c28486d09cc31b5c44b8fe69a3710c423680490a592e8e27484f5018d2e262bc871b0da10f3e98e8b5a879b0f341e780c691270c94449839e963750dc2934b158e3a1c5c3554b039a3614aa48dc91b0a9a15544e349d596062e242ae89d4960715449884609906a2c0a29cc50917450d9684085390c120d94312862106ea2c5491d8b6d0a0e1c0c31286210b223984941933b084210c41d38e071636088c7144b158a720d9431086250aae2f023d9c375029601fc3d98e2727fa07dc063844f2411182e210802e8a7341c4304443d887a04dc29c460985c20d9431086250c122e4c2a88bc08c130d9431283750e02098c9838b1520fa18242a8860a93c7412c5c2855513c5412e2ae855113a13b461d38b0e9a67113c72c4b1786ea1a3618783ea8baf15542a689be86cb0d94170c3750a763ae41708373878a0dc644e91ba86d312042bc436586d22eec3118bb906ca2aac83e83a716150da62eb868d22e204cc2ab8b6686cb1c041b9831d22e23b441b88fc304c6232c1b283691a664df2346c5d7156e1a3482589eb20de1c0c2ad8b672476164428392830862108470383a7044638a458b506f8bae15445c6504b8bae155c2a88b671cb62e3255ac07f024e48f2346c5d7156e41f4837468b8d1a1a2c06345d78bae0dcc18e86d90c4645c47688fc3025e232c099930716ca2ad45c587030a220ee255ac6230a9e27a22ebd04b0c46175c55a50718ba641c22ebc5d721054236090802e8baf412c31187070aa2175c8464ba38dae499c7cd45d784c61c040fe837700fe5234141830517461b2c36686bf0bae08741b48f9b2392050c0918e9097470ddc03f8ba294df04846b84a0194de0ea4500504b8776188c1ba907d209615744f450838aae15742a889bf139a16448419070a11b2f3c72d8b8aa0970c9482585511715420e2ea905aa0fb0eec1ba922e962b0c748b88b1501fa0da283ccd2726fd41c613192b097471c04131948d0c2a0bfc187868317460f140634ba3850a0d8c1878147018d2c565d18fc2956b2ad41d38b14a0df0e9c58b50018a22400240cc6cf2075082e1058818a0bf383c7ca5031870e406a814c64d05320e349a59028a05f0e34814c6830d0a383c9a980c6a04f120c31e5025813a164c0e0501d860a3b663a58ed8a0371d2c87550178d061a14063500d8d064494268901ea0171b5c2c89084a013081c7ea50058c963b126f8c4d9278d379e06b902a9bcb077c0ab4d5383363de26a7cd531bca122c2448d4e9bcb37942478d509aa7354c6f8848d1bcd1fb637d87ec80cf019c0e14f4783ce1522792c13322e13b0e0f29294863f0c3c7a34251878246ac761831f06fe2144945892105fe094200dc01b1e4935c600d8d70a007006c8f04f1f80363c7a28bc01b0a2d34ee00d8d3a9e47006c7914e6d803639b268dc01b1a35) (q (ReplayFast.packedGroup 6 0x161c28a84830afd0f1e3ce8b78874b00dc6f3437f88d6475c1434371880e1124489432188221124226891285bf43a45b94251850e0b7c141423b93ea27c4a1789ec84671ec474f412f8c3e27d205fc7430e19009e013873f078e009c1bf80bf025314ec1e483cb06e104963438734817f009c39f837f0db20494225812f02524e4410380bf0bb208cc3648921167a09441f6823b05622de2128c02d171908ee39f820704661be41f783ed03ee0bfc15880c723c21a1c32242338bb200b47ea83210d0e11fc1d2412f804e1cfc1bf812f046608ec8708bb504a20c8682090db1faa39146994251864223c412843218e7e2ed41908b8d8e5a39145c68f6a86432ed41f783ed05fe09dc15883209a671a1c5c6c47f0c89112e0138b8d089533d637d8fe2971b1bec86d83cb079241045ed86871e65112e1bf80270df6436c1e590e10056112c288927a909f155c5b547b1971a188c3128bd08d0b3bac5d646058c0a17ba19fd0170c2d04963a48311210a191c6de4027804e0dfc0fe812520cd090614f9160804f0dfc013874b048214ec10283c5078634ca191c16f1b590906013837f1d720bfc102874b0db209043d88d328483082c75c83050e9614ec75c82050b1a4d3c4b281e5038243f425485c0804f0dfc0139171067e4e5c36682410e92415c92081f3201e0f52120c37f004e0cfc191812f047645c41208cf50d9a4e5c119884f1c8a3a3c3428fb51d391a1674786cd089a51948d7868516f209a413683d51d4202d42009296909f0dfc01391711c9a0cfc364870f064604bc11d824119ea1b3436793970db23864427840708923d4c325862f21aa09dc5d0484f9d520fac3178f610402213c241847b013e019a754c27708d210842d44e198d9a1b242268e189c9b0dfc013833f064604bc8b8824119ea112c7268ecf0d921b3c7a34e9d96f23aa48af9393255539361bf812f046608ec120802722e20cfc9cb8cf506461b2422586cd1c9a1b3474e80c11d9f05448b24e9d853e2de48b087150e3a18bc94d92a9061e07cc4cc81a69c9b112c70c4e2d9e6e152270cc619224a09a41368e1921420fac5bc8401023f456c2334027804e04cc08f83790b510ce684f83ea823f04bc1198241004e047c19c838b0db234ea5bcc47b1fc9232e210844b08d1009e1bf86d9004e1d2482b81b72109009e013813316f119162ec8644909f17647164027825e090411987b5004e112c465837f109e3e342a04e2d8c7a190c1748ea09a2b09242a38462978b3a744fb4bb19a2a27d25cbc48120292dfe20a8b728f63066c3d848cb9f0a232c5bcc92f0b510c860f980c7089211a42358321080a02ec32248cb825e232c08f830f04ee112c234846b083e13e4061936c959334446d681631b0d1ec61df91aa8c0b1ec4302861f16f23932302c605176216545cb47b18f62187c76747b18c0a2f1219ecb7f0f6238b42ca8b9c825f3e141bf833d025e1b2403c870f159216a28f0d409080211fc27c8462825f0dfc0978311050d04be1bf812f050d0c862008ea308c904be1bf8fc305fe0cf40978321089a5194234846b083e475e26790d4a39b2b7c38451bf871645828d4c64b22c1428670c8ea105da19126dec74921410c8619e82830642099a6c1cd350eca1f2417c8d831b7940062e991f1200200ba8d3d1211225043e0878e9107e1468e26a8880962b1d2458a919987e606441f64ea1a186190c38a8ea10c5d464e91983bb230b36cc1b14b33965e2d142cf8b32a2ef163c258517582ce35e28b6c64d23d137be8b685f70bf237ba8b6cdc50bea373a8b1c0d71e094586055863ea2bf0e2c31f4ee79b62350c1548dba9d8b37846c283451b952f2677383ee970b0a1443c83ec96fb2e3c5d5859f17ad082e3a5820a8c0f195476245ef8c0e2e145e4859f0bdd181e5be86070bdd3a3e0628e8ea2b703bc27c4e019bde373c2fc8e008d6f105435b4b478b0e2d1a8aad2490e113bce28786fb0a851ade41d880f0bc21adc290488991123bca1a8c3511506154454351518eca1f2417d514d9312155c4c6514993c2136c4db4ac98d922b242258cf485bf0b7c133514397461aca496c0cb12593c6606e8f18827f12ec09f50c78a46431a6a0c0831a8135b62858d6c85870b0c31f475180ba1d42694c02b1a5111d60678474a2070bbca304b95898e52020c2c04b030924b601f892c9057075441549998a1e26623c1c16d0f0502be0e780ae827f073c09f413b83aa04ea5a6cb4d1729419607793da95d72bac2a6855b133d2bae4ce855515d53dee7bd900980aa10ea1c2c5c50b5102fe1c28cf5017d2bd654683a715e9283e50789fb075229a2507c3ab141d34ce44e910283070b442c98182852b164482d928316360484210896f1ca200bc14a83a3035e0af2526d31f26450b461c381fd05a1060e0fe93b50306027c84382070e2e4aa208dc557149902fe08d8029017d2f6e39f86fb20112e4e2718d32971b2f543108bda856f0adc83249eb971a18845c948e991d227aa773cfc903ce22ca094c24102512d3e9a686d095a31d2c1049216958f3b9c5a7855b13a129765688557158d106e530855714b9006600c87e708352b761218ad70c422b721a8c55706a140c61829030a2831cfc7b5943e828b1bfc0a24f23899e3cca0a2c45325f24ad420f842d005e0514791513d96ce) (ReplayFast.packedGroup 6 0x25e24c1c07f247a044490082290d7125e62d48b7b138122ce85b8a5d070e07f403f831907d6409c45949659dbe21ac182870712ca25e459385a7070e07f4876822920ce044435c49799dbe21a4705886b1076222432691f3053208a49a591cb0bc61ad45ae83ad071a4d4c80b4965966a22245af46b784520eb435a85e286670b4400d830521021adc1c381fd07d60eb443d83330b5e36b235bc3330aba155c1d3899c866747b457342d1a1023cec8408ad322723b7c4348e0b00360c141c381fd07d60eb470691e30cb6287c1a8401ba102006c9708a330dea260a00dc2d1075a2b4c8408edf10f621a4705801b0dea393c8dc8a4b0b2e0ccc1d5855d12f10cce2cb8aa51526478c8758aa280373b7c43487d105a20eb443d886b0dba2b4c8408e17070e07f44b2801b19ea01fc833818b022204dc35c86b70666155c2cb8349158933d676f88691c16383432d887b2272478c5498a1f96f643ba00dc1a30b0e41743ea801a92cb3b7c4358a1f00fe419c0c5811103ce3cdc35c89652669287e67a89fa85a3287c2c89073024e396c1689124a0e7420483992e11307265c1d5855d1305265e2ae8996a0e7287c3838ad32102393c525907312ee0eac94c50738b22141c8288b1b0842234e4698f16949716443838efb075625dc2838a4b0a493bee2c8929d0a0e3bec2924a4ba1d6104c8848a4a9df743ac209930e9c9f0b542ae8e4f05aa3b7c438875b229a4212727c3ab074e25ca510d29d21d6264250fd0811c2e0e1c0fe83eb14660bc403f8ad321021b7476f886b10e21d6c91e81110d6e155c51083ab143e42e45174a21a2721a7c53c46b78d6e0eac514888914411ade54386b714f9385e3838a67a7ce0eac79d4a1f945e136c50f4a0d941a0eac5334bdba72a0544196839e95f33bec8ce81be8d5b43a435681a695a70c0c8058bdb061a1d2498b9083214e4f5427a865b0cee1d6456983ad077e3834548879d074e156c57c4cf5875229525edc6470e920c4484190730d66196c33b8ad3075a3834519ca3315212b4e188874921fd2b3632586891c2d29a656983410aa23f3c5664a5594da155c53448d3853a3e5233fc6210c4a295499d467d8e7e401204dc09b085a16122b6d14f11a615b2177c2ef22bd13de18893331f1219fc33e871d09ee393a4c2c55d1309232e1e091c482571cfc67a8bda823b1b5c28388cb023a1bfc10c812b005d481e237856ca40b1d7c03a4521882a14827f3c5d31fcd438e32390e2a4030c143a75185a30a42da4f8c24313e1461687589e2a29b15740138993253a136c3be924f0cb62dec4c84a919566155c5484f3ba29a15748c6420984120e1c3a5807f1791393e3a5820307e113de33e874b1ed63cec27b4b8d85da393a16ad38d05a91d1e3a3918496f317645c648b98bb22de2032c50b00c90a2614488b883070e1c0c142958a0e0a527cdc0271f35397e0ea8e5e9c9f13547274d0585b634123dcc0db0f7139061938e40830b10840c2508386221d2427890a69ec70e1c03f90829a270e1c68946738382071407f9392862b1b1c9ab43038e7e1cec05e86730c8e0c0c18a86a91d460f2c7b151c5853247124fdc9ff0aae27ea8f9c64d22f61e3418380971aa6383c78586cd0716067c43947438b1a0da43a14ae7874e2b9a8f6cedf10d622241d38aeea3d709547858484911320ec44451e19cb6154454e4d53853212741d093d309a6354a8ebcedf10e21d6c3be8e0d14da0ebc530518d950e156c4c6434ba2f60bc414c8edf10e21d6c36e8aaf17020d2c32e8aac972f19345cb4a33875628ca805c7492015222620a8888945b17944aa90ef16e23b7c43583ab0d72147c5165117a4ba445a8c2c4f10b0216ea0a6c703029a144c2a14b5386a60a1a4a8c4810c61234e32d895086db1734324864316a6234a132c26506d92cf63818b3c9eeb0c447ba443584c610d28c1c591003a04c403351258b22496a356c6ad243543a6102858d21f5406e1bb901a830f052c0c350e183e64f42168d3b905a1437639f9006a1b710cc2118f16a14704640df50a1833e4b02535c3a914d5427e1e4889c8fdb1fb47ea4b97a1360c1c2c38b9713323de414982be94230e9c508508593f20ea453342d585aa27fa813c3ad21b940561e0873f0c921734945918307e13ff637f8fe0958f024c04b9017158d3f8e3a590a29473105451c4fab816a4b2a161c29705853e16620846a92ef25dc9474f758c9e3e227a9c4cf0e693d1e23c80c68f7b1ef495446898d121a1c06342b7809e0ada51bc55d2705268e2ad89a2888328dc2204eeb946228ec2a58a4e9d9f48945b44a378aba15444cf497b8e7e0f6439a497792f615742a8897692f725ec2aa8a369b0f374c6b58d871b9a34447fe8de293b7276c8614ea989d6092259bcb61082a2cda750d49b11393a7e12080c5234d2dfe12d825f04812d0e5bf8b429d3b134c3974e4d8c8618f434490c29c332c0c2008fc49bcf09243544dbd96d215645de4737853e391434487369a6710c47d54bc1805e1ed407e8542971b11fc343863c967b46141cf4ad58eb218fa1e3c38b078e00ba563c38b204e00ba4f8cad70c462b5243ac8750a9a155c57d49e78aba2f024e3c64b2319248613a80bc91e319c45bd47b188263dd23cec9c70aae279a2f8c5f10e111d0e9bd80c688972b1c9a244498346)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40ec46945d58dae164c3258f4b1ff608040f982ef051e1e7431c847b073a20647ca43578036113410281fd02363f3c1ab444d8236006c99c801b02363f3c00d811b0f6219f42ea86ef0c9649bc19988d30a161094190c47b06410dc622683708f6304c496e46ef8036046c214801b0b261bbc296811a8ddf046c09383568bab046c33e801b0b260eb44bf86ef0baa221c1df85d3051e02e47248d0d117242cc32d8e0d13a9175637783ad0cfa046c36b801b0b263a3c44189790baa22543d8896310f62a4c1d583a7146a284a4bcc5931d8610a44bc46ef823619f400d85930e0e1c14377864b24de0ef44c192dd037e3b5c0cf91be93071b5c0908131071646a414e839712cb225c1dc46ef8cfa25fc1d6811b0dae006c2c9889512ca1bbc4ea8b5513c525e62c98979037d25fe08d92d7003519f608d867d003510e603e84388ddf21a43e88ec11322298c54b86ef14e125ee1d38a1686af0d5c2204979a75245ba35bc5930cb21cfc82990411c3a027453b81c101fe477c82a939289630c14197411b8036164c258820103e6046c39f86b71c8e414c3448acd0e633dac39846b78c96006a35ac0ff274512c608d84b100361ad432583cb063e0c3c39f8e4715991ad608d873f00360cbc325801b023612c439f8e4707820f2c35a8095159a3daa35ac5930d6e463a258c11b00361cfc35a411b8036046c45984b092cb3b7c38486e314d122ce10081f3060a43cc14980c708f2138c11044b18036046c04e8593038212c476b885b860a43ca258c01b023602742c98659083510b66a98eec88370c148f483eb070e4e921edced721e50a3e80b82ee8293048c96e411b8836006c32585930bba052408d83db0d7e17642ed8f4b1e2e10b414743db840207cc177901707b60f641ee91f90f390f6e0f9820105de192c258885b07d20c7c05d8deb08f20f6a42dc1fd03e62f6c10090170f3a11ec23c866d0c72417c1d081a900f2361a3cec64b1fca0a747d78e05095a4fc413f44b183e6192c2c983e71f0e1b0c88d839f1f5e18e41edc1ab095d046e0a4801b0c96164c2ee811b0d9a1afc72385db0ba62c8419983db1fae12c43ce8a7304951e7603f827c8963192c2c986bf06663f5c72383db0bb609fc8e493a48667176c2ec80a91e2e0a3c02a918e851f176c2ec86cd0c96164c1ce80a90c7612c208dc1490836006c2c9879d0236030c1df819b1a261f541cf895d0d9e44a423d8e25083e0a3a08dc79d070e052438383330836006c03f843905de196c80b8adf0e123854438875b10b60eaca4f8e0d075a0fac17891fb023628ba42dc70910e2210442d913888730254187843890b70bbc32d9017170243bc51682f10b92418a3cec3331c2d0bbe325909d0c7a0a6c7a34149829207f43ce4149803605243ce838711063a3c325807f2266062c0c681e71fe6048c47782ee8f63192c23e87ad0f62405c48941498f3a0e1c1f58387066601fc0c5885b02923d0c1d5835090b70e1c03f801b063e2e4c7e447b18b2611f40ce857c8f3b1c1c199834107524f9a35bc1c101fe4e8c2c281a68d6b164c7c383f125360fbc13d838718d231f46638bff039a00dc0378f7d02d2313461985e1a72a169e07e92d48837498c00d4333a432006a18dc64d23d6019c15a86430c7e134c9c0424da696383a00dc01b049a0c6c19943478e0e2c9c2d3431b86360d1a1a5c41320a10d1e39f8305065e42041d38347068328dc1a043478e7e0c1419790810e0e16a41e0943e8683268c5774333849a006c840870707560ccc2c886f512ee141c2928413221243ac4bf4333a1021c1c7a1812b27cd0936840824d14fa155c2ae8a79156a261a126c01b0e7e0ccc182832f21024a7479d8591049a141c2ae8525265a2882199d08106661b8c384886b0036420419986e30e1221c43ad8ad310760d042c886f5049a4a742ae8507132628843d88524868342041a889fb22720ea452a83c1206604ac32d877d23190cce20d8a610dea2612197c38710b50c6e32690dc852b1a249e9422587821cfc8e08e7910a207cc344897a8037420400d8225052a0c6c55a89d521d64144209910913e50c6e1a086e30e1221ac4c182d18f3a15742ad8b62852b2a4455991e1132d089600d830515a6420416882250aba154455a831b1362261c14a83a713350c6e55a855d1dbe21a470588710eb621ac41d8305065e0e9c19984db249e0c6c22090eb134d0cce4d4829513c50cbe2ae899310ee2882126cab51df50896569908100360b441268333044a3b7c435883b10d2382c18d42259dbe21ac41d86dd044a08a411e8231217e104c19742258c9a401c2c886d7060a45b415f8097052e225c1978413084206142f0802f0b8e0a1c14083e71c0a44bc11286d0865f225c2c886d70e0e14ac828812107160cbc36882250e090cce76f88691c1621ac41d8ed1063719348f982990d6e164418291f305323bb4822849d047a08c41d0832d1fea06bc6b8424da1022b4c16885911dbe21a4705886b10761b7400d8305155e29f4326824d06960a647768229047a08c485f85e308261ad46b883ad24ed09365578a611dbe21a43e886dd14da475c1d7831b1cae196c1a38aad049a174c112861485a33b7c43487d110e21d6c43586dd00360c143838ad321020b4419989650aba155c45989830b4e136c3be924f0cb6) (ReplayFast.packedGroup 6 0xa8424393b886c71e243f48537098a523c8c342bb85761ef21afd1190d090d666af835902c205ac67c43599abe33c467940bf8dee02fa19cc4cf0d1d09b60d08375220241bc1ba935508f5068608481a107860dca0d0c3750a7604261bc85a92202042403c837503421c0498388830ba639820d0c6d702120dd42c8843703420c141389193043609b41b183c5063e25441ef426d9b6644540e08e6b277106861ba810900fa164421b812104da1b5c10d827f06720f1401293d70786031c0d084251ca10686136837502120de42c886d7043609fc11484370672464c08889fb0db606841ba886504861c246fe886b15261ae4500426d86ea04242c884370dae01e412d889704da0d641af8121077109b6136825b06ea18bc1f59115276623a40d492412466295221bc6d700f210dc12d821b0a4d10de44b8526821344041bc837502121c04131907d291a220c182831105fe0a0c14f824b0b5200744e0926726fe1c742c791af1cea11442a38fd082130de42d48109086e0dd436b821b232612d429c83c5063e0f7c240935687bf0f7c80289e68a730dd48c9830f06220c141b1821d1b66445401280c31c4a04c42c881c1013e0a0c158909c896b0c3c1828375096a0f740f98a68886f0de42d4843704b604c443d443786f210dc2d44529a8de260221bc25b06ea10dc91983bb11261b1c0cf852908aa182a21bc109060a0de41ba907f086d12d62c881bf038a28bc452852a886f21941218d111bfa35ac0b689dc82130dd4084828484371b1c21b410986f216a4084835f06b2096c36b84b502120dd410d83bb0b2206fc5178526896b04c40908964843704241f0835f0776401c326825b06ea0a1c29c8a3682130dd414283790b520dd487084b506ea04249d9853d04be096c1f58287047a292c1008121018e109410d4a4b86ea3d84084853d0a4d12d61ba8f61021214f412d8a4b050d04261ba8f611b660fac0ef8153021215ec00e911504b60d0c143824b096a070c15a8a750c0a37446f08da5263235a253ac3431bc6374c6b593191b4d29c6014801d049529be6e284c51b9529a61b182831a46054a531c2431c19052e229814b15fd287e3818a1e94c3133c4894631a81218c252ec649269d10ce5d18a3287a31b5437e8d2f235a17343248433085608d43ba8e411e3e050c3688e1907a21cda52acb7f2196090223dc6d51a5e46b42e68649086610ac11a877514aa11ec38082631a4d29560cf923288f72dfc74f82410a2e0f0c17f8f6108f60d8a3d6c5cd0f591ffe26887fe9497092c9f89264946f092c8e49182946b007c014809f026a3a42519c6470eb21aa2517ce1327510b0e96b82c2945b1b3c1938a21963621ea42ec61f10ba43224a4c5d9033e0e2c72880970f19167630f89550cba3af44a4883910760b5c705885923ee1a6c34e859d22cd287e19493c0940f115443d49fb88aa1b5c7cd827e93cf164436b8305061e0f744f393a9272603fc22a929293e7164409883810a51279e182830f07ba43f47eb467d88f212b222ac1311735109623f842125b10686212859122020f148d281a107160f0c31884810906031c017825b0dae164444a8027176a01f438a845488f736cc2bd43b387620ecc8b34227878a423a111c32704b6086411182268643192c1904455a2c219f413e4425826234ca208c5d308aa11ec2128410886f1b2c367907880cb01947038437026214b24e0c2630e02007403c843126fe0a0c367926493072b0430f8abe90cb219450383a914e921961d58864828f01fc131948d028e0c3c4c1414983fa05224cbc3252089264e380826327c1264655891d3151d261e5a2841516e9260e2e989828e83098c3a0498580a6092a4c1c70104c6405c30a467da4ce19f24bfd017213925e63238ad492c70a5c1f248e9858a025c43d431b88a64822161c64d0b22049c9408947125210c421086cb0a1a225c18d82c29173025c8c148b3877646d2441c029064e096c9bf487ba1523f4a42dc64b08f6107c25648198b2602648f346b5813a164c53b86b503811ec62e9901724451e762c9809923c91bbe12582171f5119fe0cf83a28cfb085c125466988f600ba2eac231047a29bc72844ef9dde34d220dc02700350f962c3915707c90dfe23d841f0bb24b220a2c4ef1cc9006e840801b0c4205141bf874919da4f5433884b10cd10dfe0a2801b0c4218942ee837f083607f41829201070e01fc55a8231047a062c89983eb050a38241c588791e6e4fac12a8d311dd9106e39f84b0828b006c31081450e924c5c323840b200e19a20a2c01b0c4218942ee814506ff46144f388e8828b006c2ee81450c4a07f437a838700fe3824899818d02460e2c33f8453244643949fb837e828b48640a243db813a192c8f4859311664e920a2d263028a006c31290b71f9e278a0a2cad103fa051492286b707b5051698b801b0c4a4b5c70481450cfd0f6e2c9809d0382196418283db083511de0fe8593013a1cfc8cb928b079638741f9835708ee3de2147c5d3051d11360cf90a286af164c8c781c102324e4a08dc64b08f2133c256401b8036046c214844d040207cc00d83570b86452c2658ea31ef20a4c879444d8036046c214811b00360d5c53b81210f62170c23d802f052e216a1abc44d02361b5c00d85930bba0d5c3258de91e960f9c2ea86cb0bb2)) (q (ReplayFast.packedGroup 6 0x12ec053807d015d029e0758dc901921d7440284dd091e370c22e8d0b0066029a03ec05d00fa342a319c6391b7503ae07580f1050917be2988dca8b8318e46e3453b804a359228ecc330e3d135e1ba8cbc8297143c0a54437804e2a221dac64d058a3e3c04b896286d7311c1b5434da4220ed424c834c876b10ac2e1436d926e0db469742fd861a1dbc9ea84cf1c1e03947764295886e0ed458e82950e920bf41df83bd0ca60c348a142fd886e0a549ea82fd086e0a541868749076a2c7414c84558cee3cb217ec2950ede10da14ac455076a2c7421b829505220bf41d084d703563d9226bcbd908aa10dc14a82fd1db22f0c1da8b1d052243cc5a084db0742068c5d780c5016e13e41ce86cd0d9e009c73c83eb07e22f7438a87170b2e0b040d791a70a5635bc1c3945916dd0a5622a83b5163a10dc26b8455076a2c7421b873f0a3a0cd405c82948a3b066c9c244d78c9a411414c86cd22c112be620822088ab0ed458e83c1077a10dc326829922c21b344a483a2876b0e9c1da443794ae0eac1da43d18daa29721ddc37512750ed60138abe868f0bb47029160867b1bb43728ae286670fe424687d925ea0232191c98315710bbe36f8f812455096e0428fda8483034c4a0414f8d26137a0a6cae100362b5a0a1d257157102a69aa86490b9a0dd4013806f1ffe46b43ba826d07a242c411a832902861d0452a4079a20202a418f844f04460c3c4cc87b300de05340d3814f060a01bc00f8079062247fc120871d070211a20a7c0a9061e2664037814d034e0c141ba8027026a0e2c87a86c10d9e34ec12d8b5907ba3c3451a40a9860a0c441ba83c5044e053c38a80a884471c0c36b850708aa088c43d421d817617020e6c02704d902a61ba806f243a4ecc5a88b7e80df0eec1ba853b05de440483e9091004e38a414d829d24660eec0cd806f0c9607343258c4106fe02a425741cd84da07f40a483331e2e18f419c885a80df48cc0cd819f0a3a0c94880837921220bbc1ba907d004e38a414d829d29220eec1c7834707de2c5c1f587150e261c5c06382f1043a0cf403786eb1bc637f42f78a9317020eac328406fa12252441928e29053a0a6c83e910106ea0bbc28e9233033e066c1dd8347162e0fac1f787150e260e3c1bc8717018e087495990750f32504c1348d111bc636b46db8037039a0c8c037433d877648cc1ba819f068e0fbc38a8775071e0de419283bb1c5248cca48829d0536424483e910106ea0bbc28e819f068e2c5c1f583ef0e2a1c4c38b819b018e08741da833d1bf90ed61dd837507d6009c192949106f24acc83a8799282609a46888db7064614a210ec243086e0ce4266863d043a09a41da91ff067910de1218027086e34bc59d8d4f0566472402380210506119c227924d067a0ed221bc2431d32071402a838b1a760cf46fb8df31aaa122c3578b3a868f48cc013949106f207f40d481ad04da0d1c82d802727ce0eac21b4347a46607f4013826d035a0de4a4883471c42299a1a3c24306ea37e4013832503fa09b4714837505de48cc0d5829b0402400c12184d70c6e441c1a344d7889e135a1a3c3471bea122c6ab43b5868637846ff8db51b56073416d83b50fae3b1c765916b1b9609c46878037265d0bbe3199233064a44043ee874b1c5218e431d8375004e52441dd837905de45fc1f5826d0356441c35193e71a9a20643918db51bb20abc6aa48199b72376c1578d5885df48cc0cf8e29053a066c18f847f005e134414d830f1d4618e431d82ef0a3a488468a46338fba1c5c714829d292248cc0cf8ff50c660fa45398d2f049518ce714829d2466067c7fa851d0fba1c4c31d863306ea0c94013829b077645fc1f5826d1b0234ec89b88191a291f7671486390c660dd414d923307760fbc6c0837507760fbc919838f068606b438f8cbf197632e46588cbd0d260b6c2648f1b0e461f72418c831108b080406347bd821a4e6a3ccc3bb064a2cf4459478f8262225a29ec7490a79172e83085470b951bde36a873f23111ae632d8a628d6314142cf884c87671884436865d0d361e3c1d9927c8d530e244a646518e46291a132c6cf0d8e09921a0c3af0682528c32846a385a22f12342c1531c96054233acd2f235a08d402b84cb07ca4482328c9f7075e26aa305c2cb22d515b60e281c101fe502a1afc99308350ac6121841a821b043432884ed103224dc1254199867a106c1af911917210436086824b00a6013c15882170536191c3a48199037a41dc0cd8831174619d435441998e9207cc1008432832713a4519410d8daa193c83586d50bba085c69785cd0846255c07a8b4b287213d4274845b08c20ac41c7829b21b6067c5d18ff312a60f3485e81c7021a06640e0810122ae1c5c2b681930d4641820c9c691017a438c382919b0e0e182c316884510921e543b381930d0a33dc4ee8da100ee340a342cd931b2e34f46ca8d99098243e2305cd4119fa182c4ee8cfb03261e643178d7f1afa362c69c91808c5f05940b38d088c17377468b8d911c0633bc35842b18e920ac22b6c6470c72379a158c217053e0ac433b853d8c8e1aaa125c217004e092a29cc73f1195149e43986cd04a912d61c3893a88f708ac0138a64886f26545588559151d0ede2478e2b076d109643588691042382c2b640cf819e3a1a1efc03520550dce06e82f71e42) (ReplayFast.packedGroup 6 0x344816805b0c66371a0e6c01d1af2000400b8dc31a8605546d491751a16373422e81cd07ba37020e6cdc50a6a0aac02f8dcb1b8a034404085ad029e09646e3848b2905053e6e78def0d26341200ec01d02b605546d481df00fb07340ab401d82aa36a40ef80171b86056c03e8f8b1aca00740b6849a803b350c0aa8da903be056c03e8f8b1aca00ec00082ab0a5e03446e28063003a40b46e3401d82aa36a40ef815b1f16359401d93951b3a054407a802b003a00a41ee8dc103a63a246dd82dd12ba053a03ec00102aa36a41ee8d43002e370c000807d1aca00ec50f852f02aa36a40ef815b14360c9c0e883ff06d6012c127c16d1a1507466e680031b8a40b46e38e950096342c8568def030b0b8c2698f58821b342c019852f08020ffc6e3902d1b8901f600b8dc300aa287c00081551b52056c03e802d08061014690887b274501f602a83dd06d500066df828504fe01f46bc81551b52005c6e181611aca11746e285350972018c0ad8dcd0d32009c6a181a91b3a074423a8dbb042e061490a810d1d5e121c000822e821b009c86385e723b604340a987111ca6112a0a9d0b71c6a2ec203ec0171b860a140ad8dbf1b9a1a6413f81551b52012c01384d900fa054c2f485e7046a476c21786af020a093c71a8fcb053f42dc5d8424f8856163495441539a86056c0aa8da9002e370c01382851b9a01f46b2803b03be11746e284b91b7e1a641178487049e054c01481851eb9093e6a180171b8636fc1428dcd0d3211746e284b91aca00ec117848704fe14bc8168dc7080245f4a49422f81a23b8c046407d88ba44548638e52802f350c00b8d0b04ae093c3af40179a86123c01f80d11b9a0a7c13b8db10bbe005c6e7869300fa20243f28847083a156c31640179b9a0a7c6a182771b62177c247803f05b61eac3f2841912d2005c6e3822f0c723b9a16dc76d1ab90a7e6e68d43091e03446df8699053e137c155c4bb1b950a7e403824f8ed635720aac15502ca35e200cc277056636c46dd80450bbe084400c421b810637346df827f0d320dcc26f82cd0592201c6e08dbb0f2a085c15a8f9f1c8907a6247883c82ab056c0aa93951b661c0c082816f1a16320c0b58d650092009c09a821b27e505560aa816b1ac90556641815b02de342c0018049004e03f4a05821b1b8a16440f48dcb106a093c2308429218e37246e685bd0b6214c40c2815521ea3e341f58f4d038105560aa8b7711060de412192711c61093e07e815b02de342c013940b20a209b40aa421b8b221174292905104364b320a7c081053e18e41508dcf01160b6c75b413f804e04d2075c05d039e12ec7438ec71e0d03a624792fb1ab903860318dc4819f1fc46ce40b182da06a46b240a788ba371203ec4bd029d000e00180eb1b92372c2d88da901ce03b414240039b96000c6e280e11a8602c46d480e700fa029c6e3407d81ce342c019813f01d6372425d912701da36fc0738d0b0102018c0758dc90976032405c80b51906121c24786390c6a370c6dd840122420b2406787bf1d761f047638777223a3f7403e81d51af2056c02b8d9d020a1a12067c2a70592018c146908b041a36c47fa8637019e07540ec8d9d020a35e2058c08100c603ac6e484bb0192073c12787b91d6a02c468580e90c7636fa127c13f01d6372425d824f1a1603a46df82cd059237046dd82ab1012201c75987f70c72371c1fd848b12621f6423885371b3a15a46bc839b1a550aae0758dc90192137424585c0849f04fc0758dc90976032401980b10eda202426e848b1b8e18e41558dba816300cc058413f81d6372425d80c9027e371c1fd848b049d04fe6e783611b7e03a468580ed1b52018c0758dc9016a19441db8e831012201476386e510523f74333813f02b621f40b4852f0a750ede1b08dbf01da36a40e780e91a1603ac6e484bb019202e43308663076e370c3728809105a13742d284870ad24482372c0b51d663b1c6c78daf1fba14bc6bc815b02d214ea328cda91b9e02040758dc90f721a4c6e643618102018c0758dc90976032405c80b519060b3c34b8f190f72202440388051b523b1c3b5884b04263b94073807d03b237046ce8d0b014e35e40198fdd1b8e0414046815b090e123c0a88db31b860d84a1d82191fe918ee34c8dcc81c3038c06f828480fb342ca718db08007372c001807d1b8e03846a180e30c7503866e5800300fa371c0708d0b01d218ee6df82cf059218cc6e740e181d6372425d863b1b7e03b4070463b8c76202431bcec71a6903866d480e10ec61e9449140e18c6e36a203ec0eb1b9212ec03e8809100e3b1c3b580e11b7e038c07680e91a8636a4685863780664cba070c0eb1b920b341648dc101c2350c6ae8dc31a6a126e22e8d0a81c336ec0758dc91906037c0708d0b1b5201dca718e8b02b621f46d88d65056a126a03ec0eb1b92032426e848b1a86038c31b8dbe800703ac6e48dcb097601f46a180df01c603846df86371a1636a40758dc9019205bc02e8809100a3b1c057800300e118ee07586371b9101f60758dc91b9612ec064808100fa35e402f81d910961dfc402883309ba121c2458dc70a8e15a429985a280fb03ac6e48dcb0976032405c80b700fa36a40738eb11a1636fc01980730ece203431bc77b1b99029e685803301d6372425d947a80fb02040758dc91b96))) (q (q (ReplayFast.packedGroup 6 0x14cc2d68413002e000476d87911c6e20743b1856528fa342c0be89cb1b9a4c0469790f080cf005c0b980671a1505ce07e804902e604fa0aac0db0b620d8c3cf915c80cf00040da8fed1a85010600084a70932350c02f8dc6802f049c6e680171b92000403381d3085e07ec10d845d02aa010409789df13ca18941af89e2808337340008ba10082030c6e580250a6635e20aac7391c6618c40aa421b9b9a005c6e480011b8a17bc4d889cb09b62744717918b008107ee9f7801700ce074c210842f00aa37346e480010242086c23592b7089e07ec1278dc70916350c0da8da90b66277c4f0862113c9093e9f780031906151c84d899907161a147798dcd1b92000414293bb1c4a3be46e7421b82424fbc297801700ce074c210842f00aa37346e4851b0002000c22e8fbd1b8a07ec10d8dc7049e426c24080c72776016c8a489ee849f12140618e6d1f16150210dc0011262122c3f78d430fc606d42b085b31b5107ee4da89b90c4226da0e9cdc90002370c40184630a8e371c24489b3025f16b46e540679b9a005c6e480011906163c7358fcf110e10a41aa8d1b0d8e225c0aa8dc308da1c3c013914b12ee019c6d88277042e36fc6dd8699054e350c0da8da91fb23e9a033c5df149a14a202dc05b28ea27b202dc621025d005e093806700b6371c0fd8803002e074a0fdcdc307f2146c000852f250606ec6a1803f091a105c3f087e70fd21d9c4988fdd1b8a117c68541d382aa1ce400080031b9a34bc39d8d3f09f2010426681d19b9605862988dc482ab00044ee8dca80b7005c26580670a36200c24293810a8e0fd42928dc5000206dc02d4067802e000c291845b1b8a37340338e1f099613e42f7937b01631a446e28003018e1d641638dcf1bde131c0fd406788c2342c22d8dc50a36371c6e583fb000214c42b7805f1b5206d46a140639a32367202fcef51fb9005e093801680b736a42b78dca8083273c4e689d2807b14cc6e5401986c6372a00bcfcf09c600040018e6b110e1b1c6e58fd513b900060aa8da90032342c0b68d65035200f46df81551b520064685917503be00046e4805b09ce000c02088ef1b760b246e585ab02da359488a852f1d0a005c6a180cb00ba056c6418d9d23ba397c6e38d291d5101060008dc902aa36a402d8dcb09d616ac01e8dbf0032342c8ba816d1aca44542978e85002e350c065805d1b824d7c9b082cd0081016e641800302b605546d480011b92005c6a180191a1645d40ef816d1aca00f46df805b222a3a1438180fd0352367402f8dc126be4c943cd8ddf1b76456c7d78fcf1b9e42942618db080bf05546d480191a1605b46b2800302b645d40ef81a91b3a06dc88a8e850e0603f400b8d430066032c0008dc919060f0c1ad8f4b1d46371c6e58e210666370c25293a31ef617a47fb405b81961a4427481b70e921c7c1f686a111de360a01ec0191a1605b46b281551b5200046e48c83007a1a9435383dd1ea900f60aa8da90032342c8ba81df00023724001803d09d6139c49383dd02aa36a46e585ab0032342c8ba816d1aca44542978e85002e350c065805d1b824d7c9b082d3008302c49ff85471b3a397c6e3403d82aa36a400c8d0b22ea05b46b291151d0a1c0c07e81df002e350c06580011b92056c00183dd035237049af93251b3a377c493915b1b763f3c02d90a51b6100660008dc908c2370c01e8d650a3e00646c681551b5207d46e585ab0006117c2788dcd1b8a0fdc29889350fd61fbc3d487e300823ca42af8ed50c4a0cfc5b6403d800237240aa8da90032372c2db815b08c2370c02481a908be13ac0138d9d1b8a075449a803d0fd6502c90a879501ea50d4124805f032900660008dc902b6118400c8d650092117c0138dc5007a502c07e85411c6a186a01ec1551b5206a46ce8dc307ee018c00b8d43007e020443d9051041a44546e58d79126a03ec6a44019800237242308dc302aa36a4001811102c2147c6bc81df1e8a00642c98587035a367401e8dc71d46132c86288a1162900f600b8d43091a2c942b58dca803300046e4815b022205846bc8017038604149ca8db30f32019c287845f21e9005e0008dc902aa36a40da81b91aca00f400c8487093e12a42538dc71b860fe400b8d0b08be0d746e284bf11fa1f843f488d9232a10fa0a9c2b7050500660aa8da9036a3594127803d02aa36a40d58d9d010606d46b280f9000237240ad8003008e11849dc845f1b863d146e68dc50a3e018c1fb80191b7e253427c8153099e1a546e7403d82aa36a40da8d65037206ac0008dc9190616e47b48e23057605b46858047057209fa000c00102aa36a40da8d65049e000402381551b5206e401e8c83039a3fec1f48f87057107366e68da91b8a12e40318dbf0356367404181b9036a1a640e683e11b82074c1668372839b09fc6df80dd1aca367407c8c830576121c6e581d50435053e12c8dcb00bf15ac6e3403d800205546d4800302b600f40da8d6502c235e40d58d9d010611747a281df1b86147c6e682051c6a16a42278f59063e372c1638dbf097607542d6869912320dca01ec00102aa36a412781b51ac900764758284802f05546d481b502da3592000c01d000245d4685400182aa36a40e681e11b82372c0ee8d9d003a35e402f8001002e370c6a180d1010209dc6e68db108ba14cc6e2814f007a) (ReplayFast.packedGroup 6 0x371c00084d109a637146e785310d26363c2fe865d1f4a159433087090b420ff477285728077005c6e485ad1a1612ec00080051aca00d40388767101a137424391210ad200766858dc9000a3594000803500e21d743c4894b1af200643b3880d0b5a12ec23580bf1b9900660028d6503be078c0678da8802f00146b28d0b006a000400184cb002e006427c80710eba1fa43c48837129635e400e845b1b8a29bc6e68531016211140e381e71bde1de46e0863905a50076265800309f200146b280011b86147c49a8dc50a8e41fc00e8da9031a16bc4de401d8d22000c7ac82c70cee373c264866b0e4600746e04019800a359401a80010031005e0028d651a1600d400080170033121c24f810b1a85005e2d584cb000a359468580350002000c038875d0ec61fa43c488290fc6252c6bc80171b86147c49a85610ace37142978547080e50242b48dcd0ba6090c8438d9d021a4ffc3f89017259a07e46d440178b56342c70f8569000a359401a80010006373422d8dc514de14c45ca85a31b9e076c7b88dc0802b005c14280171a16029400a8057000a359405380f71af2002c07a8dc901a200ec000800302163f742458ec71b8e3a5410b8dcb1b7612ec00c8da9030a0f746e78dc103b6096a00bc015000a359405380f71af203e46ce80f5002e37246e6800104ee36fc34c81e300fe36cc0a893ef048627d200ac0051aca029c07b8d7901f236740f180f5014a02246d881150096005477382af1b7e0b7403f8db302a2447c03c4015822a00146b280a701f2367407b8d79002a02946e480d10076022c3b68eb308ba01fc6e28db30a5e3e9208ac1151a160004437411582fa342c0028d65014e03dc6bc80f91b3a078c00a8dc901a200ec044800100063b9c49380710eba1d7c3f4876b2156371c2688dc51b9614c47d240a7800a359401d8001014e342c08a8fdc814f029422e8dc9000a359401d80011b8a029c08b8787103a372c29885ad0ac1029e6e480a7014a10040e984870a3604bc6e68eaf03d21a646df8277235907a66e48dc5097203440028d65007600042708809100e1e143b58fc083a737246e284b901a200146b2803b011a1dcc40681b7825e1372053cdc901a200146b2803b0002371c245808d0eda1e1408b80a5000200146b2803b1b92371c245810b1a1603440468773101a12dc26e854b205a029a08ac11510dd02966e48dc3000200146b28d5d0eda1e14068851f1f5a00540f440179b9203440028d650076000400b8dc30a3e35740f4876d002a0e4a00bc0170d2237240028d65007600046e585ad0976425424d40178d22372406880051aca00ec6e280171b5206dc6e48dc509721a440008dcb0b5a42542708d0b100a0d8c0528d78836f37243488dc5097200146b2803b045e122c6e3848701a206da00bc0d1000216cc6cd8017101506de6e48dc5097214bc34880031b9a372c2d684e110123acc2228def09a639cc3ac943b26f505f66858db100024cdc6df4171800a45f400180510946100421d93551d3100662d8801882ab38dc8c38dca822b1d7c73e83ab022902960ef80a4828300147458d6481b300041718dbf01b207aa09fc0051aca03e426280010a6220ac2b48e1f1b8604f649a92c51f5904368ee93ff08b21b1c30a40bf800613843bd86931b7e05046e740a582ee01f2033c1df000a359428f800103fe055c05f89c504863732031c45f1b89010601c932e807b11846854019819600047ee8763002f372c3d28f92800b42040008017000a01046e1803d00ce121c24f8d43007e042c685845f02e637146bc8063011a00643b44063800a00040338487007a127c6a180411b8600fc0858d0b08be371400b81731af214d405280cd1f9a36a43f781a91c6e018a085cfdd01963fa2033c005007a132c00184f9002e019c6d481b71c5e042c22f817d0b5250ec729410b8996000c27c8c8322a5019e0208dc3002e001401e84cb000613e403384691c5e05cc2a0801700d9019e22f80671a1503a61a8899080db01fc2d4403d807a01b46a1403d802e00f40b980411a16370c6e38001125901b60208dc3002e00f40b98d0b036a36a4033ce111b95017e16380c6807b35e401e8d791b8e01046e180050002017c22f8dc512621fac3f7876b1c6e34646ce81a9035e36a46a1803f019a45e202fcd791b8e342c0208dc3007200044968d43036a06bc6d48d9d1d024cba020c005002e000402a846108b6342c6e280671af214d40208dc700be24c46a187ef1c6e06bc03140419a1637146bc8535008201b2033c00500aa005c033849900db100433a843a80cf005c00280671b52116c6e28dc708c2342c6e58531283e248a033c0fd00aa05c409f40059b96372400b80051af205cc685806700da36a2033c017000a35e40b980fd1b9216b40338dc300aa000464181b5035206dc0b88e8503be44546a18d9d092604d418e8ff7021a08e45ac89d708763d2c2b584a11b8d01b60e78f14800b372400081d90a660554685806d0f1203a409e8da9000a042a0aac533026e37242d680671b86000422e8dc50a8205544e5817d1b5101b6000806c81d300043c48edb03a501b606b8f7e80cf372400b8dcb00ce36a40368d7902e63844685406d81b612ec2d680e91b3a03ec03640e9835e03a46a1406780ce074e0d48d9c80cf372c6e480671af2)) (q (ReplayFast.packedGroup 6 0x427c06c40db8e7a16049ff86c100d5036639e8ed91ea63de2044c089141503461d58980819f0eac01380be819b10bc9fd40bf817e42044c4898d125e474205fc0cd132a02fc7bb898e819b0a244c780bf125e265205fc41b017e155c4c48223253102fe170898c816301bc20d40ad88463f82053d3990bd902961df83f0814737bc75540a19c1e0e72044c47b15b101f6344873480f3405c1c640719e661ab4021c6c70e85006e00d86490daa4d3c021913880cf0a441de83a08037010c546801b0a9a2a62031d1010835006e55b801b157a48ac55b8063155e019c0218a8d00362af42e4886b10761d5490c8a7e80372adc838801a80cf2adc121801a80c7010c89a404b89fe1092021c0430b22012c55b91ad1a5e109c11f90d302424284502405f8b22522a025d081155e012c2a88a988097088c00d4043a6722abc2a88fcf153101061c3847703fa164c04e81c1070e0c1422390f2807b1b7c8aa860280772304191401d812e0b0200cc03b0de60e243a2801d14521aa439c870d00321b148ed8b5a80772d84011803b08362d6a01dc01d26aa28a2011c01d1452524457783a7004e2a1a00ccb5d16c6246448e8b5f0cba187c00e8a2900322d8420d8a6310da4a7c93e82ef03b621c41658fc6803b009c978401996ba1d140138389060a2a1c0118229074e45ec57740158e7e46c2006c4d5099e118a005c6df0679001600a8ded1c01000e05b82e30c0100066e5800d1b86000c22d8dc90016371c000848b1a8600646d481ab1b3a005468580d70ad60072000c001002a342c0028d65006a000c0068dc308b6372406b80710ece20340058dc7096e06da006c0051aca00546858035000248140028d650a3e000400a8d0b0016371c1fc8035003236a43d48e7d082e12346a181ab001a3eb200ac00308ba00546e4800b1b8e00146b28dc300860fe4244851f082e1f843fa8d72802b117c001c0191b52002c6e380051aca00046e284bf00760744001801502ee11846e18f450a3e3f344dd87eb1b9a4fbc73e89c51f5a090c07a8f66802b342c0028d65006a07440058dc71b8a00047f84003800a359400c8da9002a350c0d58d9d01f206e46e481d10076077c6e2800b1b8e000464189310fd61e5400180a101ae03740ca8d0b1b7e05dc3d7814f1ff60fa4188927500fa373c15c870b1b9a195477c40038016371c0e88dc512621fcc3b380191b5200546a181b9035637240028d650002000c8498d0b0f5e00f4243809f060a073201ec0191b52002c6e381d11b8a24c400a8d430fd61fdc0d58d9d228e372a01dcdc51af24f646bc800b1b8e371449880051aca03dc00081550fdd00666e580191b9216c406d800b1b8e13040028d650076370c02183f90912137440487e511e500ee01e8dc50032372c6e485b1039e00146b2845d0076342a01ec0191b9637240e7800b1b8e00041fd85311f4a1fbc3d28fbe8033002c6e38087007a370c6e584c1039e006400b8d0b000a359428f83f90002117c2b78dc48033372c02f80191a16117c0b0401981460b1c0028d65007a370c021800b1b8e372c2608001008201c43ae80631b8a358c1b18d79009600646e68dbf017637ba031c0051aca000c266894b1af2031c00cc00b1b8e078c7db801880bf028c02f8d0b000a359401e8dc30086372c00080710ec61f8c2d7909880bf002c6e3803d1b860fe46e580051aca000422f8f2f1b89012e00182cd059e37047b88dce808338dc3b18140807b372c0e780051aca16bc01e803b806a4cbc7648f6e802f01740698e6f0081003607c8d9c8017003400b800b08ba370a005c017080e13440058d9d1b9607540028d6501f2018c6a180010826010c28f8fad1e8a1e043c387890f261f9c40e894b032a35e42b48485090e127c6e485ad0f42158420e85671b5214bc2cf841b00ce5024a208b62802f372c6e2853114de00340028d650016367407c80631a86000409e8dc302e2128c2308dc90b5a20ac2b48dcd1ce637bc30b89cf26ba2e0a006cdcb001636740318d4308de000c6418d0b002e029c06a80d31b9236fc6d484cb093e00ec6e281b9027e3f7ca42400b9b9601e46e480631a8611bc0028d65000216b405381ab1b52073c04480db03da1e8c3cf87a70f16205c406894b1af2078c082800b1b86128c741800d09a20384025400d80060294063400b81b616b400081cf03da1e9c40687a3102e1e143cf846f000a359400187f91d06002c006804b00be02ba053cd0b01ae005a03cc0790aee4dec0018ea300f2018c6a18dcb093e11bc0d591571b52073c04480a51a16034c00b40a5858e011c9dc802f05420a4c1068eff1b760a3440f80d8811316bc0028d6500020fd420084071b86371428f8531015901e60318d431b96127c26580051aca00048918547090a06ac6e18dc507ea3cbc6d4406380f236a40318dca80f311bc04480791b950226044845f002902266e280051aca000400a84611b86373428f80891af205dc6e58531126a1fac3f78e7d0fc645cc2b18d9d04864e52044cdc5000a35946e5894b1c7224d2031c46f00f2000406681cf0b5e00540f684610f46370c759893500c501e668580cb002d00ee24f845f1a1603540a98dbe802f371c0028d651a1600d402e8001002e37242d684bb00e242543ae87630fc6012c01d846c809720a43f484bb0b5a) (q (ReplayFast.packedGroup 6 0x22e401742b9804e29e215bc587076a29cc1f2412f825e0aae20d8f2504462ad4136412f804e106c150806f075604bc2ab8a0e8523164c32584ad09660264334428d985e309434b8c34820f4e5408342898e922ed482b81f306221d6429e413d827a045213bc0bf074e0332085d05108423f3c085827704622e5a141cefd058909fe01682778c9a176c14b82658c7e39a4321425b88ba4762108c62f0421096639f92b8830f061c8a0424f984e1c7a11cc1b91f75086e707839e842334040b78d76819f0e9c06741078746041c1d041fb8a262d3a0fcc1bd210e0d620f6c00d120d07ae20f832083d307f45e441d591d61cca0e9c02702c107460138114839f04440e680270076044c03881cf03a207542c8905b1732074c2c8905b037e36cc0f441d580e2164482d8295039a187c0df8db303aa2ef40f4cd8d237611841ac41d58b22416c14a861f171e154c0e641d1839a0444013803b0226073c03881cd03a208142c8905b1732074e2a98bc683a30a54038859120b6073430f8b8f040a154c5de41cf839a009c01d811300e204442c8905b0562073c4f586231715073e2aa81cc827304e431281cf15b904e60e889f102722e2a0e8c6210c4627c40e7c13913d501c603882df28ce106c3118b64839b016c4f789e9036f189414a419d86ee051a0cac0271515061e3438860821b0b241088ee882131d2408440cf925e03364d581cd135203343128186819b07344d4810d033a26b406680cf0cba269c2e981b70e02073c4ce81951342412c18e81a0832b073c4ce810d133e06740ca89ac839f04344cf854d135506562cf89ab032a21a4705819d135a398c1d681b7039a26a4067865d134e174c32d8813021a267c36e85050aa2036c0e981cf03a1074e2c486d70e0228b436841d1912e10c43c78d8c839f187421e8264836f26ac06681b6819f074406689a5039a26a44d5819d135a1b7485f81cf019d07464d58195033a26b44348e0b021a267c93f89a10aa2036c209854d092a26720e7c9ab039a26a40ca80cd134a06744d688691c1604344cf927f134221c43ad91fb05e208a41da40cd832a21a470581cd135204344cf819d135a03344d392c307a2036a066c10d1356033457541cd819e0c240868441135506de20d89a4819f033c4b9410d821a061e0c389a4832b06744d68edf1355043601389ab032a06744d680bf075625cc76f886b036e266c444899d0b221b5c4d5841b033a26b40ca8edf10e21d6c2da889501b626a426d877d249e196c08689a6836f02fc1d589731f9e0f6a0cec9ab030e018c4d241958c4218944d388f1135106361218708830f009c05f83ab26aa25ca0c2c3af254901962c880648307189434d417d840210e20bbc58106d1053e061814e82e30ddc433416180362b0202cc68300b1055639f877082a752946de41518bb20dc20a7c0c51e45052e1218ede827b0e9c06d4115827a2ac408a8aaf02824d5455580f9083504f608a8aaf0d520502093c6df237904564978ab1022a106c0a58aaa822b2ac43488141292204f4556944115664d545558127022904f612181410be61b7c09e414ba6aa05060a0892f156105060978aab05aa01bc32485cd1eee34bc3ba85d1014e108c79d807f1d9a04640c1413f884643da09ec0db0e1221a470588710eb62abc15088d111aa2ab48808ab323ee478c32e81db07622e048b3924e825f1c1c0974127824e27fc03783a901b5049e1218edf10d2382c38380b11326174c09f8a9f024e22e409e8a9524fe196c8948eff1cc104f636b850708223f9a093c70701d20c6c79d41159562090c46888d514fa0454557910115663b7c4358821016204bc09380db054204f45568223027e050454f411594fa1d243238993155a045420a90070031049e55888d111aa2abc058812f024e036c1508aad027a440455941279562090c54a86e10e1221a47058aaf0a9a00640589441025e036c5598127153e2a4c28283910e5105064078ab1003210549d680e91e7604441bb81fd030d04fe5588aaf024e03a40a58f3a802711f40098df10441049e32682a10162036c46888d50dae160c71d8ab3027a049c556413d84863b7c438875b0765049e32686d70b0638ec55982431dbe21ac41d85d30e02412c19485090dae347c2c1864d06ea0c1409390e10bca2b1c907412f956202c416a41278a12104c2924115a2122ac2086c4530dae3c9c085c507140d042632386d50b9a1ef481c836c820b0c1c15e871d1a1a437a070d34b0e3a3d3a06dc0db01c22c2c20d892f162103d620d80db804e0b5406d93551615036e07a837d1622090c08280db0ede4f54880865b162638341d68ed522b22c340f9867a820b03d40138a6d0456284c07cc375129903d607a8379162103d607a8b0f06ea03e4121910116261b74082813102420434084810b1c1a06a41d68c0307d5043682884211cd9042e1218edf10d2382c57d810924fe1822084c0270cba2c340668108820b03e42c8905b088103e62c883771252049c0fe8a2f037d03d643a80190f66268a070c02726aa0b5206dc02712bd036632e862324f902ce121803b00e20a54089805a80e3090ca334043840a4f3439e80711db23fbc39a82e301e2010a038d3cd00e213cc7b5407181b24404059873d018a02e40618205279a13947a984cf00e1036606d91bb033a) (ReplayFast.packedGroup 6 0x2a40414085810e013c009808112b2106c0a5910112d9020601380870102236c9aa88ba810302040278b4b28024d548d68085048634bc2058e1f08b63b4c1c193f9063902168588084810f013c0098087031a106c38486230706009c05e810102120e1c03f83ab116e40c44a285510aae24ac48f811d2401042602788990aaa156c49590eb123d0406009804f010e1c2431183830c921b542e9877502021bfc22981fa8203013c04380130e123ddc3118383031a009c20d80bd26aa04041d588ae8203021c009804f031a15542a8854d1122082400c40bd809e174c44688d70ba2040436a8f77014e04fc46288c91ffa15344664087809e1b8c36e8087017a009c88088e2817b009c4614087809e1b7c1c186dd0dc60e9c04388f725762392043c3a7009e1b7c1c1907d009e1b74880890c8103013c043841b0102042405e89588213013c0098109024e0e0a084c10902ef143c91f4109809e021c20d80bd125615542a888990412251205ec0bd004e1fec8d68235048a145c3ba81a5128502f602780870836009c05e88d7118a04068d6823f05dd02f60278087083604049aa91c6810f009c009804f0486052c88088e30e121b7c1c1907d074e2432042c013009e0c4420580bd23990206009804f010a052c3a381090102021a084c04f025e0dd4880894d117d021e880895a810b013c20d81090107420c20589451ec6157444c40818e921b543279038802721ac0098177030a020c01380810dae160c3fd9042810302140e9921f0c8e1d243fe90390d82020404383a720aa23e2043d055118d0206043808120f5074e058804e810b1d2416e87fb246d020e4358821009e020c043802720160214848841b05aa24e2080c3a7120902164108083010e02140e983a70201074e41088fb074e02120c2c04f0e0e25640588909074e074a0bbc02702ee0614084d3550211061646d8247117505de435935502ee1b544108083010e0614484890d0e92193c7ba80db0ae240e44804185804e0c220bbc02702ee0c2401388a9075623120bbc6570e7e009c4108083010e43745a38085074e23ec080d0351201021604180870201004e43588210ffa013c04180870026106c0bb82a123860214013873f030a14e419190dd168e0e9c0804185804e235c1d38539120902164358177009e106c4348e0b0ffa1f4c0438081030a23b44ad86e3010a241414c8237075a10b4096809d128a40f448742378e4e478c11b4085810602141ca42378cb6515c1c1418582ee21a47058027046e196c12988c311c6061412388c484a7013c20d8177054221ac8e187fd074e091c19142378b9a013c20d8177054221ac8e187d3046e009c04180851186238c73b8395118908de43587fd074e413c1914177809e106c0bb88b7238646b436a886b1042020c0438237116240d445682531156181c39f874b117e15c445a4253810e020c4358821206a22b43fe904709f622d211bc6d510d61ff411b88ab208e3f8c45a42378b9a1eb412982e92366430a0bbc3ab004e013c20d886b10421ff404180870102235c44686d5075223149a78141207a231c37b91b311c615c44674101919240d44674013809e02a400980f585c204ba009c0a9064201bc43580a9009e090c41087fd0106021c040864d00260e9c07a90dd021616d448688ff01b615d481e8901110e23e207ac3a7009e23ec080855701e904061d380870106208481a890126a21b0482a888911f1004e43580a91076040402788210106021c00988c9206a233c19393510d8205dc9bd8f792036156c11b43279192013c13bc5570229004e326886b107602a4080804f048621a470588710eb620843fe8083010e020486e810b0b6a238c46681150aea40f496188cf118e004c1c14237809e1c1c13b41a184460682080c04f0486020c04380810ea60dbc7e19171046e08a44aa85e30706171c0808da3035e3542080c7010db20404206802e8643177402780830102021405888a9074e229c3a9836f1f8645c41258d47035e367a054c0a906410c8e36a834d269e23e482380da8643009c46b83a700de2412171c02711c50b7e24f889a85bb24141d388d685ab40d448f42bd87160952027c92f009e0af416f802711c24d4435f82d505b73c2c126c64d0532093215ec2db009e3b6418282dc825b4d443619044809f24bc19188a30642242c02783c12559013e49782db010e020c02782bd125e24fc0968925206a209c442897105c60c8c451832112160c9c499817111ea1ba4392865b1cba0eb49e982dc864f0af4497812d0a962492190c92f074e0b6a171c04f057a24bc49f85950b2e24cc4b8928905c504b64978323114604b43fd8321009e0af44978323114604b4470893f0106021c2b883a71216209c44285971cb6402c499896b216a0eac8fb865b117a0e341c14323857a013c497893f0106021c0408085004e23843fd8559124a43744b885710b2e209440083a71216402c4b590470756245445e809d0532352a190d0dd12e10af6497894e809f0af4027431d810e02046ad8d4486130e9c177c3a9114d0af63a286d30579013e01388e105c611240d183ab117a0a648f988731a5a013c4b742e3804e0b5447042df804e238416ec3ab11790b6e01388e085ab0e9c48542d3a50e417215ec0270ff640e215dc6cb0a1a1424285827f23d6))))) (q (q (q (ReplayFast.packedGroup 6 0x47cc326934b0452020c16e8294815b09342e98f0a814f1b5405380ad0bd503ce12291ac810b0cac488402b80561dd2038c41b00871c1c5e780710c46155c5dd401780fa010c00b80850dfa1bec378802701e62a6a021c07d010a010c32486bd1ee5010e04280430de21bec00b86fd01e7153c07940438de21bec042804309fa1be414a80170dfa1b6c35e8acb171e0c642e486bb107204143aa89c7165d04165c7861f09ee2e62079c2090101005e07986f100fa005a079c3150109039e39f84b4810b1bc437d85a900fe1bf439f838703d10016a27873f000a0f6410080f2800b01f439c82950e7e02146b383050c9a40fc1e483cb1a3a039c0c386891dfe099c0029409212d0216042830f07ba1cfc079c73503e61a22042c739004e01f4428886480fb01f49aa807d0dee021403e86d5056e1cfc01391ad01e6440432485cd1c9a12ac88b82190e6e2c0a079d041010b021403e86f7235a192436282b71c9a276c2078b02810b01f439f86490daa1c7c3648b3f035a405203ec73f00fa0f2c50a830500fa030c05a80851fa902f60e0910b038901f6880841b017a01f417b40bd80fa4104042c6fb2202106c0428a4d004e440420d81fd070e4a2c500407d856e1cfc01380bd0c9a01f480383c9078203cc35e86c50e5a386c31e82491d46132c7bc802b0402024c08784b5242903ce03e83c1017a440439f814f020a12c407941058b261adc10082ee81e7440439f864d200e021401380bd00fa0f040a783c909b2106c15b8155018e0c1c3088921222617c408288710eb622041d3865b11821a6c00d40bd817a01f639f807d07e204947bc407d8e7e080403e40bd810a440420d873f017a08043269007030e0f3a05ec73f017a03cc05c806b0d12480a079c0f3012e027405e80b922020adc39f871d036606ec3448187034212d40ab93bd0e5d068613f81a0820b2bc42ad89a481e702f405c83c1056e19cc07981bd020a0c1438e82c50506014c0d0cb79005d041605e80b9056e0f0433985910b261c7439f8f5d127647a413c84670d12151c84b40f3856e0f043399101083606c4182871d004e0f0439f83f3058a061c25a827903f2526205ec2b70e7e3de47b583f3012603cc13c8104810b46ec88080bd0612081415b873f010a068418d8733029e3f5218dc0bd062b1cfc2c686bd00d50c261e5901c817b08142c6910108361cfc01380bd010e280205ed1010836009c05e83c1140102f6102858d0e7e02f476c42ef8e7e193482986890e610b4e20d8a00856f009c169910108360bbc18483151402080405a864d1ef2024c14182b6862b0c2439f8f6b1faa1cd4363937b0d110c262408315135d0bde0138a0084b3096434442efa35a091411a83e4846f0e1c869807f226503660c691cc807b1974390861f0b920d0c177803d10da036476a8a6310e2182c420875b1d9645a492784b901ba08da111c5971c8506361778223031a1b7c37082f7074e51040378afc85ef0634177802704461b7c3709441152d0bbe1218edf04460bbc84085ce85df009c0c682431dbe1b841118a9d075628f417782c313a90bbe11182431dbe06343708a9d075616d451e42238446440417b90810486063436f8edf0e0e2dc4a4f8435025e213c17742f785ee4204121818d0dbe3b7c6b3831b16e10bde84082431dbe1c1c35180271e760eac6b393e685df2efc0978a5085c7009c9794017804e4c9a009c013002d0b76009859c815f004c05742138026084a16ac01326e90aa600987b8853f004c3a8425380263c3a11dc0130e9908de00990ce843f004c425421d80260bda0fdc2671c0a087c8cf4129a8aa0a52031c12d00c604a40fd913b176507ee181812c83a7009c5224129860604a20d2c0332261052e55083a7160904a6880841b1752009c55283ab26aa290a031c12d0252018c0a541a1816e02e4622406380c614e49aa83a7160a359c20d414b825204b4031913b0a724e22094c12d00c644ec0968129027e0f048d6823521b634ba09fc3ab142104a609680271482440420d925880c744ec0138aa70252018c5504129a202009c55386f70296009c52f86e30e1221c43ad91ad14f604fc17882750d3e04a408a413f804e1cfc09f8115065e06162ae80be827f009c09f89fd004e081473c8a6a827f009c6b39355027d052e01386250c46052c5508aa323fa1be42e5414b804e188c3408aa2827f106c550412d825a24bc5db412d825a495409f9355175904fe20d83a700de2c22096c0271551049e09382a9055e324a093cc6f054e31c208ec1f1184d046e38983f08213077c7d741018fbe0cec7d840d1839a0a7c87881530c3e0a52067c027034103360668ddb0d3237ea066c6930d2a375a05ec21d0e6902a62eb8b8e810f0efc0cd80a5037e07046f590cd074102161e08735017639e2040c027017e033c04089ed004e02fc12380d0810302044fb8027017e0eac1d389810a720332040c027017e020432680d08103004c39085dd010227d401380bf113e0eac1d38981019a0a648f9934b0452020c14a823b075a04b42ce89e481070a648174081804e02fc0688027017e020436683a7019a0bf48224081861a1d2401380bf0ede403c9ea83a7019a0a6417e8f2c809f192c23c811b0c79004e0428013009e020420d80b102961f6c48683a705c502060428081009e) (ReplayFast.packedGroup 6 0x175a0aac0030daa1b4c36b8ca3184a147c0b689bf056202020a8c1510f8e3b1c03b902302ce310a0a8c0d505e504e605d80030e361b5438986d70e3211a46668bff195a00e406a81390a3a09ac64782cb20421d943e483871d26040209cc13902770e1c05d413988d207c42978bff02da1b4c36b87190db216a404080bf09e601f41d59343074e054457580831f2103b60018c2506860d4c0768c2281b31b5436b8401093210ea05dc0d900061b5438c86d917e232cc09c8215197a4fc422d8cb5017617cc2fa8d37197e04eca3f8639058104ee1508bf10006327c06a86bf0e3232dc32182b5182200cc3db854f10dd02ee659845b196a000c64f80d50e361b5438986d70e321b6405d9493080232dc1ef9419049e1fcc90a876702b601da05dc003193e035465984990176436465b413980060a12076c2cb1cfe408206cc0c900061c6c36a87130dae1c6436c8c9f17e232fc1678039050a32f410a8695204635843ae82a10fd247244c294971822093c65a82a7099a3254172851f02da28644e140c980061c4c8cc40bb9966129c6084043807200dc6394025808e0b7a009c3cf1d9d000e06c80bb000609ec012801301922f9c0218db301d9010e001827b019202ec5f380d9004a004ca18804301db05945f240c981b202ec001802500260324076804302ce30da076c71b183e06fc0af8db3186d032606c80bb000605bc01240438e361b5c36c8db30b4d009613d8013004a05546348bff033216ac01b8f31203231340e48db318a1009636980810db202fc36a82b1060a497a001c0bb01b2316c00181c7004a2fc4069894117e2316c38d87130dae1c6436c804302d2078c2d3824e804b32f400986bf0d7a09c40008025196a17e430c86d30dae2d32012c71b0e261b4c36b845f0709000e36980d9197a02ec009800301920094138800102720a54076831e8273004c06c80bb197a000c06480250daa1afc38987190486055c6ea8c3f1ea205ec09c40c981b21b5438986d3039a0c041898432800702ec36980d918b632f4009800317e2009406980811e0a090c3b181570f4a07bc61f400380061afc35e8271260a3d42012cc5b0e361c4c38c8bf1008605a4012824e81770f8c06480ba81db17e42fb8cb509aa32fa064c0130e361af436187130d82030c0f081df03ba07541b38cbb0af607d406440bb8d7e1c646ea86d30db203641f18cbd01da004c38d86d50d7a1c4c36b80c702f6403405d8159039e073465d8cb9049e06d40d49115242a30446278c3f01f604e409d8cb708f23a745999009091e32ca0ccc6d30dae16a20c9c0af0eb903165ff8855183502ee06180b9018a1afc38c80bb034105ee06180b90325056635f86bd0d861b042408b8881b301fc0098713070e056418f81f707de0f1410480d882b30bfc38d80c302b222748344159870e32f4182831100fe056c00986bf0da61c640ac9101028e01bc12181ad052a32d42fc8b7f000105660618cbd061e0c1417f831100261c6c36a86bd0e261b040bd81ad02b202ec751872f033106b638d86d50d7a1b04a0491a3033315e43028cba82b32fc465c91630eba030c65a8467033200a40ac8c3f06c632ea0ccc6d50db24fc4128417b8186004c38d86bf0d7a1b042f984510c32494c13480bb0d1619b42bc80c917fa335463d8ce3074a337206cc387061e056c009871b0d7a1c4c360831f1faa071c0fb83ef03ca15ec0648c6704822ff2064c6d50da60662021c043187d004e009845301b20c3c1378013019205ec79a871b0d7a1c4c36081f3010e38b41f7417b8d7a1c6480640d980261afc95740c98d7a1c4c3f640038d7e1af4062800280971b5436b90af025e4f92009c3110daa1b4c36c8013009600ec182807187563a6a025c0130e361b5438986d30dae1c6436c8cbd07ae0f8c6638c69060a0dd40aa826f04f60e1c0448c8f17fe02041a28169189a178428e404397e2058c62d40138026010c0d683110026010c36b807d05e21b5435f87190d822f445b28bcd01b221c43ad80711772012c34f8ba720aa2ce2038c6bf0e323754a3940438d7e1c646ea94730daa0c44121841b1a6e155c5dc40138d7e01f418887191baa458436a86d30362004c12182331c0a01c431e8c8909a2010c64880010cce199413a827b18da2fac01b817b05aa094c64580c901a63a8ca3b8c5482f7071c18f4043862217dc021817a80e31b5418886d700fa090c35f87191baa1c6c389868f0186443c038417b8db21b544608cbf19ce09d413d8c7f18020eac0bd40438d7e1b5c03e83110e32375436a80f1067218f4751932128f2010a009c1b10d7e01f418887191baa458436a81bd0c7233ac0f48c8f05b217fc66b81f901e23a8c666845f20ca071c5ff8c690026197c3328bd483f3339403e863919d60b6436a86df197a1c2443481f9043205542fd86d50dae1b6410782490cba2adc5b3924704f614042818bff01ae08ea124c6d50dae1b6455d8b6b04f6491c5ff85010a06035c01b829e84332b6c32e8ad683f333941a18cbd02aa09ec8b58bff1d1a00dc3ae94da83d309bc65e41bd80fa0c4435f87190d7a1b044898f110c7906c631081ad89ae106a0d0cea30c79055663e82751979053e1498dd51ec904961d6818f1db9043e0498097132e0c941e688731e16067c1c540cfa48a033a082c2a10532)) (q (ReplayFast.packedGroup 6 0x1c6c36a87130da61b5c2f9845304c218a4009889d28b6175a02ac0bb00060a0405d80510086035402280730eca20bc23486d50d7e1c4c36986d70e3201542f9919108a6023c34a8c7f199e177c31480130bae13ac31e854703fe0572047c5f30c56189c131841a80ab02ec028804301aa011403987650f923afc02280710da61b5402880bb00061b5c3608055011e0b9470290bb01a23a84225408f8da61b545e980030d7e1b5c38c86d9057e2964994812718e62d0c24f864280e31afc38c807d04860d1c7784055808a02ec00186d30daa1b6401d805108d21c6403b805518fe0bb419c805b00fa0afc03840778c3e06da02ac0450da61b5436c803b074e015202dcd370da61b5400186d705ca381412190bb01a20564a39854f171d015602280bb00061b4c36a828700a2010c06a80730eba1eec23484cd0d861b5c086805505ca3814121834f21760d4c58c80d102b20e7c279816702de400c61b4055803e3272028c45b000605ac028808f1eae015406380d318b205ec655405580061c6405d80d91da60afc022845b01ca1b5436b808f1eba3d5c028816b00aa04ec35f86bd0da6035403b80372042016c3b187a502be335466c892318c23d64084816d09ce184c068416d800605e4143415f836a31844918cd480ef035422d813b0dae1b6463a805b006a30849d181b502b6314c03b87630f4a248c63d40d9811e3d5c028816b0176011422d80550276032c06380d918ea3024019805a81b3032c7ab813b006e40843af876b00b63d7c60a405b80061b543698d250f6e17cc69b82670a9e42ec02d40c78176015409d8003194a31c401b87b7205614d42f98c3d16a6099a047c05102d602ec022845b00061b5436986d7090e13ac25380cb011e329463880370f6e40ac2978f030c3e004a047c0cb011e31d460480330f6e14c463d408f806e40843ae875f0fea1dac0478c15097e0fec239405182d602ec0018051090e12642538c77194e057c60b405182d602ec022845b00aa04ec00186d50dae0364072947f00a2334463b8ca7087600dc81083f50eba1d8c3f487a52112338426784f9018e16ac10181c71ede318a06cc16b0176015409d80cb0006036463b8ca7182e3e5c7778f5e81b31c6c36a86d7080203620b5c05502761c6c36a86d702d62fe4200947f0932036606c9009070236040e2413b85da04ea0b5c16b02da1c6c389819101ca13e410185be832305ac7ab845b17ee02ec5f4800317de015436986d70e320b145f082af1ebe1db47599419126217cc297826721764cfa0b5c45b17ee0fec25f80bb17d2000c5f78487094e2f8404787690fea11ca0a8cbe90bbe2fd2093c003024e303c60482a31819007e17680450176000c36a86bf0d7a1c4c369871906720a1c03e8733069e381413382bf0c86007c74d82df024e303c0a88c0882771afc38c82e50c7d015605d80ec808b1afc38c816b17fe04ec05d804500a90316077895280ab000c6568c7d01aa00dc039875d0ebe1e24746876b2912323c0cc82eb18fa000c656805501ca3d7c60d40559fe6254c6838ce9189a084476d8c50808b02ec02a845b00862ffc0018cad01aa01cc3af87570eba1eec2f9813b18fa000c65683650502381443c8c9b041a0a8c022405597fe02ec001871b0e261c646568c7d08d2335c06a8037018a14bc0f887b70a3a337c02a80d8818b02ec2f9813b08d231f40018cad0e320d941408e0510f20bac15f8c9b00523d5c7c28ed3054644fc24381e1042203120b6c6bf0e3205ae26584cf0c7904ee05d8c7d17fe04ec66b8037000632b466380d5059a33a40ed819080eb000c039932f00ea032c62c816d036a309209dc16b01762ffc666845318fa00dc0018cad01aa01cc3af876b198e1c6c3898719034204ec28e816d20223d7c3c18c69183606ac628413b82764454674853318990686001871b0e261c640f8851d034206d41f841a198fa000c65686d50dae1c641628c1b055e023c51c8a2482d702ec38986bd0e6633a466381db17fe31f401b8003195a0b3406a819119ae116c0b581ed03333d6c64d4191898a094a0bdc00301aa032c65281b50a6207c4612416b80062ffc6568c7d198e33a467580d5006e0b340ed84c904a5057e277808e82a32f847ad8c0c8197000c06a80cb181d03b60018280808b08b4086404380862fd40228be8817702ec076826b0d7a1afc02b845b0c320544369829502ae1b6436a80d90e321bbc32184cf12260a6415a805701b21c6c35f86bd0d861b040af819105162e240b581e5204a3eaa0b5c71b0179057e35e87130e65055e644949482a302ec076826b0d7a1afc02b845b0c32036403e86bf0e32298431e413b8006046a076c13b01d904e661685f9184503b609c80bb0da61b5c234815901da2fd40a88be303e205ac8ca820517cd05460018bef0daa1b5c13587df02022fac07e82a105962f940b28be7036a3a9c5f040ed82b2000c36a86d702ce03b413587df020203f41508c3d18760b2c0a840ed82b205bc0b681670e361b5435e87130da61b5c3608c2b183a307c01c826b07b2077c611815702be112c6d98de50af603b43998c310c3e2df20afc1df02ae1b5436186d30dae1b6422980d1007634dc14a84eb0bee2cec61a83a7082a04241ce8b1882af090c990845302ad056636a86d30dae073404084530562) (ReplayFast.packedGroup 6 0x521c19b86ed0f9a1f441a48f0918a6307c62f921502021ad4a4940338006206c6458c55070e00c40398767101a3a0c64640318daa1b5c36c8031006a00e401980371846321c6058c6d026a06bc08090251eb900fe001801f0076206c01080090daa1b4c36c803f06ea0f640a680530542014464282cd05f21f1c7638d3500e600d402640518daa1b6416582f90f8e3b1c7658f971a6a01cc003803500a230846148a71068a3db460e40538006206c02e82fb0f8e1f0c7638ecb1a6a01cc0038035009a0b2c0288c2f1852084c61840519d0a06d460281971825013660581b51845010e0198f2a807f000c00f803b10360084004827d00020b2c01f815b1f7100fe36986d902c21c6c3898719007e093c01a83ab226100fe36a86d70db2014c09a8a71036a0a840d28c10807701345f1804300762fd4010800917d60b2c030801f17f62ff425d82a917ce06d45f0848f007e08ba026c03b17ea007c28f8bfb0dae2ff479f85ad0031010e010801f00862fea01dc01f17f6008401d80438d322ffa01dc0210076015c0218be1009a00245f582cb003e2fec06e86d50dae0bd43e2876b00a208c402a848709163d747fa8bf880ab000c38c8043003e2fec01080dd00762f8402b804d00122fac16582f50f8a1dac3e5880d00a20b0467f8f01096e300431c8bf880a31b6436a86d727ee121c048404d8daa0a84153824b17d9010e5ff8043003e2feca3f8bf9096e00ec010800917d60b2c06e86d50dae1a6467f82f5090e1f1ca498eb307fe2fdc2fc9418808700ec02b80210daa0a8412582a517d900ee00480ec8043007c0018ca917de206c01087630f4a0024640803b0086327c02686d70da6020400186d50d7e32b40e682b1255e175a026c00302ea05fc61e8f1d18b1010e001801f19522fbc0048c811036010c0018387193d010e01d86d30102000c612803500421d7c73e875d00ba010c61e80f7022e01162a681f08087000c61280431b6614bc0f840438006327c0219430807700843af876b0eba01740018c9f007630940b48c5900870f6465082d7042632aa01dc15b00061b5436b86d9242a00ec60780331aba02346518487201100ee0ad86d70db2000c96981b501fa31640b18c3c8043000c36a86d70db2095c6518f971a6a01cc7828c71181e00d40ad8c25193e040490a809d20110026004801f000600ec654804500860084151804d19310086001801f0042206c00486d50da600ec672804500863e5c3b287c904d632a436b87190db2016c16282bf1c0a0d941bd80b3198630bc75281b518c9011600f8cb900770084004804500aa014401d804d86ea381201dc127011600ec1c386d50da61b5c36c81cd039e30840da804d026a314c07e8163187100ee03886d90daa1b4c01d86d704562f4c34c808f06f60d4c05980750399023e00180710da61b5436c803b04562f4c34c8693195e0bb41338029070e000c36a86d30dae1b640e792d31849022e0018cad18fa0a8c64d405180aa0114001801f0042206c004871906ea381415f805b195a31f40288c9a80eb000c6128c3d036a058c62c405b8daa1b4c0388e9a80ab0114001828680a33e5c16487650f92237a022c0210012007c001826b008a327c1358cbd00e2097c10a800310361a640288d6705421afc38c9161056a30448a88d3480a31b4c36a8bd30e361b5c38c86d927e2472465984b31685011613582150012000c3898b84804300841358bf0804300245ff80710da61b540018bef003e2fec34c8bd312ce1b6401d80dd0e320a1c5f48151265208ac16282bf28fe38145fc836506a612dc5f98be5059a075c10e400980122ffc001801f00a2008400485f30e32339402d8ceb0c1e335c2338cbd04d60112028c0210012007c02880550c1e3394675805b80b631f41358cbc80b700dc34b82cf055a358202ac01f00a2097401080090be61b5436c8cd724a6119c9f88c7d006e40843ae87e92832337c31c819880a300245ff4045858a31f4a3f80372042337c7a48eac804300240018cac80130084001800904d6327a010c021000600245f7801f195217cc63894e30eca098c41780508043000c0048bef003e32a406b85f30d2632bc3078ca508ce00841358c7129c600dc3af902b0ed6329ca3f8c0f0c72049c04540218006327c004c5f3003e008400486950d32339c307801f19a6119c001881b008600dc7cb902b0ebe336c3b5947f1ebe3062004c0210be6007c1318045059e015413580510006206c2f9884310921fa43b380731f2e00240218c7f10be183c63a4055808a0b3c2f98021003e098c65c8055197e210c424860f0fd21d9c65a94db0012217a022c5f30042007c131804480ab17cc02840458006206c02280518c56106c3134045908e3c4a021cc7904d632e2010c01f17f61a6400f871b0e261b4c36b92b70b763c0a00fc0030daa1b4c36b80bb008a0144234802117de0544140801f2322114c6008695227a2f4a00fc0bb00060114028802117de054414086d50da601c45e98695003e3002010c04500a211a405d804300061b5436986d700aa31c465185df00ea1d9441782870502023c0388bd30042016c1c380d080b71b4c038829500061b5433c8233171a19746574021800631c42ef84cd0daa1b4c36b8719281211640098ca7004213ac2799145181e016ca50408f88d2))) (q (q (ReplayFast.packedGroup 6 0x5114009800d000e01fc0f8852f0daa1b4c01881ce802700340078009000e000c36a86bf0d7a1c4c36987190d66004c30c807f039d004e1398006801f0034009800708be117400f80030e261c6435986d30dae147c0078b7318e21a6463c401f83e214bc00187130e321acc00980070da61b5c6518cc90d3201b45a491ce801f1b5436986d70a3e177c5b4400d800e000c38d86d30dae1c6436c8033001a0b14007856d003e16a499f81f5024e3ebc79f401f800e1b6436b940b0052485402486bd1781003e38c8003001a0b1401980130012001c38d86d50d7e1c4c36986d70a3a003c9f3933f04e63e249578e9a801b1b4c00980330102002400380030e361b5435f86d70e3209cc00f800d004200dc01c8c21184a177c5b481530a9e3e240548bd322224abc34c81ed122630bc15f80248073001c023871b0d7a1c4c36986d70db248540da940b00522f042df85a8806f001c38d87130dae1c6428e81b502e631a40b28c4c803f001c38d86bd0e261b4c36b87190db2118400f851d036a502c0b9825b0709008600386d7185606d40b98c5f02ca310a00fc007001209cc00980030e361b5435f86bd0e261b4c36b871908c21174359861901a20a542e281b50271003e0018c21184a0abc0074013800e00240098181003e008436b807d0e361c4c2dd82d080431b5c03e80070d7a1b0422f853f1235007e00480070026060432d801f1dbe21c43ad80210012001c00982790302000c35e86d30dae1c6436085a9009651dc29f82c5057e135417488e68043001c36a86bd0da61b5c3608f3f09b213c422f853f0896060c2eb401f800e1c6c36a86bd0dae1b0415890af0bae39ec8364013a796004c36b80070d7a1b4c3608033003e05cc2a1806c802704449e580370042004a01bc0070daa1af436b86c108be14fc01a824308360f3a01acce919ae14c40f840218dae147c8ea8018803f1c6c36a87130dae1c6485782b10a39004e36b91d50032004c0228c2a80271b5c00386bd0da61b0422e853f00d90026004800700fe32f400380030daa1af436986d70db21b042d4852f023a502c07e85451dc2117c4c580d08013032479f4007800e002436086bd002614fc01883870041004e0108009000e004c36086bd0a860e1c0184013800e000c38c871300121aac22d84f500261a447b8801f1956332c66280d5059a1d84811401f800e1a44004801309ea000c38c87130d5600d422d84e90d7a1ccc00f8cc11942317406a902303be1d9441887c9058e0be200fc0070d220024009802109ea13c400187190e261aac01a8037000e000c38c871300121aac27884f50042004c34886c30da61b5c00f8c69195a05e408486a32236326c1a084431c7a323a00fc0130072001c00187190e260024355845b09da13c427a80210d861b4c36b801f18b205e408484430d46055488d8c9319020d040da80cb1f31007e01c81db026e1a4406a82cd2046094c3b284c1105e19c401d8179003e318c0f8852f281100ee36a86d30dae1a8c878859b166e18b201bc45b00061b0c36986d71946317c0bc810908861a8c88d8c97190e0d0471e403588b6000c0698e11194605bc7b88f05198250543b240218012001c01080030d7e1c4c1f68f3d03ce03bc27480c512f1008635e86c10a8632ec61f80130012001c35f871302ce13a4018818b031213d40da8c111fba1d743c48edb189e403c801401380121af43608bfd00422f942a1853303e22f8c00380310daa1b4c36b84f100262fc40bf8be70b5e2e1c1bd841a80430024010800317de001c36986d70e321b64018852f03e22f8c07e92d3214a2f841628be9055e13c49f340318da61b5c27885a880432fc45fe80090e361c4c36b817902ea2f9c2df8be30b5e07c400c85310a3e2fdc22d8bf4803f007c0bf8175186d007e60f81791839002600380031315001e0038387007d001e0038003003e00ec40d80210012010c018803500e61d943e486d9006e1a646348c8f02d20b2c48b80be806f1c6c36a86bf0e261b4c36b8ce5039e4abc1c24031808600fc0038003003e00ec40d80210dae1b64018803718ca30bc85280fd1892072c0b18240806f1c6c36a87130dae1c6436c869918d214748528101274a03f415a8c4d1936058c0758ce88063010c01f80070006007c01d881b0042002436b86d9006e31540188c6d184601cc3af876b1ebe302c96980fd1efa30ea01bc2cb006e1a5c001881b0e2601341f88c5300ba1c6c57c8c3918f6064c784404d85960174001871b1f2e3d043ae87630eca1e943e4811b15f20bcc151804d03de31ac6038c570c72318c63390d1183e06bc6ba404d986e02bc625403780061c6c6328c79006e046c57c8f7d1891010e01f803b0042002400f804d191601446178043036a31e47a08c1880a3014400f804d0daa1b4c0e78ce480a3002435f86d30dae4abc10285a88087000c40d86d50dae04040da82a100863062026c021000e1a6401f8003003e00ec40d80090e361c4c38c8c8f009a1d7469a8073183600d40da851c809b0b2c02e8ce90976084c772821f198e31440ec919d189900fe0018009050900ce0018713065d001e01f800700063cf2003c03f0da61b640b08003003e00ec40d802100121b5438986d700660b2c1ba838707e20be40a683ad0f8e0c647638ecb1f2e01cc00380350072) (ReplayFast.packedGroup 6 0x36a00cc1fd089a0e2c16d40078026006c03e801f074e0c141c3801916d62bc498b81fd16ce0fac1d68007015a2d9200cd355002701440358f43003201a402391ad048a08d40138a0f070e3b342248012803301a40358051003215744ba406b8756006a034c0470aae46b4122823500a2006c3838d2f08460eac9c693e71d9a3d0a028c3d1008f006c00f8a2b2102007c00d83ab0aae2922015c07f2479006e03483d1004e01f4548806926aa009c0358a0f00d2009c023806b003601b432485cd01e6045401588d312de0eb40038551032a2a0c028904880571924015406d87a201a2035c06907a2009c13b4069804e007c21b908104ed011e8418027262e3cea01ec64d0bb63bfc14b814f015500de325879d10b6234a012c5d300e2011a011c5d3016e0304149897e803f0aac20d801f004602c4034864d0aae012c06d4023803e009c1c7806900c2155c09e401f804600dc03a8b2b003e2b941d382b8803f01f4596803d165201a44cb801f0719008e011832500d2063443588211076090c439802500d6063c0368229001211bc8db85e280470634438875b048601d40138af500d20184011877d0d3e0b3c32d84db011621ac3fe82a10c9a407c237903d1d4e1242045c02715e601d4013807d15ea00f49b3407581f201a2023c09b008d01c614b8796806f106c0c6886b1076090c03485dd060a027439582290bca02c42098585006d01a620d806906ea0a22034c06900e2009c058941680e715e4004407180e6106c1ba802700d21c1c17080b1011601d41d380db142e136c0388a0c811701f4034841b007a0e9c50e407588360634438875b04861a6c32d8069016201cc4bd93e3083501ce20d802700fa01a40c688710eb6090c3838a09007a280c039869b0cb64f8a039c02705c205041ba84db13f201c6007814720e216a2034c0f5083500c62c8800f057609fc510402d8b22003c895887b005a176c0184067a0b20022032c06700ea009c55c807100d20194040808b0216054a032c02700e600240458e5b16d213fc0fe806517ae05c456c86e9177a3ce40468063089a2f4c0a182990c9a47cc0068a730e4a0af443f846f23e9023655c87170962495a045c069004e2ae45c7806f15b20c6403a80610012193414c806517ae1b9c5de808b0cb61904237904f0b8e1ac2045c5051b1242d443f818f1042481c293406580d21cfc465802700ca2ae203ac069004e2ae403591a080af1d2402b4073804e2ae4038c06124ad019e0338b1880db252412a4067874e019a035c1a30b0e0a641d080e11d2e383a034ca53004e4bf202bc65300ad019e0138ab880cb0e9c03e8b18807719642c5803a8007000c035406380062252030c00326a1017600183b880b7000c8004057800640e202ac0031ee5014e001926880a3000c8f8404d80063e72025c003269d0126001888a808f000c78f404580063f5a021c003282100fe0018d7a8077000c81b403980063fea01ac0030e3d00ce00186d0801f24bc2c784290a5a0d5401a81330852003c019864b00720b4c21480350c9600e4099800f10c900e6016858f013a17548f44035885200d43258038806b04c4090800f013a0f1a007c0350852192c0a28d6d001e163c214852b0d9e192c0a2879d01324b7427181c320060a6c0504035806a019201cc131024219a48bb4035826210a43258145005a003e0078e0f11a500ce013842925023f3c1364031842e0992004c92f00110096087878c803f0eb435c4009804e0094018814b0062007c20d837500121d2c8738eb90416089c18f86ad09ca46ea004c01f006200940138033027e0022019c01f004e00d408a855700662a1201bc305004e033c1ed809d03fa0d5c8bf4035803e00c41d380db0aae2bb4019c10b156a2722018c003006200d41828025004e007c03e812d016201bc9a8829923e62b3c5508ba7173e43cc1148b31006e3b7c43588710f9e1d6c19b803310ee2ea2019c02700662a8201bc0b1174e0a64326862317521d24355876f05fa115201ac025004e007c0588a4080674c5c18589d902262d5a018d029003e41f420d8025004e2902012c027004a007c1e881151eee155c5424025803e4d541d583d1147e3ddc2ab8a26802719240fe8e710eea004c2268069056608e2010c22923e5007e00181d3003e4d445d2401f804e2a9c1d38b070006018c0e9801f175624f40828bb3061a1d247f58eed036606e43b78067014a2e8a00fc02703a6091c71f40138b9a19247e28265080234ba007c4e30cf9003632d865d025100264fe812f1541001e3118b5480071b0438c86d70da61c4c35e871b000e002403f800f08be494c0068007001e002422f925300061c6438986ab00fe1b4c36b844b169a055c1398cbf193e1a5465e400f8d7a1b5c003800f02e61b042a186d7000e01fc3698012801f001c03f86d30dae003c29780139e7e16a2007c007001e0024001871b0e261c640f8811d186a30ac146827904e63084611912d0a39003e003800908ba494c38d86bd0e261b4c36b87190d8201fc007800d8a5e15140f88173186a30b428e93210019003e003807f0012117492980030e321c4c35584610da61b5c2258b4d02ae09cc0668cbc801b17d414a4009800e002413c800d000e1b4c36b81f10a5e003c22f8f3f00d9003e0068035001e002400386bf0d7a)) (q (ReplayFast.packedGroup 6 0xa3c1d6868c8023009c00b8009008e029408a80190022165c0b085930002063c0cd90d7104e22148fb80cb02fa0a3a00bc0bd002d004600580270032058408a80a909b60294004804701d2474403f838703fa00ac899812307161dd4003822301964abc12e80108033009c08a80a5262e4742008c5d3004e045405280e923a2488c37f845321ca01fc72c8683014e43549fb8286801b03ac2f98077001a00b4064400d81d61a7442c8857101e382c9d6872700d500060049233001600640428001017200340df87d521f601641338011073e013400e87b50042009476640219f1a008436280f70a8100863da80590196030c0199103089e028a00ec05900121c1400e8121089a16a200ec38b005e0174201804e8023002400e400d801200d400680c3246600640428017071e0f840fe803907ce0e7c5ed86cf0d921b3407b863d0d06099c2a480711b0a37646f08da51d8a03ec1668ef6801b02e4005847908fe132c26890fb07c2234c1c087af08c900060058019002e00340e087d5000234c4008809501be3e8c203840108c900460428011013e086c19682908003006400681bf0faa07049198085002e008405a80e501c6037c01d804d00021e3c3da810301ba100c20484668003002400c945d072e1f540df8085002e00fc07e844d01022584038805b01963ed40328b1f000217dc564403f80ba0e2c489863d0c1a0a1201dc019001a07043ea8021010a46ac1cf832d007621ec96a403b873e06fc05a81c101c60fac8098e268043002c004809f04360076367802512dd005e00c8017018a035a00cc29b07460e843669228802f021c00a8085001a1f5400c400d83e62112004c30300aa4aec00680bd010e0214004801501ae0334062940900320e043ea87af023d005604b80c101a9003686e80170782005400683d304b10036005822505e2001486e8017002a196c00e800d257601bc18b90150196001c2e480770d3a216441d886323961bb4044401d860603b2006c4ff0019006600c802e801b033c04d400b8a72018400580bd0532149c1d080c50499002e005829910e60e8436682da801700740c7819f007e002c04683050c9a0a648f989491dda4d2c0068e511e16190c16d81ab216a101c05083eb016245941c3803a801701bc00e85970336063c3268299004212749e9846f0cb615c441388850e4a002c065934b00f100864a482da803b008400e8299015a0e82010c01d03360a642e980791e16024c7bc8f64803b00fc1238007008a01f4065806d01160404119801d10b220ec01091ca803b0a6402b864d0d361a7c32d82f1003a223a022c2990c9a02742c990f3008a10b2080c08b09b601b206bc0bd010e035a07ccbb5013d03de06180b90ffd03d61d380ae81e70eac04d40ef804e031a076c02701d7020c0b040e18756023a05dc3ab0121020e1d5809880e302ec036859500e10026041800881bb15a428c40d98ad2069a004c57b0011035e2be800881ab15fc00440cd88fa0022062c481001103062418008817b068c00440978a2a0022043c5870011020e287800880cb0bac0fd403d83e6021a01dce29020d00c603180cc805b197442e40258bb207aa011c08326aa001c02380230012018408a8597004a02a413f864d0d2200c4237803b1f5600b48b69201012e474443d80a4805b001c00481150b2e136c72180cb022a00b405280e927d6474201dc0230012011c0328061022a4d540038597004a02a426d8e430196193480f86831cce405c0498201017a1c5c1dd83d5066900c60548115001200c408580a5018a3fe48268852806300c4074402580ca008c348809d0076045400780a50ab20204074837f029207f453b9025023234ac963854108a600f2011c0c10152035423e802305ce00943679359095d035606080a9008e4d5400380cb08fa170c7d082208183121c0608061022a0354052854b02ee02ba021c0431ca103560858947015e034e2a98080818302a49aa8007008e032c030811509b6390c48185990826031482880ae816f136c054406580ca020e01f816080cb193414c82a1016e091c0038061269614e48f981150106011c11482dd0195018e01f80c680af0cb433f403f804e0194040803f21060a64185813d0ab202941d38050807f034c031830d0e92194c7b28f8f00ae03040618239007e06ec50a8ff3070e09e41ac808080af034c03186530eb225e48f786410bb2015c2c984e90909034e18687490ca6517a032c3871299001e0038064801b001c00640d1800e3baa067c00705c502060038080819b001c40a4089800e0222065c007052903260038986818f001c43240c5800e20fa05fc0070cdd02ee0039270816f001c46e40b3800e2c02058c007170d02be0038a9a8157001c51140a9800e2a02052c007151d026e0038a308133001c52c4091800e293a047c00714b502360038bc68117001c5ef407d800e2d1203ac007164501c60038b9c80db001c5e5406b800e2dd2034c00715d101460038af6808f001c561401f800e282a00dc007147500668ab80088027142400440078026001c00c810b00c2007c55a8a4c803342040038ab5004e00640c28019003e0eac2ae897c8033007c013910480273ddc003c01326aa007c00390af00c2004a003c01b074e001c0098305070e07f41f58fbb2062480411e80190aae) (q (ReplayFast.packedGroup 5 0x3e1988019018d003606d84db00d1001600280270002018a002c02702c200640184003800a0e3c01380c70e7e12c404080030aa6005a001c005004e006c0078027000a03d400283a7002e009c001873f0b560c0c054800d014a218432d864d030e511c18380cb08ae08fc00340038b221cfc002838f004e000c063401b871e00c200bc027001e00540308114802b0e9c002400f801e001600080ef0a720184326800521ba014406d80e70ab20202009c0270045004602f80271caa042c004c009018d003e1c780ee800300243248000801b005c08a4001809600340088000801b3ddc004c001075642040e8800d0012003c009800b00de154c00a4017816e058200ac6f50101004e0069081004e03a2007d081001d0036840800d001f003c00b400d801a0d2c00083ab210200348058027000e0454054816109b64a24023890321d6032a006c027001a420400083ab003500360068123005500368408e5b00020034008c3ab002100360098511001642042ec8e5b002e07f400a812b262e0e1c01380070e2a1c747d9803d040e0fbc07c82f1063e43f41d6839b0732071423f864500a600cc088865b01961b6c0064013a102396c00b81fd002a0e1c76688d30052176c1df843b00263ecc18f844f25f1005e3258016802b02f40438015010a1f54766401b822a4744052401987560002009c02f053a457c32184d31f45002601380ae80034204005801327ce4c5c00e84d90016006c004808f0032004c04d806f003e024405f8593006e0494000401d8016024400c801b0012023c2cb806f003e1ba4009809b003a02ac2c99263000202640c790c1104e221439291f70cb6032c5bd80d0803b002c009801d000e4f9c0fe801b0b9a46b42f58423046d0076243800b002603449f381fd003a4c0c04c401d8026002c9f393910bba006c00480910032023c2cb8e430196443422987b100f611ac23480f127ee1d3a00dc0190026002c04880d10036165c944808e8037002c00980190c9602ac32380bf0c92001c068809b082a1c7427f93e703fa006c0c790c11046209440888010a424c6c24b401b889a02140e087d52772226c9a0802e8033004c005809b0122019c2a5801a8027004c7bb80068027002c007801300de1bd4040900b017e026400c80210195004e05e801313e60072010c00b0122088c2a9808f2512006a00ec591017a0054042908d25510066005806f001e1bd404880810aa643ac00d40178b26005c9318000802f004400580bb0022002c00480e124c6002c00880830016004407980170b2e002c037819b031e435c4138885075615648fb801f0102032c76e838703fa) (ReplayFast.packedGroup 3 0x125e0014013800100061cfc2c78006800342040008027018e009c0008023000a00441d382c301b6034c059400780923e0c0044005804e001400080c6800b001400980030b260122002c015001e018400583a701b60144002823f0ab248040404005801e002c1d3805100ea018406d80050662001c00b8069001a105448180cb003202041c381fd0a9602cc37f807f033a4804872913300850066007800b074e0144030855901b5005e007800b06620f6c182872b047a196404e82830b260e1c0fe804114ee40949e880ff1ca20364334809700e5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32969 : (runProg 6 (evenMask 217) (s32969,get4 s32969 0) p32969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h78 h84 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u108 := (R u44 Z2242 44)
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
  have good : Claims4 f s32969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u78 Z798 78) 96),Z5202,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u65 Z1692 65),Z6026,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,(R (R Z7768 u28 28) u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5371,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u117 Z1911 117),Z6406,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u65 Z421 65),Z4391,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z5557,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2091 57),(R Z6762 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z589,Z4782,Z589,Z589⟩,⟨(R u96 Z1432 96),Z5796,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u126 Z2377 126),(R Z7250 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z5261,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1740 100),Z6114,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2668⟩,⟨⟨(R u7 Z304 7),Z4042,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5391,Z1076,Z1076⟩,⟨Z1956,Z6498,Z1956,Z1956⟩,Z2907⟩,⟨⟨(R u78 Z473 78),Z4571,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1270 121),Z5584,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6888,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3211⟩,⟨⟨(R u78 Z632 78),Z4818,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5818,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2422,(R Z7350 u111 111),Z2422,Z2422⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z5286,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1788 u36 36),Z6198,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z330 71),Z4254,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),Z5415,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1992 7),Z6570,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2952 121)⟩,⟨⟨Z519,Z4646,Z519,Z519⟩,⟨(R Z1340 u94 94),Z5745,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2237 u108 108) u111 111),Z6926,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4863,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1583 96),Z5844,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2504 u111 111),(R Z7588 u28 28),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z950 84),Z5320,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1857 100),Z6322,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2832⟩,⟨⟨(R u71 Z362 71),Z4307,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5506,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u36 36),Z6670,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u44 Z550 44),Z4702,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1386,Z5772,Z1386,Z1386⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z7043 u28 28),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3353⟩,⟨⟨(R u71 Z739 71),Z4884,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1642 96),Z5954,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7738 u28 28) u111 111),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z803 96),Z5207,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u65 Z1700 65),Z6046,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2655⟩,⟨⟨Z247,Z3982,Z247,Z247⟩,⟨Z1023,Z5376,Z1023,Z1023⟩,⟨Z1925,Z6422,Z1925,Z1925⟩,(R u117 Z2866 117)⟩,⟨⟨(R u65 Z428 65),Z4411,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),Z5565,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2115 121),(R Z6791 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z596 u108 108),Z4789,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5801,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 Z2386 126),(R Z7256 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5270,Z864,Z864⟩,⟨(R u100 Z1749 100),Z6134,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨(R u7 Z310 7),Z4199,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1082,Z5396,Z1082,Z1082⟩,⟨Z1966,Z6514,Z1966,Z1966⟩,(R Z2925 u116 116)⟩,⟨⟨Z480,Z4594,Z480,Z480⟩,⟨(R u121 Z1277 121),Z5712,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u108 108),Z6892,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z679 78),Z4823,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5825,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2427,(R Z7413 u28 28),Z2427,Z2427⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,Z5292,Z910,Z910⟩,⟨(R u100 Z1792 100),Z6214,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨Z334,Z4275,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5472,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z6610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z526,Z4655,Z526,Z526⟩,⟨(R Z1364 u28 28),Z5754,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2241 u111 111),Z6976,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u7 Z707 7),Z4868,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1588 96),Z5851,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 Z2509 57),(R Z7592 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z997 84),Z5330,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6342 u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z366 71),Z4330,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5540,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2062 100),(R (R Z6702 u111 111) u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z3031 57)⟩,⟨⟨Z557,Z4722,Z557,Z557⟩,⟨Z1391,Z5777,Z1391,Z1391⟩,⟨Z2295,(R (R Z7134 u28 28) u111 111),Z2295,Z2295⟩,Z3372⟩,⟨⟨Z758,Z4889,Z758,Z758⟩,⟨(R u96 Z1652 96),Z5974,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2605,(R Z7749 u28 28),Z2605,Z2605⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z5227,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z6062 u28 28),Z1706,Z1706⟩,Z2659⟩,⟨⟨(R Z271 u14 14),Z4011,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1051,Z5381,Z1051,Z1051⟩,⟨(R (R Z1945 u46 46) u54 54),Z6446,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2878⟩,⟨⟨Z440,Z4535,Z440,Z440⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5570,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u121 Z2123 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z615,Z4794,Z615,Z615⟩,⟨(R u30 Z1450 30),Z5806,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z7290 u111 111) u116 116),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3430⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u84 Z891 84),Z5275,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1753 100),(R Z6158 u111 111),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z5401,Z1103,Z1103⟩,⟨Z1975,(R Z6534 u28 28),Z1975,Z1975⟩,(R Z2929 u116 116)⟩,⟨⟨(R u78 Z484 78),Z4614,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1288,Z5726,Z1288,Z1288⟩,⟨(R u44 Z2194 44),Z6896,(R u44 Z2194 44),(R u44 Z2194 44)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u78 Z685 78),Z4850,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1568,Z5831,Z1568,Z1568⟩,⟨Z2463,(R Z7491 u28 28),Z2463,Z2463⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z5297,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1797 100),(R Z6286 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z338 7),Z4285,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5491,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6630,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z540,Z4670,Z540,Z540⟩,⟨Z1373,Z5759,Z1373,Z1373⟩,⟨(R u44 Z2248 44),(R Z6995 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3319⟩,⟨⟨(R u7 Z716 7),Z4873,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1592,Z5856,Z1592,Z1592⟩,⟨(R u121 Z2542 121),(R (R Z7649 u28 28) u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3572⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3862,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1002 84),Z5335,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,Z6358,Z1893,Z1893⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z370 71),Z4358,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1182,Z5545,Z1182,Z1182⟩,⟨(R u100 Z2073 100),Z6731,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z3045 121)⟩,⟨⟨Z573,Z4731,Z573,Z573⟩,⟨(R u84 Z1422 84),Z5782,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7191,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3378⟩,⟨⟨(R u78 Z785 78),Z4896,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5990 u28 28),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2612 u116 116),(R Z7754 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z5232,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u36 36),Z6082,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u78 Z291 78),Z4027,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u117 Z1058 117),Z5387,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1951,Z6474,Z1951,Z1951⟩,Z2897⟩,⟨⟨(R u78 Z467 78),Z4561,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1239 57),Z5575,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2131,Z6884,Z2131,Z2131⟩,(R u126 Z3204 126)⟩,⟨⟨(R u78 Z626 78),Z4811,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1485,Z5814,Z1485,Z1485⟩,⟨Z2407,(R Z7304 u111 111),Z2407,Z2407⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z5279,Z899,Z899⟩,⟨Z1757,Z6178,Z1757,Z1757⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z322 71),Z4235,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,Z5406,Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R Z6550 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z503,Z4627,Z503,Z503⟩,⟨Z1322,Z5738,Z1322,Z1322⟩,⟨Z2215,Z6902,Z2215,Z2215⟩,(R u126 Z3291 126)⟩,⟨⟨(R u78 Z693 78),Z4857,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1579,Z5838,Z1579,Z1579⟩,⟨Z2500,(R Z7530 u28 28),Z2500,Z2500⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3827,Z87,Z87⟩,⟨Z943,Z5310,Z943,Z943⟩,⟨Z1817,Z6306,Z1817,Z1817⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z342 7),Z4295,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5497,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6650,Z2030,Z2030⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z545,Z4683,Z545,Z545⟩,⟨Z1378,Z5766,Z1378,Z1378⟩,⟨(R u44 Z2255 44),(R Z7000 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3328⟩,⟨⟨(R u7 Z723 7),Z4877,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1638 96),Z5866,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7694 u28 28) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3875,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1010 84),Z5363,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1900 117),Z6382,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2857⟩,⟨⟨(R u1 Z392 1),Z4379,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5550,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2080,Z6749,Z2080,Z2080⟩,(R u121 Z3055 121)⟩,⟨⟨Z578,Z4776,Z578,Z578⟩,⟨(R u96 Z1427 96),Z5790,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z7217 u28 28),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3385⟩,⟨⟨Z791,Z5197,Z791,Z791⟩,⟨(R u1 Z1666 1),Z6006,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,(R (R Z7761 u28 28) u116 116),Z2623,Z2623⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z799 78),Z5203,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1694 65),Z6030,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R (R Z7830 u111 111) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5373,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u117 Z1914 117),(R Z6410 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u65 Z422 65),Z4394,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1217 96),Z5559,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2093 57),(R Z6776 u111 111),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z593,Z4783,Z593,Z593⟩,⟨(R u96 Z1433 96),Z5797,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2380 126),(R Z7252 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3737,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z5266,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1741 100),Z6118,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2671⟩,⟨⟨(R u7 Z305 7),Z4043,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5392,Z1077,Z1077⟩,⟨Z1957,Z6502,Z1957,Z1957⟩,Z2914⟩,⟨⟨(R u78 Z477 78),Z4582,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1271 121),Z5586,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z6889,Z2171,Z2171⟩,Z3231⟩,⟨⟨(R u78 Z635 78),Z4819,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5820,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2423,(R Z7356 u28 28),Z2423,Z2423⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z5289,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1789 u36 36),Z6202,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z331 71),Z4255,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),Z5417,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1993 7),Z6582,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2953 121)⟩,⟨⟨Z522,Z4650,Z522,Z522⟩,⟨Z1341,Z5750,Z1341,Z1341⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6961 u28 28),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4865,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 Z1584 96),Z5845,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2505 u108 108) u111 111),(R Z7589 u28 28),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z952 84),Z5322,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6326,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z2834⟩,⟨⟨(R u71 Z363 71),Z4311,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5508,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2057 100),(R Z6678 u111 111),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z551,Z4703,Z551,Z551⟩,⟨Z1388,Z5773,Z1388,Z1388⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z7072 u28 28),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3355⟩,⟨⟨(R u71 Z742 71),Z4886,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1649 96),Z5958,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7739 u28 28) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u96 Z804 96),Z5220,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1701 65),Z6050,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2656⟩,⟨⟨(R Z268 u14 14),Z3986,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1044,Z5377,Z1044,Z1044⟩,⟨Z1928,Z6430,Z1928,Z1928⟩,Z2868⟩,⟨⟨(R u65 Z430 65),Z4415,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1222 96),Z5566,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2117 121),(R Z6808 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R Z597 u108 108),Z4790,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u96 Z1439 96),Z5802,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u126 Z2388 126),Z7272,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z5271,Z882,Z882⟩,⟨(R u100 Z1750 100),Z6138,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u7 Z314 7),Z4211,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u30 Z1084 30),Z5397,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1969,(R Z6522 u111 111),Z1969,Z1969⟩,(R Z2926 u116 116)⟩,⟨⟨Z481,Z4599,Z481,Z481⟩,⟨(R u121 Z1279 121),Z5714,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z6893,Z2187,Z2187⟩,Z3246⟩,⟨⟨(R u78 Z680 78),Z4824,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5826,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,(R (R Z7450 u28 28) u111 111),Z2454,Z2454⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z915,Z5293,Z915,Z915⟩,⟨(R u100 Z1793 100),(R Z6222 u111 111),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u7 Z335 7),Z4278,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5479,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z6618 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z529,Z4662,Z529,Z529⟩,⟨Z1369,Z5755,Z1369,Z1369⟩,⟨(R u44 Z2243 44),(R Z6979 u111 111),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u7 Z710 7),Z4869,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1589 96),Z5852,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u121 Z2535 121),(R (R Z7594 u28 28) u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z998 84),Z5332,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6346,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,(R Z2849 u53 53)⟩,⟨⟨(R u71 Z367 71),Z4342,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5542,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2067 100),(R Z6710 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u44 Z559 44),Z4723,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1392,Z5778,Z1392,Z1392⟩,⟨Z2310,(R (R Z7135 u28 28) u116 116),Z2310,Z2310⟩,Z3373⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4891,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5978,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R Z2607 u116 116),(R (R Z7751 u28 28) u111 111),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z5228,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6066,Z1712,Z1712⟩,(R Z2660 u116 116)⟩,⟨⟨(R u78 Z287 78),Z4014,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u117 Z1053 117),Z5382,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6450,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2884⟩,⟨⟨Z456,Z4546,Z456,Z456⟩,⟨(R u84 Z1227 84),Z5571,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2125 121),(R Z6847 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z620 u14 14),Z4796,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1461,Z5808,Z1461,Z1461⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7294,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3757,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5276,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1754 100),(R Z6162 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u71 Z319 71),Z4226,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z5402,Z1105,Z1105⟩,⟨Z1976,(R Z6538 u28 28),Z1976,Z1976⟩,(R Z2930 u116 116)⟩,⟨⟨(R u78 Z485 78),Z4615,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u30 Z1293 30),Z5730,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u44 Z2196 44),(R Z6898 u111 111),(R u44 Z2196 44),(R u44 Z2196 44)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨(R u78 Z687 78),Z4852,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1569,Z5835,Z1569,Z1569⟩,⟨(R u44 Z2472 44),(R Z7522 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z5301,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1799 100),Z6294,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z339 7),Z4286,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5493,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z6634,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z541,Z4674,Z541,Z541⟩,⟨Z1375,Z5760,Z1375,Z1375⟩,⟨(R u44 Z2249 44),(R Z6996 u28 28),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3322⟩,⟨⟨(R u7 Z719 7),Z4874,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1595,Z5860,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7650 u28 28) u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3863,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1004 84),Z5337,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1894 u53 53),Z6370,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u117 Z2853 117)⟩,⟨⟨Z386,Z4362,Z386,Z386⟩,⟨(R (R Z1203 u20 20) u32 32),Z5546,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u100 Z2074 100),Z6733,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z3046 121)⟩,⟨⟨Z574,Z4770,Z574,Z574⟩,⟨Z1423,Z5786,Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7192 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3380⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z4897,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5994,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2613,(R (R Z7756 u28 28) u111 111),Z2613,Z2613⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3730,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z5233,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1736 u36 36),(R Z6094 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2664 u116 116)⟩,⟨⟨Z292,Z4031,Z292,Z292⟩,⟨(R u117 Z1064 117),Z5388,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,(R Z6486 u116 116),Z1952,Z1952⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z469,Z4562,Z469,Z469⟩,⟨(R u57 Z1248 57),Z5578,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z6885,Z2136,Z2136⟩,(R u126 Z3205 126)⟩,⟨⟨(R u78 Z628 78),Z4815,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1487,Z5815,Z1487,Z1487⟩,⟨Z2409,(R Z7305 u116 116),Z2409,Z2409⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),Z5283,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,Z6182,Z1763,Z1763⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z327 71),Z4243,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,Z5407,Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R (R Z6558 u28 28) u111 111),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z514,Z4631,Z514,Z514⟩,⟨Z1328,Z5740,Z1328,Z1328⟩,⟨Z2230,Z6906,Z2230,Z2230⟩,(R u126 Z3292 126)⟩,⟨⟨(R u78 Z696 78),Z4859,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1580 96),Z5840,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2501 u108 108) u111 111),(R Z7568 u28 28),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R u84 Z945 84),Z5312,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1845 100),(R Z6310 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2825⟩,⟨⟨(R u7 Z343 7),Z4303,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z5498,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,Z3018⟩,⟨⟨Z546,Z4691,Z546,Z546⟩,⟨Z1379,Z5768,Z1379,Z1379⟩,⟨(R u44 Z2258 44),Z7016,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3335⟩,⟨⟨(R u7 Z725 7),Z4881,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1639 96),Z5867,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7696 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3880,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1013 84),Z5365,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1903 117),(R Z6390 u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2858⟩,⟨⟨(R u1 Z398 1),Z4383,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5552,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,(R u121 Z3056 121)⟩,⟨⟨Z580,Z4777,Z580,Z580⟩,⟨(R u84 Z1428 84),Z5791,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2344 u111 111) u125 125),Z7220,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3386⟩,⟨⟨(R u78 Z795 78),Z5198,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u1 Z1672 1),Z6010,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z7762 u28 28),Z2626,Z2626⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u78 Z800 78) 96),Z5205,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u65 Z1695 65),Z6034,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2651⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5374,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1919 u69 69),Z6414,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u65 Z424 65),Z4399,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5560,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u57 Z2095 57),(R Z6777 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3069⟩,⟨⟨(R Z594 u108 108),Z4784,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1434 84),Z5799,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2382 126),(R (R Z7254 u28 28) u111 111),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z5268,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z6126,Z1743,Z1743⟩,Z2677⟩,⟨⟨(R u7 Z306 7),Z4046,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1078 30),Z5394,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1962,Z6506,Z1962,Z1962⟩,Z2920⟩,⟨⟨(R u78 Z478 78),Z4583,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1274 121),Z5709,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2183 u108 108),Z6890,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z644,Z4820,Z644,Z644⟩,⟨(R Z1499 u125 125),Z5821,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2425,(R (R Z7359 u28 28) u111 111),Z2425,Z2425⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z5290,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1790 u36 36),Z6206,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z332 71),Z4259,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),Z5465,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1995 7),(R Z6590 u111 111),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z523,Z4651,Z523,Z523⟩,⟨Z1358,Z5752,Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z6965,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4866,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 Z1585 96),Z5846,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2506 u108 108),(R Z7590 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z5325,Z958,Z958⟩,⟨(R (R u100 Z1866 100) u108 108),Z6330,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2842⟩,⟨⟨(R u71 Z364 71),Z4315,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5532,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2058,(R Z6682 u116 116),Z2058,Z2058⟩,(R u57 Z3029 57)⟩,⟨⟨(R u44 Z553 44),Z4707,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1389,Z5774,Z1389,Z1389⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z7097 u28 28),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3357⟩,⟨⟨(R u71 Z745 71),Z4887,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1650 96),Z5962,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7742 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,Z5224,Z811,Z811⟩,⟨(R u65 Z1703 65),Z6054,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2657⟩,⟨⟨(R Z269 u14 14),Z3987,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1046 u53 53),Z5379,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,(R Z6438 u111 111),Z1931,Z1931⟩,Z2869⟩,⟨⟨(R u65 Z431 65),Z4419,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1223 96),Z5567,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2119 121),(R Z6843 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3120 u108 108)⟩,⟨⟨(R Z598 u108 108),Z4792,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1440 84),Z5804,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7275 u111 111),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3753,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),Z5272,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1751 100),Z6142,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨(R u7 Z315 7),Z4215,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1087 30),Z5398,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1971,(R Z6526 u116 116),Z1971,Z1971⟩,(R Z2927 u116 116)⟩,⟨⟨Z482,Z4602,Z482,Z482⟩,⟨(R u121 Z1280 121),Z5716,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2188 u108 108),Z6894,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3255⟩,⟨⟨(R u78 Z682 78),Z4825,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1553,Z5827,Z1553,Z1553⟩,⟨(R u44 Z2459 44),(R (R Z7451 u28 28) u116 116),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z5295,Z917,Z917⟩,⟨(R u100 Z1794 100),(R Z6226 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u7 Z336 7),Z4279,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5480,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z6622 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z535,Z4666,Z535,Z535⟩,⟨Z1370,Z5756,Z1370,Z1370⟩,⟨(R u44 Z2245 44),(R Z6992 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3317⟩,⟨⟨(R u7 Z713 7),Z4870,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,Z5854,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7595 u28 28) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3563⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u84 Z999 84),Z5333,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6350,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,Z2850⟩,⟨⟨(R u71 Z368 71),Z4347,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5543,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2068 100),Z6713,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u44 Z561 44),Z4727,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1393,Z5780,Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),Z7158,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R Z780 u14 14),Z4892,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5982,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R Z2608 u116 116),(R (R Z7752 u28 28) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z5229,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6074,Z1729,Z1729⟩,(R Z2661 u116 116)⟩,⟨⟨(R u78 Z288 78),Z4022,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1054,Z5383,Z1054,Z1054⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6454 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2885⟩,⟨⟨(R Z461 u14 14),Z4547,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u96 Z1228 96),Z5572,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2126 121),(R Z6866 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z621 u14 14),Z4797,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1473 u61 61),Z5809,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2402,Z7296,Z2402,Z2402⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z5277,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1755,Z6166,Z1755,Z1755⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 Z320 71),Z4227,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z5403,Z1108,Z1108⟩,⟨Z1977,(R Z6542 u28 28),Z1977,Z1977⟩,(R u57 Z2939 57)⟩,⟨⟨Z490,Z4618,Z490,Z490⟩,⟨(R u30 Z1305 30),Z5735,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u44 Z2198 44),(R Z6899 u116 116),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u78 Z689 78),Z4853,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1574 u32 32),Z5836,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7528 u28 28) u111 111),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),Z5304,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1805,Z6298,Z1805,Z1805⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z340 7),Z4287,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z6642 u111 111),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z543,Z4675,Z543,Z543⟩,⟨Z1376,Z5761,Z1376,Z1376⟩,⟨(R u44 Z2252 44),(R (R Z6998 u28 28) u111 111),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3326⟩,⟨⟨(R u7 Z720 7),Z4875,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1605,Z5861,Z1605,Z1605⟩,⟨(R u121 Z2547 121),(R Z7688 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3608⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3866,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1007 84),Z5338,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1897 u53 53),Z6374,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2854 117)⟩,⟨⟨Z387,Z4363,Z387,Z387⟩,⟨(R Z1205 u20 20),Z5548,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2075 100),(R Z6738 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z3047 121)⟩,⟨⟨Z575,Z4774,Z575,Z575⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5788,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2321 u61 61),(R Z7199 u111 111),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3382⟩,⟨⟨(R u78 Z788 78),Z4901,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨Z2619,(R (R Z7757 u28 28) u116 116),Z2619,Z2619⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5234,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1738 u36 36),Z6102,(R Z1738 u36 36),(R Z1738 u36 36)⟩,Z2665⟩,⟨⟨(R u78 Z293 78),Z4038,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u117 Z1067 117),Z5389,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1953,Z6490,Z1953,Z1953⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z470,Z4563,Z470,Z470⟩,⟨(R u121 Z1265 121),Z5579,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2140 44),Z6886,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u78 Z629 78),Z4816,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5816,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2411,(R Z7322 u28 28),Z2411,Z2411⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z5284,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z328 71),Z4247,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),Z5409,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2949 121)⟩,⟨⟨Z515,Z4641,Z515,Z515⟩,⟨(R Z1336 u94 94),Z5741,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2235,Z6917,Z2235,Z2235⟩,(R u126 Z3293 126)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4861,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1581 96),Z5841,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2502 u108 108) u111 111),Z7577,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z5317,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1848 100),Z6314,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2830⟩,⟨⟨(R u7 Z344 7),Z4305,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5500,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u36 36),(R Z6662 u111 111),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z3019 57)⟩,⟨⟨Z547,Z4698,Z547,Z547⟩,⟨Z1384,Z5769,Z1384,Z1384⟩,⟨(R u44 Z2261 44),(R Z7025 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3351⟩,⟨⟨(R u71 Z733 71),Z4882,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1640 96),Z5868,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2560,(R (R Z7730 u111 111) u116 116),Z2560,Z2560⟩,Z3612⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3881,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1017 84),Z5366,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 Z1905 117),(R Z6394 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2859⟩,⟨⟨(R u65 Z415 65),Z4386,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1210 96),Z5554,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u57 Z2086 57),Z6757,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3057 121)⟩,⟨⟨Z583,Z4778,Z583,Z583⟩,⟨(R u84 Z1429 84),Z5793,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7225 u116 116),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3388⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z5200,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u1 Z1674 1),(R Z6018 u111 111),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,(R (R (R Z7766 u28 28) u111 111) u116 116),Z2630,Z2630⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z801 96),Z5206,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u65 Z1698 65),Z6042,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2652⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5375,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1924,Z6418,Z1924,Z1924⟩,(R u117 Z2865 117)⟩,⟨⟨(R u65 Z427 65),Z4403,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1220 84),Z5564,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2112 121),(R Z6783 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3071⟩,⟨⟨(R Z595 u108 108),Z4788,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5800,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,Z5269,Z859,Z859⟩,⟨Z1746,(R Z6130 u28 28),Z1746,Z1746⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u7 Z309 7),Z4191,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,Z5395,Z1079,Z1079⟩,⟨Z1963,Z6510,Z1963,Z1963⟩,Z2924⟩,⟨⟨(R u78 Z479 78),Z4590,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1276 121),Z5710,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2185 u108 108),(R Z6891 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4821,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5823,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2426,(R (R Z7360 u28 28) u116 116),Z2426,Z2426⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,Z5291,Z909,Z909⟩,⟨Z1791,Z6210,Z1791,Z1791⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4271,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1129,Z5470,Z1129,Z1129⟩,⟨(R u7 Z1996 7),(R Z6594 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z525,Z4654,Z525,Z525⟩,⟨(R Z1363 u28 28),Z5753,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6972 u28 28),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u126 Z3304 126)⟩,⟨⟨Z705,Z4867,Z705,Z705⟩,⟨(R u96 Z1586 96),Z5850,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2507,(R Z7591 u28 28),Z2507,Z2507⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z5329,Z969,Z969⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6338 u111 111),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2843⟩,⟨⟨(R u71 Z365 71),Z4326,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5535,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2061 100),Z6686,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u44 Z555 44),Z4721,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1390,Z5776,Z1390,Z1390⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z7132 u28 28),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,Z3359⟩,⟨⟨(R u71 Z748 71),Z4888,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u96 Z1651 96),Z5970,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2596,(R Z7743 u28 28),Z2596,Z2596⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z5225,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z6058,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2658⟩,⟨⟨Z270,Z3990,Z270,Z270⟩,⟨(R Z1049 u53 53),Z5380,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,(R Z6442 u116 116),Z1937,Z1937⟩,Z2876⟩,⟨⟨Z436,Z4531,Z436,Z436⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5569,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u121 Z2121 121),(R (R Z6845 u28 28) u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z599,Z4793,Z599,Z599⟩,⟨Z1447,Z5805,Z1447,Z1447⟩,⟨(R u126 Z2391 126),(R Z7280 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3428⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z887 u20 20),Z5274,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1752 100),Z6150,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u7 Z316 7),Z4219,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5400,Z1088,Z1088⟩,⟨Z1974,Z6530,Z1974,Z1974⟩,Z2928⟩,⟨⟨(R u78 Z483 78),Z4603,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1282,Z5723,Z1282,Z1282⟩,⟨Z2189,Z6895,Z2189,Z2189⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨(R u78 Z683 78),Z4849,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,Z5830,Z1566,Z1566⟩,⟨(R u44 Z2461 44),(R Z7452 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3822,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,Z5296,Z935,Z935⟩,⟨(R u100 Z1796 100),(R Z6254 u28 28),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z337 7),Z4283,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5482,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6626,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z538,Z4667,Z538,Z538⟩,⟨Z1372,Z5758,Z1372,Z1372⟩,⟨(R u44 Z2246 44),(R Z6993 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3318⟩,⟨⟨(R u7 Z714 7),Z4871,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,Z5855,Z1591,Z1591⟩,⟨(R u121 Z2541 121),(R Z7596 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3564⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),Z5334,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z369 71),Z4350,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z5544,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2069 100),Z6716,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u44 Z564 44),Z4730,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u96 Z1421 96),Z5781,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7164 u111 111),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3376⟩,⟨⟨(R Z783 u32 32),Z4895,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5986,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2611,(R Z7753 u28 28),Z2611,Z2611⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z5230,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1734 u36 36),Z6078,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u78 Z290 78),Z4026,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u117 Z1056 117),Z5385,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6462,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2888⟩,⟨⟨(R Z462 u14 14),Z4554,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1235,Z5574,Z1235,Z1235⟩,⟨(R u121 Z2128 121),(R (R Z6881 u111 111) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3202 126)⟩,⟨⟨Z625,Z4798,Z625,Z625⟩,⟨Z1484,Z5810,Z1484,Z1484⟩,⟨Z2404,Z7301,Z2404,Z2404⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z5278,Z895,Z895⟩,⟨Z1756,Z6174,Z1756,Z1756⟩,(R u117 Z2758 117)⟩,⟨⟨(R u71 Z321 71),Z4231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5405,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z6546 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z493,Z4619,Z493,Z493⟩,⟨(R (R Z1312 u28 28) u58 58),Z5736,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u78 Z691 78),Z4854,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1578 u32 32),Z5837,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2495,(R (R Z7529 u28 28) u116 116),Z2495,Z2495⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),Z5305,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1808,Z6302,Z1808,Z1808⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z341 7),Z4291,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5496,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2024 u111 111),(R Z6646 u116 116),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z544,Z4682,Z544,Z544⟩,⟨Z1377,Z5762,Z1377,Z1377⟩,⟨(R u44 Z2254 44),(R (R Z6999 u28 28) u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3327⟩,⟨⟨(R u7 Z722 7),Z4876,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1637 96),Z5862,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2548 121),(R Z7692 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3868,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),Z5339,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1899,Z6378,Z1899,Z1899⟩,(R u117 Z2855 117)⟩,⟨⟨(R u1 Z389 1),Z4367,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u32 32),Z5549,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2076,Z6748,Z2076,Z2076⟩,(R u121 Z3048 121)⟩,⟨⟨Z577,Z4775,Z577,Z577⟩,⟨(R u96 Z1426 96),Z5789,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2339,(R Z7200 u116 116),Z2339,Z2339⟩,Z3384⟩,⟨⟨(R u96 Z790 96),Z4903,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u1 Z1663 1),Z6002,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,(R (R Z7760 u28 28) u111 111),Z2620,Z2620⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1739 100),Z6110,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2667⟩,⟨⟨(R Z296 u69 69),Z4041,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1070 u69 69),Z5390,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1954,(R Z6494 u28 28),Z1954,Z1954⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u78 Z472 78),Z4567,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1268 121),Z5580,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2151 44),Z6887,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u78 Z631 78),Z4817,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5817,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2413,(R Z7333 u28 28),Z2413,Z2413⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z5285,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1787 u36 36),(R Z6194 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z329 71),Z4251,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),Z5410,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1990 7),(R Z6566 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z518,Z4643,Z518,Z518⟩,⟨(R Z1337 u94 94),Z5744,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2236 u108 108) u111 111),Z6920,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4862,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 Z1582 96),Z5842,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2503 u108 108) u111 111),(R Z7578 u28 28),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),Z5319,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1851 100),Z6318,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2831⟩,⟨⟨(R u71 Z361 71),Z4306,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5502,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u36 36),(R Z6666 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨Z548,Z4699,Z548,Z548⟩,⟨Z1385,Z5771,Z1385,Z1385⟩,⟨(R u44 (R Z2263 u36 36) 44),Z7038,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3352⟩,⟨⟨(R u71 Z736 71),Z4883,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1641 96),Z5872,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2576,(R Z7736 u28 28),Z2576,Z2576⟩,Z3613⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3882,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5370,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u117 Z1909 117),Z6398,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2860⟩,⟨⟨(R u65 Z418 65),Z4387,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5556,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u57 Z2089 57),(R Z6761 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z584,Z4779,Z584,Z584⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5794,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2346 u125 125),(R Z7246 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3390⟩,⟨⟨(R u78 Z797 78),Z5201,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1689 65),(R Z6022 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,(R (R Z7767 u28 28) u111 111),Z2632,Z2632⟩,Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32969 ok32969)
