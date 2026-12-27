import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s31774 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328656391) (lf 855785094605422618) (lf 90117)) (node (lf 11208532131) (lf 1026904284635545624) (lf 11208532131) (lf 11208532131)) (node (lf 15101173905) (lf 136354743648356) (lf 15101173905) (lf 15101173905)) (node (lf 8855513644349823500462) (lf 8855401037858544992332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 614411) (lf 15033491552) (lf 999906881764573252) (lf 614411)) (node (lf 12819226795) (lf 15033171996) (lf 12819226795) (lf 12819226795)) (node (lf 52233044189259) (lf 1026940568519524396) (lf 52233044189259) (lf 52233044189259)) (node (lf 1007723) (lf 8855473100950141190230) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 112159514787904) (lf 14161191059) (lf 14161191059)) (node (lf 96114251527134608856825886) (lf 1035944469373550620) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 1035945568885194806) (lf 7181475939) (lf 7181475939)) (node (lf 3211553) (lf 104465953677374) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 1144042957541720170) (lf 50031738724379) (lf 50031738724379)) (node (lf 1908935) (lf 13690830906) (lf 1908935) (lf 1908935)) (node (lf 16175145191) (lf 1144039658134208570) (lf 16175145191) (lf 16175145191)) (node (lf 3342681) (lf 8560054939110678544396) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1204359) (lf 1026904286984699928) (lf 909828290536620064) (lf 1204359)) (node (lf 1368103) (lf 8855355973274968883224) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 117653515976748) (lf 14430134467) (lf 14430134467)) (node (lf 16175145137) (lf 8855464088253328293964) (lf 16175145137) (lf 16175145137))) (node (node (lf 139275) (lf 17046757502) (lf 139275) (lf 139275)) (node (lf 11879694480) (lf 131948911886364) (lf 11879694480) (lf 11879694480)) (node (lf 6241869901) (lf 1117019159478976556) (lf 6241869901) (lf 6241869901)) (node (lf 140204243140798) (lf 8634112174264247173210) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 117108257235077) (lf 1053954472319729740) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033730115) (lf 1144034160575987740) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304034852) (lf 1117018059967332406) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391789) (lf 7010456377123196321800) (lf 3391789) (lf 3391789))) (node (node (lf 10478164982626875817996) (lf 1053925882802176024) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 120410282221763) (lf 15301640256) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407411962027) (lf 1144026463994478656) (lf 131407411962027) (lf 131407411962027)) (node (lf 3506533) (lf 6051252713483388846100) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630618117) (lf 116557561364508) (lf 882806693175001126) (lf 4630618117)) (node (lf 129204361715875) (lf 9150548914451132366872) (lf 129204361715875) (lf 129204361715875)) (node (lf 1761367) (lf 117653516058668) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 8265123246295321624660) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 9060171830) (lf 1695883) (lf 1695883)) (node (lf 1515669) (lf 116553870163996) (lf 1515669) (lf 1515669)) (node (lf 69825364451359) (lf 139646432919606) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293449) (lf 9372026976508780085344) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 1053959969609433174) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11953868503918561476612) (lf 1117021358502264860) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108608643271) (lf 128649974513722) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244351) (lf 8560181037701221892104) (lf 3244351) (lf 3244351))) (node (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (node (lf 12249124504285601153036) (lf 117661971955796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315497005) (lf 1008926169741606976) (lf 7315497005) (lf 7315497005)) (node (lf 3441009) (lf 8191075027137100775446) (lf 3441009) (lf 3441009)))) (node (node (node (lf 581639) (lf 442379) (lf 1044936280029069354) (lf 581639)) (node (lf 1433647) (lf 9371972893730832941080) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 981901273039798316) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114800375) (lf 9150639019429028773972) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715085) (lf 139647037456438) (lf 10805715085) (lf 10805715085)) (node (lf 34638576050203) (lf 131948912050204) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699579551) (lf 1026932871938015286) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162391) (lf 9372063014101892137072) (lf 3162391) (lf 3162391))) (node (node (lf 101715094462613) (lf 1080987065200279648) (lf 101715094462613) (lf 101715094462613)) (node (lf 125908377182341) (lf 16643981356) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076843046387410583718) (lf 1117010363385823290) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162439) (lf 5903633720499123699724) (lf 3162439) (lf 3162439))) (node (node (lf 87045020344130017658339344) (lf 83567179120664) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1827023) (lf 123159932829786) (lf 1827023) (lf 1827023)) (node (lf 132507192090855) (lf 1080990361923141696) (lf 132507192090855) (lf 132507192090855)) (node (lf 3219847) (lf 8560145016600784257046) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 10201653272) (lf 8191210137324945391642) (lf 155655)) (node (lf 11476983971) (lf 954846689523925016) (lf 11476983971) (lf 11476983971)) (node (lf 1974417) (lf 136354877866086) (lf 1974417) (lf 1974417)) (node (lf 1974385) (lf 8486484170782192386124) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 15436144742) (lf 1044957171689521246) (lf 1663115)) (node (lf 16040583343) (lf 16107044892) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357961290) (lf 1144034160575987756) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 958573) (lf 9372026971011221946454) (lf 958573) (lf 958573))) (node (node (lf 12013756563) (lf 119856096297024) (lf 12013756563) (lf 12013756563)) (node (lf 17047216286) (lf 1144030862041055260) (lf 17047216286) (lf 17047216286)) (node (lf 15369789635) (lf 1144031961552699446) (lf 15369789635) (lf 15369789635)) (node (lf 3162407) (lf 5460866824533992112136) (lf 3162407) (lf 3162407))) (node (node (lf 120407194820755) (lf 10200776728) (lf 120407194820755) (lf 120407194820755)) (node (lf 1613961) (lf 15033172026) (lf 1613961) (lf 1613961)) (node (lf 16712016101) (lf 1080992560946430010) (lf 16712016101) (lf 16712016101)) (node (lf 3473755) (lf 1044936278015803404) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597579) (lf 1053925884748972056) (lf 8191210140623480274976) (lf 1597579)) (node (lf 10847144912193109417990) (lf 8265096191712208519192) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043744303020015894674) (lf 136347495350316) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974947) (lf 8855491109851092566092) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 9328607276) (lf 385035) (lf 385035)) (node (lf 131953275027600) (lf 4295409692) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321693) (lf 1117024657037197356) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 9150666044325327929434) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1117004867103031372) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 1080987063388209180) (lf 13624713411) (lf 13624713411)) (node (lf 127558718603460) (lf 1117019159478976566) (lf 127558718603460) (lf 127558718603460)) (node (lf 3309873) (lf 7010483398720960593928) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 10200989720) (lf 2214846491) (lf 2214846491)) (node (lf 129207314800843) (lf 16643981376) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857655943338) (lf 1026937269984591936) (lf 130857655943338) (lf 130857655943338)) (node (lf 3342697) (lf 7453205263087864905748) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000343173) (lf 123154631229468) (lf 1044936279760633894) (lf 10000343173)) (node (lf 128654337392778) (lf 9150566928849641881624) (lf 128654337392778) (lf 128654337392778)) (node (lf 52232641372183) (lf 136347495432236) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 9371927890719907987540) (lf 958549) (lf 958549))) (node (node (lf 1433759) (lf 116557561364534) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 128649974464540) (lf 34638307680295) (lf 34638307680295)) (node (lf 105785658228184424395685918) (lf 119852807749686) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 9150639028225121796196) (lf 3244301) (lf 3244301))) (node (node (lf 18143619768341) (lf 1008926172627337306) (lf 18143619768341) (lf 18143619768341)) (node (lf 14295802051) (lf 442412) (lf 14295802051) (lf 14295802051)) (node (lf 135805324288199) (lf 1117004865827602490) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375425) (lf 6051198665889813790732) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 83567179038744) (lf 14966579355) (lf 14966579355)) (node (lf 13758980237) (lf 126458065109076) (lf 13758980237) (lf 13758980237)) (node (lf 62129856929871) (lf 1144034160575987776) (lf 62129856929871) (lf 62129856929871)) (node (lf 3359091) (lf 6494019608349008805910) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 1105984) (lf 7453340386469849055280) (lf 1630343)) (node (lf 7449485359) (lf 8855491081263790243864) (lf 7449485359) (lf 7449485359)) (node (lf 5839167513) (lf 1053958868151468076) (lf 5839167513) (lf 5839167513)) (node (lf 17114783959) (lf 8412697199984778100822) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456905) (lf 116557292929082) (lf 11879456905) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 963882476215304220) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9371954918371161129118) (lf 1144026463994478646) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293463) (lf 720652914447876108) (lf 3293463) (lf 3293463))) (node (node (lf 88520954912905) (lf 1080989263955099748) (lf 88520954912905) (lf 88520954912905)) (node (lf 12027736546106338197510) (lf 13690830902) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454243941) (lf 1035947767908483130) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293511) (lf 7010456379322219577356) (lf 3293511) (lf 3293511))) (node (node (lf 123705863905425) (lf 981868287690719256) (lf 123705863905425) (lf 123705863905425)) (node (lf 16040714443) (lf 131956025983066) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735783) (lf 1117021358502264896) (lf 140203907735783) (lf 140203907735783)) (node (lf 3441021) (lf 8781541974282720559126) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286739) (lf 83572212285464) (lf 7453250305681208459296) (lf 286739)) (node (lf 15235113123) (lf 1053925882802470936) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 139653681234026) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 9371927886321861476428) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 42334217805837) (lf 16107044871) (lf 8560181067388035842110) (lf 42334217805837)) (node (lf 62126769446959) (lf 4295327772) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610245001371) (lf 1117015860944044076) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826438225983) (lf 8634085152666482901082) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46731190542357) (lf 128652189450304) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356162593) (lf 1080981565829988380) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1080983764853276726) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 828743704423596040) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 83567178907672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 50033081294923) (lf 16107044922) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030211084331) (lf 1144046255204073530) (lf 61030211084331) (lf 61030211084331)) (node (lf 3318163) (lf 5903633724897170210836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 1143997877296545816) (lf 7010528450110397169700) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 9150539907251877609496) (lf 126455045701766) (lf 126455045701766)) (node (lf 5704818709) (lf 116553870164012) (lf 5704818709) (lf 5704818709)) (node (lf 811091) (lf 9372026965513663807564) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 125353386082348) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 119852807667740) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 116553870164022) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 8855464099248444571744) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 1008922874092453972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161600707) (lf 1053967664244621340) (lf 14161600707) (lf 14161600707)) (node (lf 127558718357668) (lf 1144046255204073526) (lf 127558718357668) (lf 127558718357668)) (node (lf 3522871) (lf 8560081958509419560968) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 116558433779736) (lf 2080595991) (lf 2080595991)) (node (lf 8634058124478226456714) (lf 119860458373196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7315742821) (lf 1144030862041055296) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 8560081965106489327636) (lf 3457387) (lf 3457387)))) (node (node (node (lf 11074117765) (lf 131950455947292) (lf 8781505954281794551846) (lf 11074117765)) (node (lf 59926672416811) (lf 8634085116382599184408) (lf 59926672416811) (lf 59926672416811)) (node (lf 135804653068487) (lf 981896874993221676) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 9150593983432754987092) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 119856096297014) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 112155286831132) (lf 65425170161687) (lf 65425170161687)) (node (lf 140202833862875) (lf 128649974513718) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260687) (lf 8855491124144743727206) (lf 3260687) (lf 3260687))) (node (node (lf 2214797335) (lf 1053962168901124186) (lf 2214797335) (lf 2214797335)) (node (lf 14295867589) (lf 14227767340) (lf 14295867589) (lf 14295867589)) (node (lf 127008828350631) (lf 1080980466318344250) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 828743704692031500) (lf 3506497) (lf 3506497))) (node (node (lf 8191210140627843104918) (lf 981868287690637336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302214727) (lf 139652204838996) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 1117015860944044096) (lf 69826438324303) (lf 69826438324303)) (node (lf 3252619) (lf 8560081966206000955414) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188959098322862084) (lf 14228185172) (lf 8191246178216592326704) (lf 1188959098322862084)) (node (lf 4228243495) (lf 360476) (lf 4228243495) (lf 4228243495)) (node (lf 8120967253) (lf 981902372551442476) (lf 8120967253) (lf 8120967253)) (node (lf 1693419988264583272) (lf 8412724221582542372950) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1450129) (lf 125353654517818) (lf 1450129) (lf 1450129)) (node (lf 69823350956091) (lf 1035940071326973980) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338141) (lf 1026937269984591926) (lf 6510338141) (lf 6510338141)) (node (lf 3244315) (lf 101165808132128) (lf 3244315) (lf 3244315))) (node (node (lf 6789122479188201341064) (lf 1080990363466727526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14430036163) (lf 15033172022) (lf 14430036163) (lf 14430036163)) (node (lf 1621357445551800420) (lf 1144034160575987770) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3342667) (lf 7010483400919983849484) (lf 3342667) (lf 3342667))) (node (node (lf 123156108132496) (lf 1053925882802389016) (lf 123156108132496) (lf 123156108132496)) (node (lf 1695949) (lf 126458870415456) (lf 1695949) (lf 1695949)) (node (lf 131407411994831) (lf 8265096220299510841420) (lf 131407411994831) (lf 131407411994831)) (node (lf 3359103) (lf 7010483408616565243930) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 954846692946640920) (lf 8560081971703559094304) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8043699234030272217112) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698586323) (lf 3892756524) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792527921200) (lf 9150593979034708475980) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 79174300680324) (lf 16643981319) (lf 8560289158177139441734) (lf 79174300680324)) (node (lf 62126769446929) (lf 119852807585820) (lf 62126769446929) (lf 62126769446929)) (node (lf 120410617757850) (lf 1117018059967332396) (lf 120410617757850) (lf 120410617757850)) (node (lf 140204310388959) (lf 8634103167064992415834) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10268876947) (lf 954875280517398604) (lf 10268876947) (lf 10268876947)) (node (lf 1441187619047604256) (lf 1035947767908483100) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876069) (lf 1117015860944044086) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 828744803935240200) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 981868287690506264) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 14227767360) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261609002) (lf 981896874993221696) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375461) (lf 6272586620770541846548) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 9328574492) (lf 855785095276511268) (lf 2483101701)) (node (lf 58827831877675) (lf 8412679151501408124952) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295908500) (lf 131948912001068) (lf 14295908500) (lf 14295908500)) (node (lf 2023635) (lf 8634040113371674230868) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 131950724382764) (lf 1433745) (lf 1433745)) (node (lf 1466533) (lf 136347495350300) (lf 1466533) (lf 1466533)) (node (lf 69825498701903) (lf 125351036928054) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 9150621011627589025888) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 1117009264881107028) (lf 118208171548823) (lf 118208171548823)) (node (lf 1613893) (lf 1053968763756265500) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 119852807749690) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 8191210127429340741640) (lf 3473723) (lf 3473723))) (node (node (lf 6375596055) (lf 125354526933016) (lf 6375596055) (lf 6375596055)) (node (lf 59928551710733) (lf 128656551526476) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194637) (lf 1053959967663112256) (lf 7584194637) (lf 7584194637)) (node (lf 3309935) (lf 828747003898052630) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221798021) (lf 139647305891868) (lf 7010555475006696325162) (lf 13221798021)) (node (lf 26941055082509) (lf 8486529178191163850776) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951430) (lf 1080976068271767596) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523800631) (lf 8855464092651374805076) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731785) (lf 131948911968267) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503480342) (lf 123151745286172) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612375) (lf 954875276826345526) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 9372063008604333998182) (lf 3195157) (lf 3195157))) (node (node (lf 1677893641) (lf 1144034161180262490) (lf 1677893641) (lf 1677893641)) (node (lf 15369543813) (lf 15301640236) (lf 15369543813) (lf 15369543813)) (node (lf 135805189808295) (lf 1008923970718318650) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 7453151215494289850380) (lf 3195205) (lf 3195205))) (node (node (lf 53328528777241) (lf 1080947480969183256) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449731143) (lf 126458199326806) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 1080989262411497536) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138699) (lf 14362435670) (lf 999903583229689918) (lf 1138699)) (node (lf 11879702695) (lf 13690830876) (lf 11879702695) (lf 11879702695)) (node (lf 1549291054145634328) (lf 1080981565829988396) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712122552) (lf 8486529212276024311894) (lf 16712122552) (lf 16712122552))) (node (node (lf 1812127763) (lf 136348502523962) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956063) (lf 1144026463994478620) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321377) (lf 1144030862041055286) (lf 15101321377) (lf 15101321377)) (node (lf 3391773) (lf 101166210834470) (lf 3391773) (lf 3391773))) (node (node (lf 828750302635278472) (lf 1080992562489983082) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8486466157489704943750) (lf 16107044918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404901) (lf 1035953265466703930) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391829) (lf 828753600296828940) (lf 3391829) (lf 3391829))) (node (node (lf 2617548835) (lf 83567179153432) (lf 2617548835) (lf 2617548835)) (node (lf 1843405) (lf 139653010145376) (lf 1843405) (lf 1843405)) (node (lf 140203773452495) (lf 8855392030659290234956) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506559) (lf 828755800259641370) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 83571943637016) (lf 882806692369694746) (lf 155653)) (node (lf 11476967587) (lf 1116976278525132824) (lf 11476967587) (lf 11476967587)) (node (lf 16174915729) (lf 139653278580836) (lf 16174915729) (lf 16174915729)) (node (lf 9372026984762365821102) (lf 9150548943038434689100) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1155211) (lf 15033171979) (lf 999907981276201030) (lf 1155211)) (node (lf 16040452267) (lf 15301640220) (lf 16040452267) (lf 16040452267)) (node (lf 51133398212635) (lf 1035947767908483116) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007707) (lf 9150621006130030886998) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 116557561364544) (lf 10403111059) (lf 10403111059)) (node (lf 96114251522628260181950494) (lf 1053958868151468060) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 1053959967663112246) (lf 7181492323) (lf 7181492323)) (node (lf 3244321) (lf 127555697860712) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 1117024658043895920) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630345) (lf 14227767354) (lf 1630345) (lf 1630345)) (node (lf 16712016103) (lf 1080990361923141690) (lf 16712016103) (lf 16712016103)) (node (lf 3359067) (lf 7010555458514021908492) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 1026904287253135384) (lf 999900283084193824) (lf 1597575)) (node (lf 56628540203047) (lf 9150503878454858579992) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134419) (lf 125351036895276) (lf 14430134419) (lf 14430134419)) (node (lf 132507124957360) (lf 9150611993433217990732) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 253969) (lf 17046683659) (lf 253969) (lf 253969)) (node (lf 16107577518) (lf 136347495268380) (lf 16107577518) (lf 16107577518)) (node (lf 6241869853) (lf 1080992560946429996) (lf 6241869853) (lf 6241869853)) (node (lf 140203706269886) (lf 8855473103149164445786) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14295441557) (lf 1080976069815566412) (lf 14295441557) (lf 14295441557)) (node (lf 5033746499) (lf 1026943867054456860) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425509) (lf 1144039658134208566) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457325) (lf 6051252706886319079432) (lf 3457325) (lf 3457325))) (node (node (lf 10478164980977407000588) (lf 1116976278524887064) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 129206375243971) (lf 15435874368) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411765419) (lf 963886874261880896) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539301) (lf 6272613642368306118676) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483200005) (lf 117656804573212) (lf 891813892429758502) (lf 2483200005)) (node (lf 95668988559498) (lf 9371909843336049639448) (lf 95668988559498) (lf 95668988559498)) (node (lf 6376054855) (lf 125351036977196) (lf 6376054855) (lf 6376054855)) (node (lf 135255098540210) (lf 8486484175180238897236) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302663) (lf 9328656438) (lf 1302663) (lf 1302663)) (node (lf 12416491669) (lf 117653516009500) (lf 12416491669) (lf 12416491669)) (node (lf 69825364418639) (lf 112155286831158) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 9372063005305799114848) (lf 3326217) (lf 3326217))) (node (node (lf 963857191877664902) (lf 1080981567373705302) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11953940561512599404548) (lf 1117024657037197340) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608643239) (lf 136347495432250) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277119) (lf 5534689831825006821388) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 139648178307096) (lf 14966595743) (lf 14966595743)) (node (lf 100344827939107644646129676) (lf 119860995244116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 1026940568519524416) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 828753600967917590) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122439) (lf 1138742) (lf 7453340383171314171946) (lf 1122439)) (node (lf 3288719403) (lf 8634112137980363456536) (lf 3288719403) (lf 3288719403)) (node (lf 9076798001593970114710) (lf 1008922871206674476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 9371999948313946046548) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 139647305891894) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 136347495432220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9371954918371161194702) (lf 1053954470104891446) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211543) (lf 666609718516678668) (lf 3211543) (lf 3211543))) (node (node (lf 88520954929289) (lf 1035953267681312868) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670172895966150788) (lf 17046683692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 1144031961552699450) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 8559964867118130970636) (lf 3211591) (lf 3211591))) (node (node (lf 87046200935750735069642768) (lf 918817891968008216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1958095) (lf 125358956118106) (lf 1958095) (lf 1958095)) (node (lf 140203907735787) (lf 1117019159478976576) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375485) (lf 8781505945485701529622) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 10200743947) (lf 6494001599448057430048) (lf 155659)) (node (lf 12013854883) (lf 981868287690801176) (lf 12013854883) (lf 12013854883)) (node (lf 16175079569) (lf 139653412798566) (lf 16175079569) (lf 16175079569)) (node (lf 62129856946281) (lf 8634058123372137234508) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15944059559941) (lf 15435874315) (lf 1071978769453793374) (lf 15944059559941)) (node (lf 8781505959783715651750) (lf 16643981340) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825608357357961242) (lf 1026943867054456876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 893021) (lf 9372062999808240975958) (lf 893021) (lf 893021))) (node (node (lf 14161240211) (lf 123154631229504) (lf 14161240211) (lf 14161240211)) (node (lf 139650795946142) (lf 981902372551442460) (lf 139650795946142) (lf 139650795946142)) (node (lf 15369789603) (lf 1008926169741606966) (lf 15369789603) (lf 15369789603)) (node (lf 3211559) (lf 5903588682303826657288) (lf 3211559) (lf 3211559))) (node (node (lf 86871821664394) (lf 83565836730392) (lf 86871821664394) (lf 86871821664394)) (node (lf 1908873) (lf 15301640250) (lf 1908873) (lf 1908873)) (node (lf 16712081641) (lf 1117021358502264890) (lf 16712081641) (lf 16712081641)) (node (lf 3490139) (lf 7305766414088694906892) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 1053925885017407512) (lf 8560145022098342395936) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8412670144302153367576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 139646432886828) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 9150639015030982262860) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 9328656428) (lf 647179) (lf 647179)) (node (lf 16107577488) (lf 112155286749212) (lf 16107577488) (lf 16107577488)) (node (lf 6241820749) (lf 1144046255204073516) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 9372026973210245202010) (lf 3252619) (lf 3252619))) (node (node (lf 30238650343447) (lf 1144026464867303500) (lf 30238650343447) (lf 30238650343447)) (node (lf 14161584323) (lf 1117015860944044060) (lf 14161584323) (lf 14161584323)) (node (lf 127558718603428) (lf 1144040757645852726) (lf 127558718603428) (lf 127558718603428)) (node (lf 3359031) (lf 828753600028393480) (lf 3359031) (lf 3359031))) (node (node (lf 2214846487) (lf 10201022488) (lf 2214846487) (lf 2214846487)) (node (lf 129207314768067) (lf 17046683712) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207784521898) (lf 1053958868151468096) (lf 129207784521898) (lf 129207784521898)) (node (lf 3359083) (lf 828753600833699860) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074084997) (lf 125353654517788) (lf 1071957877524906022) (lf 11074084997)) (node (lf 1053937981793255562) (lf 9371927857734559154200) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 122609976631495) (lf 139646432968748) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 8412724220483030745172) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 117653515976711) (lf 1695903) (lf 1695903)) (node (lf 34638307680279) (lf 131948912001052) (lf 34638307680279) (lf 34638307680279)) (node (lf 105785658223678075989245982) (lf 123151745286198) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 9371999957110039068772) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 1026940570868416602) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369543875) (lf 475180) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 963886874261880890) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408193) (lf 6124985642184786214924) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 918817891967926296) (lf 12819095703) (lf 12819095703)) (node (lf 13758931085) (lf 128657088397396) (lf 13758931085) (lf 13758931085)) (node (lf 69826572574823) (lf 1026943867054456896) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391859) (lf 7010555464011580047382) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122313) (lf 524299) (lf 8191210149419573297200) (lf 1122313)) (node (lf 3154468903) (lf 9150638986443679940632) (lf 3154468903) (lf 3154468903)) (node (lf 8120967255) (lf 1080980466318344236) (lf 8120967255) (lf 8120967255)) (node (lf 16577781975) (lf 8486484176279750525014) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187977) (lf 117656804573242) (lf 1187977) (lf 1187977)) (node (lf 1564735) (lf 981896874993221660) (lf 1564735) (lf 1564735)) (node (lf 9371954918370892693662) (lf 963886874261880886) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326231) (lf 1044912087619141644) (lf 3326231) (lf 3326231))) (node (node (lf 101715631349909) (lf 1080989264223535204) (lf 101715631349909) (lf 101715631349909)) (node (lf 12027736550504384708614) (lf 14227767350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500755045) (lf 1053962166686400570) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342663) (lf 7453178237092054122508) (lf 3342663) (lf 3342663))) (node (node (lf 88521290481808) (lf 1008889885857595416) (lf 88521290481808) (lf 88521290481808)) (node (lf 14966972615) (lf 136354072559706) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 1117024657037197376) (lf 140203907735759) (lf 140203907735759)) (node (lf 3473789) (lf 8781695096670051434518) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548883) (lf 83571943882776) (lf 7010555469509138186272) (lf 548883)) (node (lf 8338730055520019054755) (lf 1116976278525181976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107603027) (lf 136355548954736) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792662171752) (lf 8412724216084984234060) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 80999653353768227677749252) (lf 16107233392) (lf 8781541996272953114686) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 112155286667292) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060489244874) (lf 1035953265466703916) (lf 122060489244874) (lf 122060489244874)) (node (lf 14093884496544902529118) (lf 8855446081551400173658) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10182728842672787832836) (lf 131950724382784) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 175926223028272) (lf 1117010363385823260) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 1144034160575987766) (lf 15772442819) (lf 15772442819)) (node (lf 3326247) (lf 7010429355525432049672) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 918817891967795224) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829174317131) (lf 16643981370) (lf 58829174317131) (lf 58829174317131)) (node (lf 59930565173291) (lf 1144050653250650170) (lf 59930565173291) (lf 59930565173291)) (node (lf 3408225) (lf 6493929535256949604372) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1089541) (lf 229387) (lf 8560054952304818077732) (lf 1089541)) (node (lf 126455515504774) (lf 9371900836136794882072) (lf 126455515504774) (lf 126455515504774)) (node (lf 102762974726246480931749908) (lf 119852807700524) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 679987) (lf 9372062994310682837068) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 125353654517804) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 123151745204252) (lf 1466515) (lf 1466515)) (node (lf 53332690034775) (lf 117653516009526) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 9150612004428334268512) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546404981246148614) (lf 1026937272601968724) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15235342531) (lf 1080989262411497500) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1144050653250650166) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 855785093397463048) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 117657945423896) (lf 4228112411) (lf 4228112411)) (node (lf 8634058124478159274122) (lf 123158993305676) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742797) (lf 981902372551442496) (lf 7315742797) (lf 7315742797)) (node (lf 3162479) (lf 855785094202769428) (lf 3162479) (lf 3162479)))) (node (node (node (lf 13221601413) (lf 136348502523932) (lf 8191246172719034187814) (lf 13221601413)) (node (lf 24741897609229) (lf 8855446045267516456984) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976533143) (lf 1008918473160097836) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 9371954912317672259668) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 123154631229494) (lf 1140957193) (lf 1140957193)) (node (lf 11437260579116744491030) (lf 116553870213148) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025195679) (lf 131948912050230) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 9150639029324633423974) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 1080983766665396314) (lf 1677910025) (lf 1677910025)) (node (lf 15369609413) (lf 14362001452) (lf 15369609413) (lf 15369609413)) (node (lf 135805726941383) (lf 1117009263874179130) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522881) (lf 7010429357724455305228) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 1008889885857513496) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 119861129461846) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 1144037459110920256) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375481) (lf 855785094336987158) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1188963496369373188) (lf 14227767307) (lf 882809992917844030) (lf 1188963496369373188)) (node (lf 7449468967) (lf 442396) (lf 7449468967) (lf 7449468967)) (node (lf 6510256153) (lf 1008923970718318636) (lf 6510256153) (lf 6510256153)) (node (lf 136905775456441) (lf 8855446079352376918102) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 126453166161978) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 1053954470104891420) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338081) (lf 1035944469373550646) (lf 6510338081) (lf 6510338081)) (node (lf 3277083) (lf 855771898385514528) (lf 3277083) (lf 3277083))) (node (node (lf 720660063086346376) (lf 1117019160485757030) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15503843527) (lf 15301640246) (lf 15503843527) (lf 15503843527)) (node (lf 1621361843598311524) (lf 1053965465221333050) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375437) (lf 7453205258689818394636) (lf 3375437) (lf 3375437))) (node (node (lf 1008894837821472912) (lf 1080947480969265176) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16174932173) (lf 128657893703776) (lf 16174932173) (lf 16174932173)) (node (lf 131407411994799) (lf 8412670172889455689804) (lf 131407411994799) (lf 131407411994799)) (node (lf 3383707) (lf 7453205266386399789082) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 963853892201398296) (lf 8781442900588476366880) (lf 1204357)) (node (lf 15369281699) (lf 8265060162915189489688) (lf 15369281699) (lf 15369281699)) (node (lf 14295916739) (lf 4295409708) (lf 14295916739) (lf 14295916739)) (node (lf 16175194345) (lf 9371954907919625748556) (lf 16175194345) (lf 16175194345))) (node (node (lf 918813498284261508) (lf 16644104312) (lf 8781650087062056714310) (lf 918813498284261508)) (node (lf 11215908654132681342992) (lf 123151745122332) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 999919527894007962) (lf 1144039658134208556) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140203773386943) (lf 8855464095949909688410) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108257235091) (lf 981896878281670732) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926222913568) (lf 1053962166686400540) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731139018789) (lf 1144037459110920246) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260715) (lf 7010438362724686807048) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 1008889885857382424) (lf 18143888187405) (lf 18143888187405)) (node (lf 99739700883462732043010058) (lf 14362001472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176133265261412394) (lf 1008918473160097856) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391845) (lf 828747003763834900) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 9328607260) (lf 828755801064947750) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8486466127796380549144) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117112082825364) (lf 136347495383084) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023603) (lf 8855401042256591503444) (lf 2023603) (lf 2023603))) (node (node (lf 1695889) (lf 136348502523948) (lf 1695889) (lf 1695889)) (node (lf 1466517) (lf 139646432886812) (lf 1466517) (lf 1466517)) (node (lf 52232909938767) (lf 126450682773558) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 9150639026026098540640) (lf 3211529) (lf 3211529))) (node (node (lf 118208171532435) (lf 1144030862645379156) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042086981) (lf 1080990361923141660) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365639) (lf 123151745286202) (lf 61029808365639) (lf 61029808365639)) (node (lf 3506491) (lf 8560145008904202862600) (lf 3506491) (lf 3506491))) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (node (lf 51132458639373) (lf 131955086458956) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 1080981565829988416) (lf 7584194605) (lf 7584194605)) (node (lf 3342703) (lf 6493974572352735019030) (lf 3342703) (lf 3342703)))) (node (node (node (lf 73735) (lf 1105964) (lf 7453277332776530870314) (lf 73735)) (node (lf 11068532859376786292772) (lf 8634103130781108699160) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 999917328870719638) (lf 1117004865827602476) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798679) (lf 9150611997831264501844) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 131950724382774) (lf 3288473609) (lf 3288473609)) (node (lf 93696104730988573316399126) (lf 125351036977180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245099679) (lf 963882476215304246) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 9150666053121420951658) (lf 3227925) (lf 3227925))) (node (node (lf 2214797321) (lf 1026943869671735392) (lf 2214797321) (lf 2214797321)) (node (lf 125908377247941) (lf 15435874348) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266394310) (lf 1026938369496236090) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 8191020978444014092300) (lf 3227973) (lf 3227973))) (node (node (lf 35736342732817) (lf 1116976278525018136) (lf 35736342732817) (lf 35736342732817)) (node (lf 7449862223) (lf 131955757547606) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332567638062) (lf 1117018059967332416) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3473785) (lf 1071957876451164182) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 14630469643) (lf 1044939579503476798) (lf 106507)) (node (lf 12819243183) (lf 14227767324) (lf 12819243183) (lf 12819243183)) (node (lf 1549304248285167640) (lf 1117010363385823276) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 136905708339384) (lf 8855464093750886432854) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3422773267) (lf 136348770959418) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705591) (lf 981901273039798300) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101313184) (lf 981902372551442486) (lf 15101313184) (lf 15101313184)) (node (lf 3490077) (lf 101166881873968) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635262088) (lf 1080992562758418538) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1630405) (lf 16643981366) (lf 1630405) (lf 1630405)) (node (lf 136904835916005) (lf 1053967664244621370) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490133) (lf 6494019602851450667020) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 954846689523875864) (lf 2885984291) (lf 2885984291)) (node (lf 1974477) (lf 126459138850916) (lf 1974477) (lf 1974477)) (node (lf 140203773452463) (lf 9150539935839179931724) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539327) (lf 7010528444612839030810) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 83572212072472) (lf 909828290133966874) (lf 286725)) (node (lf 12013838499) (lf 1143997876692008984) (lf 12013838499) (lf 12013838499)) (node (lf 1974497) (lf 128658296356966) (lf 1974497) (lf 1974497)) (node (lf 9372026984762097385646) (lf 8265123241897275113548) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1269899) (lf 15301927012) (lf 1071965575314260038) (lf 1269899)) (node (lf 12819226791) (lf 15435874332) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1053962166686400556) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007675) (lf 8855491115348650704982) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 117656804573248) (lf 12013723795) (lf 12013723795)) (node (lf 12819218590) (lf 1080980466318344220) (lf 12819218590) (lf 12819218590)) (node (lf 15504023779) (lf 1080981565829988406) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 999903578733396030) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 1144046256076603504) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15637995657) (lf 14362001466) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803301) (lf 1117019159478976570) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391835) (lf 8560081960708442816524) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 1035911486239457304) (lf 1044936279357980704) (lf 1204363)) (node (lf 10846928735012479320070) (lf 7896161310237346398232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698569923) (lf 128649974431788) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 9371972922318135263308) (lf 958515) (lf 958515))) (node (node (lf 385041) (lf 17046790270) (lf 385041) (lf 385041)) (node (lf 131953275027600) (lf 139646432804892) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321749) (lf 1117021358502264876) (lf 6510321749) (lf 6510321749)) (node (lf 1148553160883421374) (lf 9150621008329054142554) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14295408773) (lf 1080976070084001868) (lf 14295408773) (lf 14295408773)) (node (lf 6644359235) (lf 1035951066443415580) (lf 6644359235) (lf 6644359235)) (node (lf 125909316706469) (lf 1053968763756265526) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178801) (lf 6493974564656153624584) (lf 3178801) (lf 3178801))) (node (node (lf 10478164982626875768844) (lf 1143997876691763224) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 129207314784459) (lf 15704342592) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857656139978) (lf 981901273039798336) (lf 130857656139978) (lf 130857656139978)) (node (lf 3457383) (lf 828750302298767380) (lf 3457383) (lf 3457383)))) (node (node (node (lf 4630683653) (lf 117657073008668) (lf 909828290939273254) (lf 4630683653)) (node (lf 1053937981793255562) (lf 8265123213309972791320) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6376054807) (lf 128649974513708) (lf 6376054807) (lf 6376054807)) (node (lf 991349) (lf 8855419056655101018196) (lf 991349) (lf 991349))) (node (node (lf 1433735) (lf 112159514787894) (lf 1433735) (lf 1433735)) (node (lf 1351829) (lf 119852807700508) (lf 1351829) (lf 1351829)) (node (lf 69825364418591) (lf 116553870213174) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178765) (lf 9150621013826612281444) (lf 3178765) (lf 3178765))) (node (node (lf 963857191810515078) (lf 1117010364392734806) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11953940565910645915652) (lf 1144046255204073500) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777095) (lf 981896874993221690) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309887) (lf 5682263784414951669772) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 83566507950104) (lf 10671579287) (lf 10671579287)) (node (lf 12249124504285601103884) (lf 123159530176596) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856929895) (lf 1053962166686400576) (lf 62129856929895) (lf 62129856929895)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 475147) (lf 855785096081817648) (lf 1237127)) (node (lf 3288719399) (lf 8855473066865280729112) (lf 3288719399) (lf 3288719399)) (node (lf 6510272597) (lf 1026937269984591916) (lf 6510272597) (lf 6510272597)) (node (lf 16712130775) (lf 9150666041026793046100) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 9328656442) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 139646432968732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8265145767599913156766) (lf 1080976068271767606) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227927) (lf 666609718919331852) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349911) (lf 1053967666190827620) (lf 101715631349911) (lf 101715631349911)) (node (lf 1630279) (lf 475190) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1008926169741606970) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 6272586616372495335436) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 954846689523843096) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13893198023) (lf 126458467762266) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 1144040757645852736) (lf 132507192090831) (lf 132507192090831)) (node (lf 3391869) (lf 7453376400973216923670) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286731) (lf 10201686040) (lf 828753601639006240) (lf 286731)) (node (lf 15235080355) (lf 1026904284635594776) (lf 15235080355) (lf 15235080355)) (node (lf 1080987069697327248) (lf 131957099724906) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 62129856946225) (lf 8855419052257054507084) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 42333143965709) (lf 15436177510) (lf 8191237178713918963774) (lf 42333143965709)) (node (lf 1450033) (lf 17046683676) (lf 1450033) (lf 1450033)) (node (lf 104576584816600607743361050) (lf 1053965465221333036) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1711434936395595868) (lf 8412724223781565628506) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 7748434236364146507923) (lf 125353654517824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650795946142) (lf 1008923970718318620) (lf 139650795946142) (lf 139650795946142)) (node (lf 15772475619) (lf 1026940568519524406) (lf 15772475619) (lf 15772475619)) (node (lf 3227943) (lf 5534689829625983565832) (lf 3227943) (lf 3227943))) (node (node (lf 119857371897994) (lf 83566507819032) (lf 119857371897994) (lf 119857371897994)) (node (lf 127556637982856) (lf 15435874362) (lf 127556637982856) (lf 127556637982856)) (node (lf 1117024664621465828) (lf 1144042956669141050) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162463) (lf 7453340366678639755276) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597587) (lf 1080947482513244184) (lf 8781505950983259668512) (lf 1597587)) (node (lf 95668720124038) (lf 8634031073187070640152) (lf 95668720124038) (lf 95668720124038)) (node (lf 5704933445) (lf 4295442476) (lf 5704933445) (lf 5704933445)) (node (lf 974899) (lf 9371999943915899535436) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 116557561364524) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 116553870131228) (lf 3959873587) (lf 3959873587)) (node (lf 6241820701) (lf 1144050653250650156) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 9372063002007264231514) (lf 3318163) (lf 3318163))) (node (node (lf 47832447000599) (lf 963886877818667092) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235326147) (lf 1144037459110920220) (lf 15235326147) (lf 15235326147)) (node (lf 1044961022799544484) (lf 1080992560946430006) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408183) (lf 7453250292487068925960) (lf 3408183) (lf 3408183))) (node (node (lf 4228128799) (lf 10201071640) (lf 4228128799) (lf 4228128799)) (node (lf 8043708269824413548682) (lf 116561923440716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1071985919098699946) (lf 1080980466318344256) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3391851) (lf 7453250299084138692628) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221568645) (lf 126452897726492) (lf 7305766428382346068006) (lf 13221568645)) (node (lf 26941055131685) (lf 8412724187497681911832) (lf 26941055131685) (lf 26941055131685)) (node (lf 122609976631447) (lf 954875276826345516) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 8634085149367948017748) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 117656804573238) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 136347495383068) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195735) (lf 125351036977206) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 9150666049822886068324) (lf 3211535) (lf 3211535))) (node (node (lf 1677910037) (lf 1026940571136852058) (lf 1677910037) (lf 1677910037)) (node (lf 117111747289283) (lf 524332) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 981901273039798330) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440961) (lf 6272559594774731063308) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 954846689523761176) (lf 14966579351) (lf 14966579351)) (node (lf 112713499443340) (lf 131955623329876) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826438324327) (lf 1035951066443415616) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424627) (lf 7305703369191469744150) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9739988966106397196292) (lf 1138752) (lf 8560145030894435418160) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 9371999915328597213208) (lf 4228243499) (lf 4228243499)) (node (lf 6510272537) (lf 1117009263874179116) (lf 6510272537) (lf 6510272537)) (node (lf 1144050661371723990) (lf 8855419057754612645974) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 11879587985) (lf 119856096297018) (lf 11879587985) (lf 11879587985)) (node (lf 35738356244535) (lf 1008918473160097820) (lf 35738356244535) (lf 35738356244535)) (node (lf 9371950412022486253726) (lf 981901273039798326) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162395) (lf 792721503199559712) (lf 3162395) (lf 3162395))) (node (node (lf 101715094446217) (lf 1144039659006836836) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027736550504854511622) (lf 14362001462) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 66528037642343) (lf 1080983764853276730) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162443) (lf 6272613637970259607564) (lf 3162443) (lf 3162443))) (node (node (lf 1008894837821472912) (lf 1026904284635512856) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16040714439) (lf 139652607492186) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 1144050653250650176) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506557) (lf 6272613645666841002010) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548899) (lf 918817895927611416) (lf 7231916398394055458848) (lf 548899)) (node (lf 1351717) (lf 1143997876692058136) (lf 1351717) (lf 1351717)) (node (lf 6107619411) (lf 139654083887216) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 8486511192379956658252) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81000833945388945089052676) (lf 16107044875) (lf 8560289153779092930622) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 116553870049308) (lf 62126769446957) (lf 62126769446957)) (node (lf 122060489244826) (lf 1053967664244621356) (lf 122060489244826) (lf 122060489244826)) (node (lf 14093884496544902529086) (lf 9150593986731289870426) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83418980732527781374738436) (lf 136348770959424) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028256) (lf 1008926169741606940) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 1026943867054456886) (lf 15772442787) (lf 15772442787)) (node (lf 3162411) (lf 5903633718300100444168) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 954846689523630104) (lf 18143888236557) (lf 18143888236557)) (node (lf 50032947060803) (lf 17046683706) (lf 50032947060803) (lf 50032947060803)) (node (lf 61030076604459) (lf 954875276826345536) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 828744804740546580) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 1138716) (lf 7010555471708161441828) (lf 872488965)) (node (lf 1035923583015338118) (lf 8043744270026546003992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117112149942421) (lf 125351036928044) (lf 117112149942421) (lf 117112149942421)) (node (lf 111830139851395718072385586) (lf 8265105231896812109908) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1187975) (lf 126453166161964) (lf 1187975) (lf 1187975)) (node (lf 1515699) (lf 125351036895260) (lf 1515699) (lf 1515699)) (node (lf 69825498701915) (lf 119852807700534) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 9371972933313251541088) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279848181766) (lf 1053958870366240852) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161633475) (lf 1117018059967332380) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 116553870213178) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391803) (lf 999900281473581064) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 119856968712216) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 125358016593996) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 1008923970718318656) (lf 7315742765) (lf 7315742765)) (node (lf 3244399) (lf 7453340371076686266388) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074183301) (lf 136348770959388) (lf 8560289140584953397286) (lf 11074183301)) (node (lf 59926403964965) (lf 9150593950447406153752) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804653068439) (lf 1026932871938015276) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 8486529211176512684116) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214731789) (lf 125353654517814) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 117653516058652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140202833862871) (lf 136347495432246) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326223) (lf 9371999958209550696550) (lf 3326223) (lf 3326223))) (node (node (lf 18143619751945) (lf 1117012563415990362) (lf 18143619751945) (lf 18143619751945)) (node (lf 15369674949) (lf 14630469676) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 1144030862041055290) (lf 135805726941351) (lf 135805726941351)) (node (lf 3547567) (lf 7231790286609372577804) (lf 3547567) (lf 3547567))) (node (node (lf 35736342749213) (lf 1026904284635430936) (lf 35736342749213) (lf 35736342749213)) (node (lf 7449731147) (lf 123159664394326) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 1035953265466703936) (lf 69826438291503) (lf 69826438291503)) (node (lf 3408249) (lf 891813891356016662) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188963496839159814) (lf 14228217940) (lf 891817192172601406) (lf 1188963496839159814)) (node (lf 7449600047) (lf 475164) (lf 7449600047) (lf 7449600047)) (node (lf 8120868889) (lf 1026938369496236076) (lf 8120868889) (lf 8120868889)) (node (lf 16712122600) (lf 9150593984532266614870) (lf 16712122600) (lf 16712122600))) (node (node (lf 1543675923) (lf 128652189450298) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 1080976068271767580) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321697) (lf 1053958868151468086) (lf 6510321697) (lf 6510321697)) (node (lf 3293467) (lf 1044923082332766240) (lf 3293467) (lf 3293467))) (node (node (lf 828750302635278484) (lf 1144040758250029158) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15503909063) (lf 15435874358) (lf 15503909063) (lf 15503909063)) (node (lf 1621361844068098150) (lf 1117015860944044090) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457357) (lf 7010501415318493364236) (lf 3457357) (lf 3457357))) (node (node (lf 123156108083344) (lf 1116976278525100056) (lf 123156108083344) (lf 123156108083344)) (node (lf 1843407) (lf 131956428636256) (lf 1843407) (lf 1843407)) (node (lf 140203773485263) (lf 8486457149184428113996) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408255) (lf 828753601236353050) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335429) (lf 981868290710913048) (lf 855785095008075808) (lf 1335429)) (node (lf 15369281669) (lf 8412634115505134338072) (lf 15369281669) (lf 15369281669)) (node (lf 14295916691) (lf 112155286749228) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074417) (lf 8486529206778466173004) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 112159850864778) (lf 16643981323) (lf 8781695136252470034526) (lf 112159850864778)) (node (lf 11216124826914795126800) (lf 125351036813340) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510321755) (lf 1053968763756265516) (lf 6510321755) (lf 6510321755)) (node (lf 140204243271902) (lf 9150612001129799385178) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14295408787) (lf 1026932874555457612) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1080983764853276700) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 1035953265466703926) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 8191029983444245594120) (lf 3309867) (lf 3309867))) (node (node (lf 10477894764999764770828) (lf 1026904284635299864) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291179273090748661770) (lf 14630469696) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288167125515646877738) (lf 1053954470104891456) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424613) (lf 7010456383720266088468) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 9328656412) (lf 828759099599880230) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8634040080386325397528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112082825364) (lf 139646432919596) (lf 117112082825364) (lf 117112082825364)) (node (lf 1859795) (lf 9150548947436481200212) (lf 1859795) (lf 1859795))) (node (node (lf 1302667) (lf 136348770959404) (lf 1302667) (lf 1302667)) (node (lf 12013838485) (lf 4295442460) (lf 12013838485) (lf 12013838485)) (node (lf 69825364451415) (lf 131948912001078) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227913) (lf 9371999954911015813216) (lf 3227913) (lf 3227913))) (node (node (lf 711652314142883974) (lf 1008923973604081750) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 55530505150469) (lf 1117019159478976540) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808136231) (lf 125351036977210) (lf 61029808136231) (lf 61029808136231)) (node (lf 3522875) (lf 8781505937789120135176) (lf 3522875) (lf 3522875))) (node (node (lf 10805829787) (lf 128653061865496) (lf 10805829787) (lf 10805829787)) (node (lf 59928551661581) (lf 136353133035596) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 1117010363385823296) (lf 7315693645) (lf 7315693645)) (node (lf 3375473) (lf 828750302432985110) (lf 3375473) (lf 3375473)))) (node (node (node (lf 188423) (lf 1138732) (lf 8560081977201117233194) (lf 188423)) (node (lf 11068532857727317475340) (lf 8855464059666025971736) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1108007568553951382) (lf 1144026463994478636) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 9371972926716181774420) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 136348502523958) (lf 3288604689) (lf 3288604689)) (node (lf 16711622809) (lf 126450682822684) (lf 16711622809) (lf 16711622809)) (node (lf 140202699612367) (lf 981896874993221686) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277077) (lf 9372026982006338224234) (lf 3277077) (lf 3277077))) (node (node (lf 88520954929301) (lf 1035951068926492768) (lf 88520954929301) (lf 88520954929301)) (node (lf 117111747289221) (lf 15704342572) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266394278) (lf 1053959967663112250) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260741) (lf 8559955859918876213260) (lf 3260741) (lf 3260741))) (node (node (lf 53330676293661) (lf 1143997876691894296) (lf 53330676293661) (lf 53330676293661)) (node (lf 1695947) (lf 136353804124246) (lf 1695947) (lf 1695947)) (node (lf 110621361578709332299202606) (lf 1144039658134208576) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3539321) (lf 7305766419586253045782) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 14630871130) (lf 1071961177267748926) (lf 221195)) (node (lf 16040468655) (lf 14362001436) (lf 16040468655) (lf 16040468655)) (node (lf 1549304248956272664) (lf 1144031961552699436) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16712007864) (lf 9150611998930776129622) (lf 16712007864) (lf 16712007864))) (node (node (lf 10134659219) (lf 139647037456442) (lf 10134659219) (lf 10134659219)) (node (lf 69823216705567) (lf 1008922871206674460) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 1008923970718318646) (lf 1859683) (lf 1859683)) (node (lf 3522845) (lf 855780694075883568) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 1117021359509012586) (lf 1269787) (lf 1269787)) (node (lf 15637995717) (lf 17046683702) (lf 15637995717) (lf 15637995717)) (node (lf 15638257893) (lf 1080989262411497530) (lf 15638257893) (lf 15638257893)) (node (lf 3178841) (lf 7010528436916257636364) (lf 3178841) (lf 3178841))) (node (node (lf 3422855203) (lf 963853888912834584) (lf 3422855203) (lf 3422855203)) (node (lf 1679505) (lf 128658162139236) (lf 1679505) (lf 1679505)) (node (lf 9372026984762366017742) (lf 9371900864724097204300) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 9328361479) (lf 7010555466210603302938) (lf 9328361479) (lf 9328361479)))))) (node (node (node (node (node (lf 548869) (lf 10200743943) (lf 7453340374375221149722) (lf 548869)) (node (lf 15235063971) (lf 918817891968090136) (lf 15235063971) (lf 15235063971)) (node (lf 1843345) (lf 131956831289446) (lf 1843345) (lf 1843345)) (node (lf 9372022478413690945710) (lf 8412697194487219961932) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1400971) (lf 15301959780) (lf 999910180299456586) (lf 1400971)) (node (lf 16040452263) (lf 15704342556) (lf 16040452263) (lf 16040452263)) (node (lf 50033349713947) (lf 1080983764853276716) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007725) (lf 9150666042126304673878) (lf 1007725) (lf 1007725))) (node (node (lf 14161207443) (lf 117657073008704) (lf 14161207443) (lf 14161207443)) (node (lf 17047216302) (lf 1117009263874179100) (lf 17047216302) (lf 17047216302)) (node (lf 15772459235) (lf 1117010363385823286) (lf 15772459235) (lf 15772459235)) (node (lf 3195173) (lf 1044939575409836094) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897410068490) (lf 1144050654123114616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1908933) (lf 14630469690) (lf 1908933) (lf 1908933)) (node (lf 16175145189) (lf 1144040757645852730) (lf 16175145189) (lf 16175145189)) (node (lf 3440987) (lf 855785093665898508) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 1035911486507892760) (lf 1071957877122252832) (lf 1335435)) (node (lf 10847144907794593103878) (lf 8043735262827291246616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698569875) (lf 131948911968300) (lf 14698569875) (lf 14698569875)) (node (lf 1007735) (lf 9371981929517390020684) (lf 1007735) (lf 1007735))) (node (node (lf 647185) (lf 9328574508) (lf 647185) (lf 647185)) (node (lf 131953275027600) (lf 3892756508) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510321741) (lf 1144042956669141036) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 8855491117547673960538) (lf 3187075) (lf 3187075))) (node (node (lf 954846693886673028) (lf 1117004866834595916) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13356277955) (lf 1053965465221333020) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1080990361923141686) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244337) (lf 828750301493461000) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 10200907800) (lf 1302559) (lf 1302559)) (node (lf 129206509461699) (lf 16107044928) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139946) (lf 1008922871206674496) (lf 130857656139946) (lf 130857656139946)) (node (lf 3309929) (lf 7010483405318030360596) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9463472261) (lf 119856096296988) (lf 999900283486847014) (lf 9463472261)) (node (lf 128654538793098) (lf 8634058094784834912280) (lf 128654538793098) (lf 128654538793098)) (node (lf 5839052823) (lf 131948912050220) (lf 5839052823) (lf 5839052823)) (node (lf 958565) (lf 9150566961834990714964) (lf 958565) (lf 958565))) (node (node (lf 1695879) (lf 116557292929078) (lf 1695879) (lf 1695879)) (node (lf 101167016476820) (lf 123151745237020) (lf 101167016476820) (lf 101167016476820)) (node (lf 105784551419033653416149022) (lf 117653516058678) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195149) (lf 8855491123045232099428) (lf 3195149) (lf 3195149))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 11953940565911115702276) (lf 1144050653250650140) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 131407277777063) (lf 1053954470104891450) (lf 131407277777063) (lf 131407277777063)) (node (lf 3350935) (lf 5903624713299868942348) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 83566776385560) (lf 12819095707) (lf 12819095707)) (node (lf 13758980293) (lf 125358553464916) (lf 13758980293) (lf 13758980293)) (node (lf 69826572574827) (lf 1117012562409111616) (lf 69826572574827) (lf 69826572574827)) (node (lf 3539313) (lf 8560036930209727168534) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 1138746) (lf 1044936280431722544) (lf 1368199)) (node (lf 4228259887) (lf 9150620972045170425880) (lf 4228259887) (lf 4228259887)) (node (lf 8120885333) (lf 1035944469373550636) (lf 8120885333) (lf 8120885333)) (node (lf 17114783975) (lf 8265123247394833252438) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805715081) (lf 112159514787898) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957843482) (lf 954875276826345500) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9371954918371161194654) (lf 1117004865827602486) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277079) (lf 720652914045222924) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462601) (lf 1053967666459263076) (lf 101715094462601) (lf 101715094462601)) (node (lf 12027664488512300269574) (lf 524342) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1026940568519524410) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 828747003226963980) (lf 3260743) (lf 3260743))) (node (node (lf 123705863954585) (lf 963853888912801816) (lf 123705863954585) (lf 123705863954585)) (node (lf 14966972619) (lf 128657491050586) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 1080992560946430016) (lf 132507192090799) (lf 132507192090799)) (node (lf 3416479) (lf 8560181045397803286550) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548875) (lf 83571943850008) (lf 828755800662294560) (lf 548875)) (node (lf 12013887651) (lf 1035911484024553496) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 136355146301546) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 9150566957436944203852) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42334217707533) (lf 15704612970) (lf 8191246185913173721150) (lf 42334217707533)) (node (lf 35737416622125) (lf 3892674588) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066955) (lf 1080987063388209196) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 8486511200076538052698) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 126453166161984) (lf 1220629) (lf 1220629)) (node (lf 139650795946142) (lf 1026938369496236060) (lf 139650795946142) (lf 139650795946142)) (node (lf 15504007363) (lf 1035947767908483126) (lf 15504007363) (lf 15504007363)) (node (lf 3260711) (lf 5903624711100845686792) (lf 3260711) (lf 3260711))) (node (node (lf 119857170497674) (lf 83566776254488) (lf 119857170497674) (lf 119857170497674)) (node (lf 1663051) (lf 15704342586) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 1117024657037197370) (lf 1925227) (lf 1925227)) (node (lf 3277151) (lf 8191210129628363997196) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 828753601907441700) (lf 1597603)) (node (lf 1035923583015338118) (lf 8855392002071987912728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995625029) (lf 112155286781996) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007715) (lf 9150666036628746534988) (lf 1007715) (lf 1007715))) (node (node (lf 647215) (lf 119856096297004) (lf 647215) (lf 647215)) (node (lf 3691405331) (lf 117653515976732) (lf 3691405331) (lf 3691405331)) (node (lf 6241755165) (lf 4295442486) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 8486529217773582450784) (lf 3350935) (lf 3350935))) (node (node (lf 84022336846697872777953286) (lf 981901276328181844) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624729795) (lf 1035953265466703900) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 1117024657037197366) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424567) (lf 7010555456314998652936) (lf 3424567) (lf 3424567))) (node (node (lf 6375612447) (lf 112160387203096) (lf 6375612447) (lf 6375612447)) (node (lf 8634004080183119200394) (lf 117661435084876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194667) (lf 1117009263874179136) (lf 7584194667) (lf 7584194667)) (node (lf 3441003) (lf 7010555462912068419604) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 128652189450268) (lf 8560145025396877279270) (lf 10000375941)) (node (lf 26941055131661) (lf 8486511163792654336024) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211661586583) (lf 963882476215304236) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 8855446078252865290324) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 117657073008694) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161703) (lf 139646432919580) (lf 65425170161703) (lf 65425170161703)) (node (lf 123710025195727) (lf 126450682822710) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244303) (lf 9372063007504822370404) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 1035947770391609434) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182403) (lf 13690830892) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 1008922871206674490) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473729) (lf 6493920523659648335884) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 963853888912719896) (lf 14966841503) (lf 14966841503)) (node (lf 1695823) (lf 136353669906516) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 1053965465221333056) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539315) (lf 8191147084731138834454) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9739988966106397196292) (lf 13691347020) (lf 8781505959779352690736) (lf 9739988966106397196292)) (node (lf 7449468971) (lf 9150666008041444212760) (lf 7449468971) (lf 7449468971)) (node (lf 8120885273) (lf 1144030862041055276) (lf 8120885273) (lf 8120885273)) (node (lf 2039929) (lf 9150566962934502342742) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 123154631229498) (lf 1319057) (lf 1319057)) (node (lf 35738356244527) (lf 1026932871938015260) (lf 35738356244527) (lf 35738356244527)) (node (lf 1843297) (lf 1008922871206674486) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 792721503602212896) (lf 3195163) (lf 3195163))) (node (node (lf 101715631349897) (lf 1053968765970890854) (lf 101715631349897) (lf 101715631349897)) (node (lf 98531217821735768159698950) (lf 14630469686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 1117012562409111610) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195211) (lf 828750301761896460) (lf 3195211) (lf 3195211))) (node (node (lf 123156108132504) (lf 1035911484024471576) (lf 123156108132504) (lf 123156108132504)) (node (lf 16040845519) (lf 125359358771296) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485287) (lf 8043735291414593568844) (lf 140203773485287) (lf 140203773485287)) (node (lf 3539325) (lf 828750302701420570) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 918817896196046872) (lf 7305703374689027883040) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 7896125281440327368728) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 14430150867) (lf 139654620758136) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171696) (lf 8634085144969901506636) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 81000834017446539126980612) (lf 16107266160) (lf 8781695118660283990078) (lf 81000834017446539126980612)) (node (lf 62125695672337) (lf 117653515894812) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060489179290) (lf 1080989262411497516) (lf 122060489179290) (lf 122060489179290)) (node (lf 14093884496544902398014) (lf 8486529214475047567450) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10182981044251920580612) (lf 139647305891904) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187619047604256) (lf 1026940568519524380) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8634112179769926238370) (lf 1035951066443415606) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195179) (lf 6493929528659879837704) (lf 3195179) (lf 3195179))) (node (node (lf 51129505521691) (lf 963853888912588824) (lf 51129505521691) (lf 51129505521691)) (node (lf 58829979623499) (lf 13690830912) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 963882476215304256) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3514795) (lf 7010438369321756573716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 9328492572) (lf 8560081973902582349860) (lf 1409359877)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 14295908548) (lf 128649974464556) (lf 14295908548) (lf 14295908548)) (node (lf 2023651) (lf 8412679184486756958292) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 128652189450284) (lf 1302673) (lf 1302673)) (node (lf 12416606357) (lf 131948911968284) (lf 12416606357) (lf 12416606357)) (node (lf 69825498701911) (lf 123151745237046) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 8855473106447699329120) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 1080980468130512980) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 1144039658134208540) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 117653516058682) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440955) (lf 1044936277747367944) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 123155503644696) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 126457528238156) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194661) (lf 1026938369496236096) (lf 7584194661) (lf 7584194661)) (node (lf 3285391) (lf 8191210134026410508308) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 139647037456412) (lf 8781650069469870669862) (lf 13221666949)) (node (lf 59926403964941) (lf 9371954879332323426328) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116066455) (lf 1053954470104891436) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 8634103163766457532500) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 128652189450294) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 119852807749660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862815) (lf 139646432968758) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 9150666050922397696102) (lf 3178773) (lf 3178773))) (node (node (lf 2214797333) (lf 1117012563684425818) (lf 2214797333) (lf 2214797333)) (node (lf 14295801989) (lf 15033172012) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 981902372551442490) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 7305577262904345001996) (lf 3178821) (lf 3178821))) (node (node (lf 35736342732825) (lf 1035911484024389656) (lf 35736342732825) (lf 35736342732825)) (node (lf 6375989319) (lf 125358687682646) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567834670) (lf 1053967664244621376) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3424633) (lf 999900282413105174) (lf 3424633) (lf 3424633)))) (node (node (node (lf 684626317392527492) (lf 14362402902) (lf 909831590682116158) (lf 684626317392527492)) (node (lf 11879702699) (lf 524316) (lf 11879702699) (lf 11879702699)) (node (lf 8120967193) (lf 1035945568885194796) (lf 8120967193) (lf 8120967193)) (node (lf 136905708339384) (lf 9371954913417183887446) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1812111379) (lf 131950724382778) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956079) (lf 1117004865827602460) (lf 69823350956079) (lf 69823350956079)) (node (lf 1585320401457348640) (lf 1117009263874179126) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375389) (lf 101166210785318) (lf 3375389) (lf 3375389))) (node (node (lf 828746454143238280) (lf 1144040758518464614) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 127008023044291) (lf 15704342582) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621361844068098148) (lf 1144037459110920250) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490125) (lf 8560027917512914272268) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 1143997876691976216) (lf 1335331) (lf 1335331)) (node (lf 1974479) (lf 136354475212896) (lf 1974479) (lf 1974479)) (node (lf 140203773485231) (lf 8634031101774372962380) (lf 140203773485231) (lf 140203773485231)) (node (lf 3441023) (lf 6494019610548032061466) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597573) (lf 981868290979348504) (lf 891813892027105312) (lf 1597573)) (node (lf 125355399856260) (lf 8633995044390051610648) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698602707) (lf 116553870131244) (lf 14698602707) (lf 14698602707)) (node (lf 16175194289) (lf 8634103159368411021388) (lf 16175194289) (lf 16175194289))) (node (node (lf 112159649513604) (lf 16644137080) (lf 112159649513604) (lf 112159649513604)) (node (lf 11216124835161333678096) (lf 128649974349852) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6241869909) (lf 1080990361923141676) (lf 6241869909) (lf 6241869909)) (node (lf 140204243271870) (lf 9371972930014716657754) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10268876933) (lf 1035940073541779532) (lf 10268876933) (lf 10268876933)) (node (lf 4765294659) (lf 1117012562409111580) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1053967664244621366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 828747002958528520) (lf 3375405) (lf 3375405))) (node (node (lf 10478164982626875818004) (lf 1035911484024258584) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 99740291233317385788735498) (lf 15033172032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 1117004865827602496) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457381) (lf 7453178241490100633620) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 112159514787868) (lf 855785095410728998) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 8855401009271242670104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14295793812) (lf 116553870213164) (lf 14295793812) (lf 14295793812)) (node (lf 1859763) (lf 9371909876321398472788) (lf 1859763) (lf 1859763))) (node (node (lf 1433739) (lf 139647305891884) (lf 1433739) (lf 1433739)) (node (lf 1515685) (lf 112155286781980) (lf 1515685) (lf 1515685)) (node (lf 69825364451407) (lf 136347495383094) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 9150666047623862812768) (lf 3260681) (lf 3260681))) (node (node (lf 7895918115861830975622) (lf 1026938371845161046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11953940565911115702338) (lf 1080992560946429980) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 108203214782563847118798886) (lf 126450682822714) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162431) (lf 8191246156226359771144) (lf 3162431) (lf 3162431))) (node (node (lf 10805829783) (lf 131951596797976) (lf 10805829783) (lf 10805829783)) (node (lf 12249124504285601153092) (lf 139651667968076) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315693613) (lf 1144031961552699456) (lf 7315693613) (lf 7315693613)) (node (lf 3408241) (lf 7010483406417541988374) (lf 3408241) (lf 3408241)))) (node (node (node (lf 319495) (lf 1105974) (lf 855785095679164458) (lf 319495)) (node (lf 11068532859376786243596) (lf 9150611964845915668504) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1108003719927611542) (lf 963886874261880876) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986667575) (lf 8855473099850629562452) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 136348770959414) (lf 9731940489) (lf 9731940489)) (node (lf 16644513944) (lf 128649974513692) (lf 16644513944) (lf 16644513944)) (node (lf 140202699612319) (lf 1008918473160097846) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326229) (lf 9372063010803357253738) (lf 3326229) (lf 3326229))) (node (node (lf 84122774184073) (lf 1053965467436007520) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311429) (lf 16107044908) (lf 125907840311429) (lf 125907840311429)) (node (lf 8781695141208057757862) (lf 1080981565829988410) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3342661) (lf 8781316788803793485836) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293657) (lf 83566776467480) (lf 53330676293657) (lf 53330676293657)) (node (lf 1695943) (lf 139652339056726) (lf 1695943) (lf 1695943)) (node (lf 110621361574202983892762670) (lf 1053968763756265536) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3187075) (lf 8191210135125922136086) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 15033171975) (lf 909834889216999492) (lf 352267)) (node (lf 11745452199) (lf 14630469660) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 1008926169741606956) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 9371972927815693402198) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 139647305891898) (lf 10403094675) (lf 10403094675)) (node (lf 96111964126363120197550110) (lf 1026937269984591900) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1026938369496236086) (lf 6913040483) (lf 6913040483)) (node (lf 3178785) (lf 104465953628222) (lf 3178785) (lf 3178785))) (node (node (lf 50029859676187) (lf 1117021359777448042) (lf 50029859676187) (lf 50029859676187)) (node (lf 13356277897) (lf 524346) (lf 13356277897) (lf 13356277897)) (node (lf 136905372803303) (lf 1117018059967332410) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277145) (lf 7453250294686092181516) (lf 3277145) (lf 3277145))) (node (node (lf 2886000675) (lf 981868287690752024) (lf 2886000675) (lf 2886000675)) (node (lf 16175079629) (lf 131956697071716) (lf 16175079629) (lf 16175079629)) (node (lf 9372026984762366017710) (lf 8412679180088710447180) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 9328607239) (lf 8560081968405024210970) (lf 9328607239) (lf 9328607239)))))))
set_option maxRecDepth 524288 in
private def p31774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47963b086b88f8f1f1c3aa87530635478e19186aaa2cf459c058513b84d644ea8f0c0f122d1477e3b1876f8fc21dba8b4c08704ee033a1d8c08907611b2e02d80b10d961f7c35c8071000a44fa265c69109951d96058916902611b3e05886cb0d9e1f7c3e886b90eca01bc0038366876702241d951dd980e30342e68c14a3b7019c13c80cea3af06cc03e91d6a3b30b348a651d781f24756166918aa3a7146410f51d1806a025a8e7c0db07a20b428e6c0db07ae14e416851cb81621b3c35e80708dab1b5405851c98d220c0a8e3c05b029e04c2355c595073d0b4602d86aa85970b4416590c8a38b1b2c058513fa27e089a8dcd1b901611f2e3f387cb0c69470e1788b6480db016c01c806ca3831af439351bf829e0364132914ca37b016c01d806ea2df0c4414f514d80b645bc3c88711044a0044002914ca2df016c36086e922dd459e8b38228a3770bc465a51b98da21d0e3db8742a36f18841525155802e02c48aa86a88e3b1e4438e424b810e092a3adc7d10eb546d607e918c8ed71d1c3b5461d8c3a0aa237ac7910de91b1636280b08d9b1b3405851b380b6034c049806f23631af436451af81f204ba11dc2e1047546b624e84150966122a8d5c4b31d6944be033912ea33b19148ce51a985e20c4a8d3c7f50e6b1f9c39a51818106038c8c051a58fae1d328d1c27904594686338919f8d1a1f543f387e4a2db02dc061916ca25f09e4897519d8c9a19c28cdc7f50f0b1f9c3c251258dca1c62399c7330fe644923ebc7d90fad1b4e36980b08ef31f9c3bc519986261ade35b87328d2f195c25b8696a32f15ac8615195855a0bec172519381c244d23f8c7f30fe2448236cc6d90fc21aea8c8c3e3019d463e06f8708a31b01940e5813c8e2f02c48aa87168e2b1f7c38a470d8fa21c3235ec7d10d79462e02e80b122d204da8c4c7f30e6544e6065830e8d8f1f84363429da2720a72864c6350d1a43243e45187a3061a5a8c2c6452242460e34690c90fe11e668588798a303014404c517380fe017c0ff9173047a1c2c8bfc7e10e2d459e8b3870ca2fb017c8b9517b8352065405880950d8b1b2c3ef86c4a2c7035c12c829c8e13020c02380988d5f171c64f46ad8ed602c435786d48d4f1c2438886a70d5a1ae43b49162a2f31b3c05846ab81621b2c36786a70d561ae43b29163a2c601c28bbc7d10ec945d638887910ed145ce0ff8226a2e30c8c224836ea2df01b4001812ea2db012403b516b81120f740675165a2ca02c2372c7d10dc945a637291678fa21b3a8b2c6d10a9204ba394c6ad0e51458e0038368a26b020c89a46e18fbe1b828b0c05d007203640a7915f80da44de05891370d711bce3db86f2a2934524384515d836204ba8adc7df0e11456603180768ddf1f84377424b8406092a3b0c7df0ec1455e05886ef22ab1f8436651538dfe078a0c6c0850319454605b82a0a29f03f409e46e78dce1edc387514d825e01b48a5c6e122931f7c35c51478e0245163f086d8a27b021c89e50f1811243c28a1c6ad0e2145063fa87ad8fce1eb289fc71101621ab4369513d8502091a0c8c085032144ee0ff82248323040c0c8513981621c9489bc7df0d9544d60278098a26702dc05c830ea263019c142912f840208b23e1c6150d671acc3e1512d86aa10da859c08503210c2632690b2860f0c240648306a25717a434f473186a210da35ac6b50e6144a6105820d0c85449e2c18674a24b1d2418a51238302067a890c64d22291ac63eb86b10e9a0c4a88fc0cd09d5445e34684f7222e1f92102c20500611ade35b8748a23b196434b511b862a0b5c88cc7490e571fcc39551178fce1e4a88ac67f0d2d444e09682d68f9b1f3431a51118cc21a7a887c78b0f2e1cea3c1c7f30f0515fe2bf8674a21b03b4150510b8b1619d2884c1811539441e358872f05ad1e1e24586350f0e1f643e64517805600b428b51058502090a881c27f0489440633f86930c261fc43f987bca1ff080c12150fd88a6112c08650fb80c603a403b4461865e118287cc08907ca0cbc1d950f78e121f7c39250f587d6073422984e48e7f1f7c39f41ed8176032c0f650f38ece15263db86e68a8315042a48642840f1a343ce87d90fd1081610282070c8543c61f383b2a1df01a433a86630cca0de2876c0e7037e058c0f550eb87de033a874c1010851439e31b863d08b943961f090e383861392870c6630cf5437e15e8642a1bb039c0df816303d9436e073806302de01da3c6c7df0f1943660ae80fd024d07d605a80c303e107be0fa80b703dd435e3308678a1ab03240f8446181120f941d6445b88c218e422d50d386f6116a273c0890652434a271c4e70196138a869c3c707ba0eb2868c68d06261f943f3874aa19f087410d8030a19b128434183970b66432e244868d0f0643263f987e2a18f0a0c12350c58412090a861c6450ce2147c860c7d50f371f9c3cd50bf8d0612842e0825b217b1a3439187c50fd542ee34184a1072e123285cc557046942de24e848aa16b0fd420380cea16719c434a87d321631fcc3f850af8c7a18e42b0855b050e08b2727d0af1c9e119c73950af88d611c471d50ad8836107401850ab96be16d460650a98b760a5430c50a78d0a0ab417682e2846b082413f8234a14b127434184b3082a1222851c5b9094e0efa850c46b173d427e14a85bb04b5) (ReplayFast.packedGroup 6 0x4da17fc26706220bfa946c03b2517036c03852898a1a1692943c0d7076e010404b46c581ae0edc02086c49f6b47940374f8da00e3ed40cc8f8ca50b011c04d528384fa187c1f18600a5030714081818a8c071434301527f8212062a93ec1b7059a04ba93dc41f099a124a93cc17b027949de07f9275837a062a939c18b031a042c249518584d607fc17082cd230949c62228136a4d3032493451fb8a2a47ea2a9c27d24cd15362a685530c8549be34784eca4db051c07681eaa4d703240f5526981e2499e30f82a886670ccc19886428e2f01fc13682e10e2d49968a48226a35f0b348d786e70449498e20b8436a24b449411f52618bd61a728a8c0c922a146de07891b6a4bf0fac1bc525d80ca072c067525b806a01ba92cc4f903e5495e33484d50d4149560379253a3620252928c1cd0279493e88c8312a49b17d434e524b8b56213a924c01b22b1491e2838528a48b178c2d4416d809205b2921c16721f5187613e861ca18f0194863524184de45e291fc6b900dd48f60e78304a47709ec0e791eaa473073c87552378a1a16aa91ac4170e6148ce18f83668bcb1794067523184f60a82917c7470e2548b607e8144a3ff072c03291fea43b0fbc90e522b84ca14dc30785d8a1d70a2487552298a0e16aa913c6db0d91487634d921c8a47148c321522581ee044a911c7970daa1ae43b58071000e0d9a910c2270e161c4c3ac876b0f520d141b584670ae5487e2248136a2a71e5c8a9521d8512181290dc431022905b60b69158a41b483418252198d360c1a193c32706f1485e25791cea42b11042998378a427012c8ac52118d360c2a907c307060a19a4906c2890d39482e18f8368a41313e40f8520787be0de2902c6690d3947c63a9868ca3db0a248f1c3ed019d1f9e01a87e6a3af1af403751d181ca0f2c04d51cf8d1a47363a98314865b0cb41958642a38f19a48e2c4d50d3946fe07391b382d246560249158a30f1ddc3f45185847e1c643868224a2f7039404c5175a2ea0da225dc1bb09751b1603d86c4a27f017c89f516780be459a8b9c67f230d45c606a917aa2df02048e7516184ca4732353c0610d4d44760d59160847701fc11d50b784ce45ba355c0810d551fce04091e289970f6c26547ef84e2475a3f6c3d322e11fae33f91848fcf01ec8d943098cfe0c223f2c06923d91f860d591c68fbf06ac8df47d980f647423e8c26b22e51f3634291948f8b19fc88e407180b601c2039c05b00e501be02d806e80eb016c03a459b8d02166a2cec6810b39166634085988b2f1a042cb44898d061222112c05f0449025e03d8096847b01fc11e418580fa06120c3c07d030d0dae030836a86d301841b4409380f6024a1cec08107390d9e030836686df01841b7436d80c20db2115c05f0455089e02f82268453017c114413780ba04da098c05d026104ce02e8132826b017409a412f80ba04ba1cdc0810735025603d809488671924219423f80fe08fa1cfc081073d19c632286708d2719fc34942e38d0a0b8a246c6830919122e341848a8f771a0c85b42e98d0a0ba2173c68505cd0b9634282e48d2b19fc34a45218c8e148228ec6470a39147e323851e80ef019403b47b982ca47c23dbc7d90f991cbe3ec872e8f3b1f643ce47b38fce1f92390c7e70e411be63f386f88db71f4436d47978fbe47123b6c7df0f651d563ef876c8ea71d543a9473d8eaa1cf237ec7550df91e563cb87948f171e5c3c5477b8f2e1dea3bbc7970eed1bee3cb86fa8f631f143d847a58f8a1e923bac7c50ee91e7e3e2879e8d531fcc35447ab8fe61eaa3a3c7470f751ea63a387a88f031d1c3c0475f8e8e1d7a3c8c7910f711e9e3c887a68f1f1edc3c7477f8f6e1dfa382c7b70e09005e3f080168eb31f843ac47078fc21c1a346c7ef0d191fa63f6868c8fcb1f9434647e38fc61a323e7c7eb0d191f263f4868c8c6b1f3c31a46a98f9218d200bc6a9002d44ee02f913aa2bb03e402e915c830706a40c1520381be011c8ac51a380ce468a8d6c68323591a5e33f8696a24f198c89352018cca19e2881c087220544160439104a1ff021c87f43ad81120eb204fc083013d42e603390b8845b019c11643af81120eba118c067046108be033822e8467019c1194243810e090a122c0870489091e0438246a18b021c8624249810e092209ec0650279050e0328142828b01940a2409b8106026a04ec083013905060328140827f019409f418b810a062a0c7c085031d46d60b091b48aff198c2bf423580ce08d28ffc289232147f603281bf02ca04f28a7c1bf00ca05748a7418380fa03dc0c98182a3f7144c01847238f8a1c8a8fcc1bf03d5026604180989f53199433a4f739ee606540c98f589ee73dcc0cc8fa8a373099c06e8311053546be0d9805f059a46ba872c4f921c912fe04180e1013112ee25d918b026e12fc3748711060512ee25e84bb23720c0a1bcc06906f147de20f84988e8b178c35147118f221d1237ac6f50e211dc63a38770a1f7012c87d4077809201da376c7df0dd947d603d80d704b200fc04951f3805a0d8a8f8c067037e04f2863c1bf019d1c5e38b823e8da3021c8634487890e120c86440b18da202c28f7c04b21b547b607883df019d47ae07891e987c2033a362c6c5012d2a9e55382f5157901de0af80768dbb1edc36e41e1862207828f3c07f2315)) (q (ReplayFast.packedGroup 6 0x25aa949c4b10fd5492e2e186949f373e947cd81951ea146c604480870b7a16cc4599229116d455625784a31235444e3c886d2872b0e441ca9154a20f191417d8308a06b221c2b5888c9ff3094c1268f829eeb3dd412790349fe308e448b4fa3811202142688496922f021c48b8ff1032a06647d14ff1922e020c0438f4d03263db24c3c5670a5525ae04480870b6a16fc4b54915872e1222400c089010a200246fc65f222520e62808239072e1672400c4190931095e48a825710ce009405e813d028a02fc182883910023fc416e88549003480442a82ad01120214400873d05ca06048fb8956900302143fd880112ae060480048018112021420f88010936261c25887c49073009405e813d028a20e446f92011fe305940b084c0922b095c4338025017a04f40a292d511be0bb448a4fed8f9e1acc3094f9d8b6a08e417485990e731ec439c47c38f861f3a7ccc7cf1f1b1e7c28e49178106021c0428f651fda066c7cc48e3922e238c17888c2922f0bb417d89169ee30bb44624f6987a24a4a790d1830d2925ae4909229123920060448085083e136424d47ff8112021c92247cb8f9625ec2dd88b68f9716bc2da88b88e6f15bc44b46ad8d0a4cc22c9c5930b6e16c44bd459392ce16bc4b544c18106021416dc5930ffd095e05e8025028a3fe412b82db0981164e3568fa703323dc2260c867108e234432982ad025202fc05e8083060a2424176933505ae1ab417287350e590b6e05e8025028a095c95c8867017e020c042830505b620e446181812676495c47182f11f3a3da40cd8ff123fa400216dc025017a04f40a3814505b60bb417d9341266d0b6e09485930302128c32982ad0112020c03c8087010a3e341728f9d1ff63da439b873b007a066c397878b266a3fc416d890310024ce4876826b0826495c790848b122e034c03783d3098244da2c9c653055a19143428089010e210441e8413093e0bb416b872d0e6a1f2c3d990a709fa164c92548d7a20e1fda3ffc7ff1fe10ee62dc87e884af02f405f830504ad0bce26a84fa84af009405e81451ff246c412b82f3114e022404385b50b7e4cfc46b4257804a02f409e815f229e058443381470252095c0c083b905e54d0692b891685e702f401282f30279095e41e8653055a191434280890106021c04282ed20020b5c82f8f8720ee1cbc24187c904ae20da179c123017a00940a28ff92362453c09e8161021e1914433868505e620e446488c30946060420987e90df61e2c0cf848b03ba12c427d88d285e719143428129055a194c1798841107a127c17691070f910bce7fc82f309464ce492b84fb122e12c417d87eaa363453c01280bd027a05840a288d1108e0bcc4845005896a122a7fcc089010a47da1dcc0890106021c0428fef200a3d9c7fc8f1f0772035412b87d9806a01bc8d887d8a67f48a446a533d925e11c44a4533b919211c44695339920611c44855337a66e11c448182ed11914cde48582ed11a54cd632982ad05da446a810c79b0f6618bc28f47ff9f3a066c7b446ad832606547a942f381064cd435682ed05e623b2356cf87032a4072179d33502fe1ffc2208089010601e417982f511fe495c47781dd1ede40840cc84851f4a408c0af84531e4e407c069832307a21ab41b35335810a3fbc80081dd05da0bd4477925711fd4cce13c932ca66316d411c87e323120b8a107c20f0422190a997c07f04c61b4a996c201045d4cae27580b708194ca61e8832306de477c1cf532781e21032992c3d5064614f41b753238a7a0db2990d2e907654c7e04083d30f2d4c7613881bb22f14c6e32a8694a63303b498bc1c1019d4c5631082a2a62703b40e180cea62309dc87f521381ce484a987c5b725d51fc63f887d2a18343043384fc580ca3f128e2d1c505bd4c3614a90d0a6171854984c6b30fb5471633291c4a60f3ed41b3530582a63d0a8cdd19b09153fa623e8fe78f021b0a7e2c06908b50b667f38fe90a6e3f12169c2d30c5a0b62981c557045d47160e08305238a02e40f953018b2a0e7290dc04524354bfe0438281019d4bf62d390f8a5f710c423c46d988621b6403752f981ea03e47a246d98db2045297bc1c10609005e00b86baa5eb02e4182476580ba1d92979c05900614716182830705124712978c4d5060d08f613181fb049a08f2977c3d90a6a0da2976c1c5020605123fcc1c705020c12155c78b0ff21e243d885c70b2e18a434940e381c6026a151c2ab01720a8a975c4ff0a3d4ba620f8494a5cf171c34a52e586a210fa971c58925c310dc31e8528a5bf106439852dd883210da96dc28321fd4b661608678a5af1e743d752d58cca4b32969c7cf0d661862968c675259f18dc29552cd85ba19e2965c41908714b261d2927aa58f106421e52c585e20b9a961c5870a51166e2da87e30f56166a960c355257f105c21d52bd86aa10fa95dc7cf0f62167295cc41708714ade1ad852ea56b03fc0c552b38a0e1692958c3a509254abe37d87e8a55b142c2848030a557106424952a9838e062a94dc49f253517b62f680cea54f469418a52a585121802951c37b086d4a86283852aa53f1dd43c4529d83ba068294dc41309194a6633486a4a52f017c3b49177228645e40068226a52b0b84181520981de4822949c32325230da48f28070a51f070c07791e88fdb017422487ed21e6) (ReplayFast.packedGroup 6 0x25a24b2c9650b6e25e29a8c4af26a149e60e692788e2f06cc38b53bd87d24f4a9acc56b26b13fe606e93bc9eeb3fe47ba536580f64d9298ec05f26394cae1f0932a8fdb06e43f6529584da4a528d7c271235d037e04180dea76f03dc9db53ad807e4eb29bbc27926ed18c62e38630a6c306d49b05271837249c2155c5af05554c8e1ec9322a63309ec98c423b84da08ea85bc0dd216d1aae1ea86aa8fe70f443f944cb8376132a184c64506114f460e493d0a80f07249c84095807a0252889c1bf22252c463348b10a69b16bc9a6530f8ad24c3aa02c2872605500e17a87c4a413070c9045401850243fa8d8c5c123614d0e3429342a7ff09fc86243b187620ebc20c832908794ff629e86a6a7f70fbc14180cea7f30804116530784f208ca367c6cf0002003c98353f7840208c29fac5b70a394fce31f8560a7e3053c9c753ef81b61a9a9f6d14b00dd4fae18f836aa7d3050c916817aa7cf039404e53e5849a46e284ec3e90506168c30046a7a13a1a9a696c1ff1a594f8e334841f09b211629f0c4d925d1289e24f8a269af315bc2b68d78a7bf4f7c9f085b90b6e387a9f0d3df1d8e16f471453df8b5e16cc2d88e20944f12b42558aea932b289c2518994a1d703a415440df80c6037c875528581be4a129eec04901fa057c09353db8406087a9ecc41909294f5e0e492b4a247128c89153d58a2200c29e9c5a32641440e1049102a7a30f9c24884e8a79f144c1d185a4a79b156c33581448bff072c18645fd8bfa03342ff53cb88d211b42378e50a79316f428e53598c9e13fc9ac8670a6df14f49b753bd83364ef208bc1310dc6451408b53c783f24dd29e2c47f09c94f0e2148642a78306e49dfc44902614ef612c8092a7770a5418d53b98856045204ac19b01aa02529dbc03d033204529dac6390871489e01e80d5244d4ece31e843ca76301a4033866b0ac14ebe16687de88c719ac23153ad84b2025a9d5c1f904494ea611c90a6a74f07fc89f517d84d645f29d2c0c501860c129d1c893052a21a29d0c237214d1fc63f8919ca73f198433a539d818a02d4154539b8b4609129ccc76722ee15248bc800b02614e5e347844109d54e56282852aa72718f431b845ea7231244859517180fa45c29c7c27123b13f064a289390ac719ac7e0455f8ac618dc2af52278336489a9c6c64d0d254e2e1d285a4a6ff199c9bf538986460e6a948c6691f81489e04a92270229427600a80052521414e33086769faf00ec0378f3f86863c763ac86ba83e73f5c16e880903e63c744408f3f08da21dc7e0c06900ca105c22f4f3f910211cc4384f1d818e030c332909c83e74e247eb8f3f05ba3c7403280c3016a07cc7e0815b10113cfe03380692712111c82980c50186217c1668305211d3c76034806500c63c742238f3e8c0715843018562a7130194034908388b621da7ebd38900ca01a422d90831fae111c43b5389818e030c33c9201213b1984275509b82a23c6284cc1491e313e967d2814f02aa3e527d2cfa502963ef282bc22b0dce04da82ad09920aa414c29a9056a133427484c85372135427629c853d21394e1e841853d21154e1617a87c527070c4c9c0c7530ff54dfe03480670bd2158a9bec2eb2221204e1768812a4cf031405a9266a6f701a403393798a0a15829bbd159003a08b217fc1ad05fd4dd6132913e8d4f1a9c113511b836206cc88d5373a2320c529b8c1f926df09cc1134029803e008c014802f26db42b421d53418112021c2e18595268223d4479936b8a1a16b29b4c5f10a1a156a9b3c32907594d9613480d722f14d8e894822ca6c312140c351c9837609d48e4535f836203e409b535d80ba06e43695331866e190a889c15d027d3a1624884609a5b09ac11547d1836e04da14bc0810b2a07fc89f82270fa21c4c14b87470bb1349e88985d88e73194c65e87390ca6193c8e38d271d0a1ce492b82eb0ca618b431386452662309a693cd270bde34b2742c7390c962c4439d87390c96107c26a8e8525d13e761f4859f066e0eba742c4d51abf4a0422e4b1189aa105c95184588e771cec24f84a316091cee72284ad16391ce632786510c963a0439d8e6d09a21a8434e82eb0b8617bc6af8e851f3a1a2c39c84191c7612b458847398c5a18a424a849302fa0e3c17287390b2d3e76328862d0c4e19149988c788e77193c3288e810c5a192c315862926be357c39d869d0b8617bc7ce473b85d612c49ae82e50e761e2c24584a316214d7e32886290c9618b43278e810d3e170c2f78f9d1abd1e263d887889f3b3a149ae8f9d18f14d760c08b10a6b7019c1178027019d4d663ea879b0a391e1e2518683055a06043c353578bd24d56333869ca40f481c1c6534f8a0214728a0c1c125fd18c62d784b5269e18c4315859722821a4a9a7c4b50b5e0aac9a752db8a0e48a496d85a4a6a70e941e6533f8a0a4cfa9a8c5c101220f163e7877507894d3e24e84b509114d362e285030b2d0d2e1a58359006147ce00d91f2a6970bd418a534980a6027a91bc089010e48da9a3d03b208a165482547c18f3a1f029a2c56d111949969328070a68719fc34088ff0ffe23d2830c4b109ed3e268308f89049e419a9a0c089010e17342d488f4a67f15f4294533b8cba140c864512b8cce44aa99cc2eb0d3d20e62d98838a66f13fc32390c8a66b42c434a496b8b82))) (q (q (ReplayFast.packedGroup 6 0x5506250943c8fef1fdc9c6553baa7636baa9fc27d054938e671c846708ea28f2517c46f145d54f67328a6f08d23a1aa9dcdbd08d2284aa9cd48b087d317e2e382f5061127364e6846708ea273a4e6cc5f08de273271cce3908de28b2a9bc413093e536aa9ac66b0ab954ce6368c7b08d2276aa98c45f24a21162a97c64d0ca634c2a96c639086d54ae2808596aa530bd41895527882610446d9552586724d62a91c4d526ad54861759256a9b7536c3f1551f8cae1964683551da7021a52a8dc2f5239a50ba8c1c2f523064c6aa8cd30f1bc5545e20984151c7942ee2b485c526f91e263c490baaa2b11ac71b55138cd6190c9eac50f27a939de2338e76aa2311d44db550f869a10f2a86c6330915542e235847118bd5426328865319f5541e0a382de994b16fc2d88ca4a9f316fca8346b18ade0a5435854478bd24d5c91d8622a6fb16fc32387b30fc6511c3df87ab0c2a0934a7c53358ad62fc294fc5bf0b6231a28cdc47508ce28da1dfd29f077d1ef699a87bc8f471e8c3cd87530f7e0c4c9be8614a22b195c20a84bd23364452a83c647261954162508be0aa0712c48b955018b063ea2a7fc6652215531614a94c49d8f3b1c2d785b50b62325aa7ec4b5096e39b2a7dc4b5096e28d2a7cc5010b311abe2e686aea9ef1a04103934e8f8f1f1c30c54f58d061a0475354f387ce1392a19c3f128654a6e94d94f18f12165a8f1c06923c553be01784289c3f0e5c1df47778eee387a199c33306f153b61439362a9d716249cf54e98d661d3aa73c5891f5153960838140a9c7199c34f54e1819610329bec5c326f9537e14a8b98a49742c492554dd852a2e723e1c2950f85536e3c1848aa9b3171ca1754d7852a1852a6acb57052a2e7aa69c2010ac11a4e3d987f50d25534633f86811dbd1e961f383ae8a7f1f6c3d2853ea99f1414a6454c78cd6531aa66c287045952ce10194b2a997141429654c986ea5132a63c3750ac153160ef831aa987530c2e085b318d1530e6fb85b51899530634186811d2140162099004a97f52fc2d985b518a552fe70b85c1191952f68a790d2a9770a5496954b98c9a194c3278d2aa96f105ca2154b58ca619446634a17947a0e5c50b4dc58d061a046e2543ba8760f32a59c277048952c6328865319f9451e08a914703c552be19483ae994f329c2da85af1955328e65185b30b6a16bc62c54ada95a3a9c2da8c86a95b16bc2dd8c849c5338a42da85af195152aea5585b30b6a316aa55cca50b8238aaa54c5b50b5e309aa53c6390ce94e0e9c18694a6174c2c8ce54a5a85e0bd49c154a38f661d2c18d54a181220f02a4ec3370a5138a676d85bb1949329e76e85bb194d328ea4e8e290b82328aa4fc4a9094e2bcaa4ec5b90b76315a3d0c4170f413b1e76385bb0b6e3252763cec70b7e328aa4dc4a9093a2c6aa06c4a92819526659885bf153d525e20a84889cd312d47345495825a3d82a49c4bd096a39d2a48d4911d2a128c5955491893a12a458f548f893a29faa46cad7093a2b62738c4bd1ce1522e19c90c08af314142bc8528a91319ac3214a9d8b6216d454e54738b6251caa43d48715ee129c5955487895e12a470c44f185ea13d4278831527021f12709ce13094e12a45775485a90a366c2578ad8a90b129c2548ad0a90712bc5404e139c2612bc5914e1ba906386c2578b2ca907129c2548af8a903106402c80550879390617a90d095fb390424e84a315f9390672084a915f51ac63588670a86350c422c50c18b6243049a7547f8b7e1ecaa3ec41328f710447374b15895a2c52a3cc7910ed12c5624f84a5162951de2e686550d2527766158c7d025a2772a3ac4711a2951ce2da8c42a6ef03a49bb54718b1619f2a37c4b70d25465e27f864f232d51b6335837508b151ae330869ca8a3193ca28546980a2027a998c3352661519e0be8494a8cb119c2388e708eef16c43bb54638a0617342cb546181e20a8270fce1f0b7e16f462b4e1f992a170470f47778b6a16cc62a425da17a09721e1c0910fd21ddc1e1545f8b0e14aa6f8d45f1be22b9c2538afc9be312a42578df0a8bf12ac25284ad15d95176028809a9bf72c1c2578dfa9b2b36542578ad2a8b707748e7545985ea473aa2bc5b30b62388aa2ac5050af214aaa29c3dd075d51462b58670a89f16f49ac544d8cd6156aa25c32f07ca0eba8e6d1cd0ff5512667682f51c91511e34085010b62147e103851ea88b0f1c1ee8437083610641d954438cd2190aa20c1dd03ae2932a1fc66b0ac950f632b84bd22e550ee1ee83b2a81f503c56d543983ba2682a1bc5b726b139a625b8e68a86b443c174543387fa033aa18c63d0ab550be32c82f50d291e8633284588ef710cc3bd87a0a8470fa41419422a85b199c2b25423848a00bc1d954178ada508c3fbd4170fed50ae31e863708b150a61a9933e832307140c854138cfe504aa13d2af0349509627f85690b6e3e62a11c6550b961a4aa10c1dd1681507e2118642a83b12f483c541b8b62372a3dbd3e902f11ebe8f883168b3b1edc3d7859ca8330d4c29754178fae467298dc5cb263550560de80cea8271ecc3ea919ca82316bc766540f83b2283295dc647257550360ee819ea81719843504a2588d62892a04c1bd03e1469e8d38694a7a716bc2d88e58a5771a042d88501257525e676d85b71d9125964b285af0b62) (ReplayFast.packedGroup 6 0x1274563548da91a12a42518dc0acdb021c0449228a937526c59384a31d215476178951d2ad159ae25487b2acd30cec9a74a658ad62992b33c49121c559963b0877cacc751e41b65661a3ca574ab2fd1a528a159768f28072acb7014c1c65659836e55c2b2bc5b72cab13fc7cc565385e21faaa7bc5b129ed17b632985ecab9b29642b68a5c9cbf39642b58e5ea9f711d451c4a57808a5732525d4fb1496295ab28c375287d593e28685a6ac9b57c49838622ac9714342f785a6ac9303fca035647839e1392aa3d5472a6159161429362866b0cd424783b2ac8712649eb8492ac830c4c99cc5c3267158fe2f7855aac7b013c04f563b86b610da989c3ef262558e633484e10d4158de1f783e7251158d633385ef0ab958ce20f956ca383470403656318ade2cba8a3c0f50356451ab0dd2b900ae10daac5c2fb055a0b8a48ac41512293d9e286958a9bcb3794b0d8f66842f1c2c3838216ac5f03fc0808494a20315a42e58655220158b62f09288ac57021c14195a89bcb066c7b34d3f84e208a2667cde51a7e0bec66753fd87b24ff2a11c44728453cfe01d8321076e3cfcb14c0d300e1589e2fe860107de1a828ccd0a705da4662b12d3812695588e07784faac43192425687b2ac3f3d547a58f572c3b0f640fc831f22e93d9e7b781931ecd586e0cc8feea61358646008c130ad2302230cd3090c315866b0c8bff0ada2feab0cc56b0ade301ab0bd345112d426e0ad909a9e2f056c0a88f16ac2b00d4049561381f204c2107c20f048558461f39366ac1f083c88251c1a3820a6ab06c44708f1582e19183d106d158260838144a95f0f74a575607855a0b92b02c1c90315580e0e68142ac03288c701812d19cd46167a98f431e8a3d2c8c28f4c964b098c14f4adda0860b3483a499f964a267c0ef8adca2db03f48b6813c9cab3abc72a84711d8957fe1f2832f06f14dc629b93710e261ea42b855fda52e0da4596c00f002a44fa4d2c9a51ba628540ec8ae4934b269459681d714ad26960ef81dd134951e6a3c85d8abf70f6c2ef55f9874a1262afbc4d1092957d60b095f381fa0502af8c287046557be0e58142899f133c1ee8492abdb199433d55eb895a2a4aaf4c1230875579e334869d09b254ce1f383ac939b2734a9955e58846117a3ccd31b0f324c3aaf1c4a30f651bde15684a9253a0bb437b918905c9443e02c95748917443c24555e1890a3fd29f7c26527dd235e32c88d70f89577e2de8e2aa397016c8e55595806e03dc0c980d9030a565403755dd83721114ab855db87ae48caaecc0eb00c6073c8f455d7865e43e497e850d06f15756043827f019d574e1e8832306cd49561db92548423091c12182110b49574608194068db300dc36c55cf836204c290fc1b9243d573618f84310681572e28385a6ab93178c31155c78bc6169aae2c6bf00dd570e034806508b62332460c2f11181570625387b2920b241417a88ccab7f41f429e9074ab7b168c1d755bb830246b2adcd44f104156d61aa92c2840f081c9e45309a61219c200bc01700e154ae15682ed05a94ece9d9852ea67f0d5499f4ff9807a3fe294ac1b32529508e0a495b4962b16c4a954afd962a2bf29d6c5a328454d3e2d8934e81bf073c06f40d781ae4eb2ac6c67f2b19363633f8d8ca22703f4889533b8d024cea1cac0810729121e3418486a3af05348eb44bb80ba12ea8b2c05d22c9446e0d4911a8b371a042cd539980ba4e62adbc043063e146c2188344a2eb14f48ba936eab6b06acab855b38e1e1afc0378005044d51fe323947ea043191c81055b189421f22a05c6610d3a0a24a0555af8cce17ec34f55ad824610e2ad5c661259956a60779190ab4f070490655a585ba07aa953c69d0d420a2497b45eda54e19c22f5c5eb0bd94c4e13e9312ab47568c76d85b91c55568e2d785b31c5d568625a87c4ab3f169c9ff8564ab3b020c04483ccab3702140448498ab3318e431d810cab2f14241a785289237127c255891aab2b1bbc35d55938aaa190aac8c4b109f5277e17889deaab306f48595493a926556474a4d339a6637b2a2fc50b28bd096e11c825aa13313349744fa59f4a3c9c84c8f10ab1f09341894d8d8d0a1a046c6558d8d061a146b84029869e00a26a3c5c10b6a351aac5c5e10b4d55ae2e085b51b39507e335941ea06308dcab54f759eea41647be8259206155d6044957498330bd41788c18ab130f842755587816602fc150558584ee091aac1c0cd2af5560613b827d0b4d55fe13b8242aafb41947c38259207155ee05d82a0aaf3080c1245577838a040c09e5575865200c2ab9c4b10fe155c607a8130aadf0a04122556d866a0eb2ab5c5c30b4d34ce6c982ed1a6555a61788314aa2f0b844d5547baa2e51ec723555b8b822efa65fccbf2ab5559e8e88642aacb1eac2cc556396fa2e541768baaa38755748e18b66aac316ac2f38242a3a30ac4159803080a7014c8e8555f839a05e2aaec2f505f62dfa14bc273052d556e6a182fb19a9556625b8e6e99a333442e68cceaaaf12c43fb555585e2469c173555385e20bd4659555188e232c2502c2ed1409553e7998fb302aa4072a7dd4fb148a12f451b4a4b949612cc52146cf80c21b3aaa6cd3505f6331265fc2f505e232faaa5cd39097a34daa8fc64d2a3d55260e184eaaa8f041422f554583fe1c5aaa1c2f12635)) (q (ReplayFast.packedGroup 6 0x238c35641a390da023c03c80c1034613dc2b583c10d06191404390351ece1f8c8c488672cf60bbc1738181106913de23f88868783021c2d885bf116e3d9c45a42a78c8a434212dc7532351068e03c808f08fe0304322808711e240d47b38967121a0bbc46a888711e20ab435688b280f31cdc047966d03460ed403c41a3acda068c4909429054d068e0d189252852212a0d1c08f034603042c983c10ada59b43e586830c8a159c27b82950fc61f3c43391890e4608e412d90a7042a23142cdc3530a61164e23f968b12350f06060856d078222d227bc9012852243a1e0d429169d0a9e060897b0ada25ba0d1d59d2cda023c03cc47f0346051c05f80bd0166022404282a7060a095c2cd8867078201e45a788a7106e0e5c1768181200d0f0641f88aa80f30224043823900f2249446d839705da418a047c08f100221f2177d03505d60bc489588a4811f02cc05f82a111e625ac04780c10112021442084f707821e4c177884710763e8c2c988588f27022404288af11523e8c45f8593892e0bc494943c1810a2424481909908ce241a177c08f09ee2104479896b2686030432280bf017a022404287b30f9e1fd43ba859305de3e8c18584970962205c048879311fe1fac9c682f126820f023c9c083010e3df47bd83110f25205e473965312551e4e041808724123db22c9d66d10910bbe476808f2686210406086450fc646241778951214e234227bc835011e2104479896b2686030432287e32312217427b890b103e23bc11c90a711a513de479808f108225ac06084f703ba21b227bd3430c8a1ecc3c98089010a13dc25888172cf24cf2177d66d122d023e479887d0346051c0608645017e02f405985932cda0a9c18282571172166c433886d10ba01e611c8089010601e40438085052a023c7b89058811f08e482d8ff71f923dec82c8393036203e404782ef05da459245cc937124a244c47b88db12f622e4255884f855a0bb4356459bacda223a2c9c84f123a12ac49780c1217e164c238859a8b27212c2c980c10c8a02240428fa3130a125c32682f12a0523ce0608089010a23cc8fb83f9102d23ce1fd80c12aca254c2b69429129d166e2cd80c090eb0dec2ad4817902e119c238893c902f24b423589308b3725842b7895a8347068c43a88170182159c47994f10b36254c2b69395129d23ce43a88670a324d1447941a390ce4d140d188750a3223ca49ac23912670a548cc48f3906a21747f888228347068c41a459b90ea205c10a859a8347043c34188752cda205c0608645004a00642518181024e1f2c3f486fb0346567442e809110dd21d640b8736909f030449b856f1265212eb0b80c0909303040448087248a3d9c2d4896d0b8619344798694902f205c40680c108ea200443a483f907a244448489011232239240bc84907f6205c48b885d126a211c41d884b107e213c11c8397257524d69a180c10c8a25ac3e787b110ba21bc49a894d11e224644b3493590fa223c41c8866923308e44134917810e3d9c81a48f3818223cc2b588f105e22432479c8f305e2243a40bc81711eb159c97048278112020c043808501223dfc7b28397030223d240bd66d268a009400c8127102e211c4578951122d205e9a283fb0032009409380b30112021c40b8805107620fc4278837072e08e47d6901102aa45647964817a68a020c0428917104e205c48c8935124223d445b8111012206047a24919ad120e5c5a748499092221e443884709420fec41f48499002210642084ad095e12a448c83ff1261210642084ab094a20fc1ff8848910f12a4251915507fe2522411c88f2cda221a40fc0c1010e257cb368f6712b615ac4ae48178182021c40f8817072e20acb368822904f022404180851ee63e7c7f9819b1ed5208e4118f670ad6209a4b6c0c112ee15ac4b64f9f8112020c0428f731f3d4b861aa92e08b2748dc2c9559d86b65672ab2c0c112a615bc4a6491d818224942b7891ca3630d549315035a06a03024b5c96b23622d3a9a2c0bd016607aa85fc0c1121a15bc489492f818223c42b788f69237246c49784a11231261606089850ade25b22cdd66d0182191443e888f112e219c42e8239268a50a44378397217e1284307859a8e6f221c39b80c0a9e320040128019024d528eb4188faa83b048c95e536b8672498a986c1232571414e1cb85b329e2122244fc37b0af121e6044808726d5218e31d863f0ab51c7e12d82392aca1c7a2bbc0350aee58a43d486c28cef16ec98644c1a312429a0a5c14b1f65030644f8867018220d4431886d017e02f417683050cee21e416184c090f302f405995a48cef02fc05e830510da218c17680b305425a1442e40c18ace414c33b86652cfe02f406084ed017e0c344368863114a219c43e887905da50724c0c4a90d0a0774a5148ff91fe08e44c0568b86a656724a8c8ed04722542b44c23911da0e5c4735687880a07c2b42c083010e3dd2b41c23911794fce31d93f2ad033d2428d8f54acff02240428639093159f60ca81e2acf7223c42e823910cd58fe333850d2c7d59e620f849a958f1a042d984af0f652b06b3c8ac7094a2b02b3cc4a9095a353ab3bc02d084a581624c9605092559d66d384a915a559ce58384a516552bfe25484a515fd59c6b3884a3093e2b02b38cac5095a3532b37d66f1aca12a4562566f8946) (q (ReplayFast.packedGroup 6 0x144401580270a660d941ec896f06da25dc7a181cb07164f324bbc7670a92051c0198f47050a06ac9cc813101ba4be47a781c72af6476a4b7c02b0882257c4ad496d8b4e0cd24b3c3ed06f1258613180f11e9d257e0e5814492bb051c03a495b888e3d0a489d3ff1e990a2e07690c681cf0e147ae40339ea2436c00e838b1eba0e248f7968102de00cc9ff93770462532c48b404d859a44ec389876b088e4faa019cf4b01ce0a2c7af80331e9e244c87d91591e9201341c1961e8067244c0198f5707163d74307921306fe254e7a4968126e10a2e7a5838b1eba254c7a780331eae0a2c489921306fe5a0429889168067244c1c58f5d07123d5418f853904ca039c8ac921300663d24b4081f92441254e13e910c85170fb40738063010e45041418f53019e431c13881c3037a3d0c7ad82cd25f249c4374914327560a2a4a8c0790a7214dc7ab91ed1ebd0a2e1458f48929b14cc13f8f4d00fe09e47a782871ebe0174130932f125a1e5c3c891770dfe25342ee860f1eba152c4a7c36d1ead253606680c90d1e1a447ad84eb09de13e47a3831102a207924a4c2e1030d08ae0db805d059a002c8bc918b0e1a0044115400b8016003482b4707a4123d1a14bc26104f209ec7a58f5303fe0b3411586e726bd08661ea829683f707ec0758f0883f707ec10a85571eae151c7ae853301a202ec01c80711ed21ae435d8f590e2a03c43838f4f049a08f410c858f2d020ca41e383ae92371104224891a920f034407780eb1e8e241c784493d8026005409886e7044d24de3b387690a92450c0988011044d24c61c58f5c81d3018c07480ce925f06b41338796925b01fc1369178925705947a8492584ca09ac7a791e11e9924868a48074923b0cb4979413f839a04fa48dc1451e85245e7a68f491e9e09345ac490b87ae242c7ad491382de3d42487d3f91e91243602f86d5227e1dc400a839e91df01fc9d347a980fe02047a68f5907ba4bfa123c24701ba3d1c145d1ef1ea1091e1c58f5d0c1e09cc1ec853d11ca1ed42ec858f0bba1c9c0758063051a57f414f81a705f23d4c12387a91eb645d41f0832325fe0a2c7ac48e58a7a0f648bb870d06d200549b7428b9e9e3d34135828b1e12036c9fe48db878e52ba145c3dd1e9e3d3413581ff0a7a089c38687270e261d1c1ec85c30442022403180eb07163d7430785dd11b63d4c14590b70d22033c7a381c31eb5236e3b5853d07b2236c7ad844306d9236e30783dd04d6073c47788db11ca3d1a46dc7470ed60f6446d490b87a23d6404495d891df098c0ff8539044e1c4c3a3876b039e01fc30783d911de03741f08f4711b713e446d48f7892243e2262c0a30a6e45f438987470aea163c2ca8f5911ee43e2123c2650a6e15d42c787a9044e1c4c3b5860f07b6091c2ee84c506da24261c18f568f5307dc0ff956f1e9915d6175860f0a6e099491585d707b20f6c3478f571eb6073c2ba81ff1e9a0a0418645758c1e14dc132822711fe1c4c3d4857522421fec3a9870d0e4e0a7c18a915b0d72241e0ad8074848f183c29b826511de01fc0068f4d044e0a0438982470e8e163c2ec48ef84ca44fc9e381ff1e9250047a648358a6e23bc41a48f7834e02b448380ef1e8e06a40d788f6920f0f94034860f0a6e099497f8f4d22fa1c4c8ad87470d7217642c7944b078e24067aa928d11ff0e0c78448f79eb612447a248f39c9e304a478c103255123be000800d24c923b603485451eba01e494785fb03860fac1ba84f909d5239e7a1930523b123960d581a911c9238e4718f53036606dc472cf452ba23d0a471c1a72421236e29e9323272e177246ad22f044d234e7a888d1834e23447a391fd02ca040c0a18f45036647147a948d1835206bc0d68f451eb63d4c976844d08aa2344b228f4a91a34bb422987f91e9a3d5cabb81671e1211040a388d124323d7a468c8d12646001c7da48d187b207fc8ba48c59186456400d813c9187059c7a848bf8a7a0c7c1ec836e90931a0442448b98b7e16f462e48b788e2322a45acde51f3522be6678d8705da34aa455cd231bba0bb46c048a99152333417d8d3c91530bd41788cb8817f333c17a80be914f229c60d8c2d05f6312a453cc1918560bb461e445188961144894489f8e46281450a47238e4627da446cf2702a63ef2443c2870aae08ca437ccbf1a6521b665f886d05e2164c17a955090db5534238886799960bec69d485982a605640ad8f909097115c32148498d061a146b5484785c208fa420c31f25dd20fe0d58447026920ee02c83628fb3034c3ec483584e61b2a40fc3db2239205e3b293990f27004c1b3473783ce13ea391c9df13c10c2e241830a8b270bc417a8cb689ef12942548a7a8907120c0ef81d914ed120e5cf81d715010c2e4db89ad03ba2622173ccf91aaa0bb46d841a39ac634241768dbe818356042f38622817f0bc465d408f895a12bc6fa407990ce2174060807903461c8cb36808f017e244448784f705cd02fe42e8567018201e40d18723011e146405f80bd0112021c0428823111a16d411c8593114a0c2c17890631ff6120c24287ea8e4703040d185191046023c03c83fb10de0e5c2d9850309ee02fc34186450166159c3f187ab0b2e170c15086228b2714142f48667113e156a1e0c41729110bbe1bd852885cf239432280bf017a230c18282ad2256) (ReplayFast.packedGroup 6 0x9f4074807901cd20fe13e91908e0303640ad806e8aab1ee47a843c18a7a08d47a54325a7320d9a114d1431a59082e8de8f5481b70df47aa40af80de001c1b4402780763d52008c0111e1200cc7a380af0dd6036c7a1890902a2009c7a5883f04160f0206dc2291e9e00447848f510aaa036c7ae80271e96072c9218f531e9209c40fc8325044d155638980af8ed6036c7ae80111e12009c7a5838307123d5c7aa853927d6110c22380af1eb508a606d8f5d00223c240198f47004e3d2c0d3826501ba0e0c1c48f571eaa14e418f95fd04520f5c3898f5b0ed607344ad836a864b14e448440db80220e2c78440af839a3d0a008c0111eba02bc7a981c10396071c0e788471e8e3d0c97c8f5b01b20e1c1c08f551eae00ec9f693c0815f00447ae80c9110e155406d8f43037e3d1c06c81cd1eb6069c18880af09e60792057c55501b63d0c0df8f4701b207147a2807d039a3d6c0138f4b04e2017c0d387010dfe1c148bf87972b6602bc1eb85331ebe0c947ab4139819246da06dc555004e3d2c0088f5d034e03249c780db110d00460138f4b002203647a381bf037a07047a18f451ea60b342aa8139235e152400283478d7e01ca008c011004e3d2c0d383471eae14e4afe82711ea6211c12a820a908f07040e58f47029e3d0a1a3c3471eb202040138f4b108e3d6c008855500ea1ae435e86e1263a3d4c0e581c71e863d1422292f92b9d0d1e0138f4b0022069c1bd85551eaa01d401d86bb0d821d643d385731ebe25bc13582651e9a3d3c2d18347250525be2aa80271e96017c0d3915f00fa3d140e281c712dd15ce1398834868f0dd4299837b1eaa512c1da83f9285225dc10196810ae651941a3497781920912008c0af1ebe029c4238f5b07ae3d5c00886b90aaa01d2423c0271e96069c0e681cf03863d0c4238f52815f029c05780271e96069c1ed8f5b039a073c4b7c8e71ea508a605780271e9614e41eb82291eb607340e78f4307830b347a94011a2b61b8405780271e960f04299917d044e08a47a681f7002225bc7a182cd1ea607040e78f471eb611143f0496f819207347ad83d312a34e6c7ac43c18dc21c5405380271e96069c1e08f53064a3d6c0e681c31e86211e9f88f46878307040e581c7039e3d1c7a192f91eb61f841e984412bfe3d62192c0a7015e009c7a581a7019612c41e98f59065e57fc47381c51e8a4c849de858f1e9a07fc42342cb81ba036c7a380331e11082e0d381cb038e073c7a192f9277e3d6a0e8c26912a104e60df81bd1e8645747a24027804e04e478440278aaa074401381bf1e8e036402d81cd1eb6072c7a981a7016e032403786c10d7a1ca411693ff04023d347a493e5125a3d3c1ed82a50c3e3d7a0e8c0c90072243a013cf4303a23d7c09c8f090aaa009c10542558a921afc03a41d1819207441164209806605447a341d1827208247848f4303a6053c0b981d0841308041048f4d016e3d1c0de81c11e8a3d4c1708553041b3d347a48f4f049a2d2a105c0c9045a3d1c0e08f53037a3d147718ee5040208247a48f4d05c226ac0f38b8914ea12a40d286fd0d1a09545a5413980663d1c0d380b701923b8c7728233045a4ffc9fc8533003a07dc106820b07063d347a491591eae051c09c8f43088e25bc0e781c91ea63d1497c82e102622d9453a8b850dc61bac0cb83c109b645fc3b58b83170e08ec1b5841304aa0c94165496fa7fe032411680b7003a45641c18f5702723d0c11993f9088e051c0198f471eb6116c2798bd5004e449c2028f5f07120e2c9348bdd17b63d74a65856f122d04e67a681cb038a073409c8f531e8a3d6c17084431709230e4619158910f46dc7a74335a7d63d520e8cf09034e08047a4803903a23d4c0e081cb038e073c7a38f4325f23d6c06c844500de452c09841d184123d340e88f47037a545c7a241d184123d3413682eb1e12080403f8f490072016c0d380d900de457c360872927ca3d3c44383351eb63d740e681d11e85221e1eb88871ead25b622195db099218763c787668aab4c140ad81bf1e8d0a86224836c804f170c05b80c9045a4ffc11982011e9a3d2403f826f0aaa0a840138f088aab4ffc7a6826f00fe032411682011e92083411985c30aaa0e0c7ab844707120e2c7aa94cb1eba513428d8bd68aab3c240e8911d1eba0f642a58f56866b02dc30e41d192da07447af8f0901b23d4c0d380cb0192016c8978f49007257c411693ff00de14cc2aa855703ee3d3435c86bd22523d5c136892d0e2a3da41eb8f591eb60cd40e4858f108e3d124b6c1d11ebe03247a7852d9e123d4c188826701b24fe47a48039238209347a68209217208d41228f570a66168c7b48f5883a33c2406c8f53019207447a7860f216e1c9c9fc86bd00da3d220e8cf0901b207447a281c90a5a3d6c1ed912f1e924474228d3ff00fe3d320e8c52d034e3c2403e81d11eae14d41ec82d083a3074c094817d03a201f429680cb0b863c244b7802f041a080410484511e920de42ac911d22520f544b68f5892df032411649518c1e0a7a40fc37b1ea914b6064826f218a3d32262c06900f2033c97f828504f63d347a58f4f00fe07fc4a880db098a4dd21bfc5352cba0db2150c1c1039e3d1c40f8f5a804f082410082850a22009c7ab854b06fe3d7429696810542245a013c01d22b208247a68f5f04de))))) (q (q (q (ReplayFast.packedGroup 6 0x39c7af82871e9609f47a78f5104d6059c784805f0596100c0818f4500fa11fc24386bb0d9a0f447ac928b09ce009a243c47f015e039c7af827d0512040c1418f451ea63d34170801b01720a1c7a5820d05923d440ff826b044e14e47ae81671e120334016802b22fe1d6411f858f043e0ecc28c85271eb23d54191839700760d0a0b3c16722b10b2605780e71ebe0a1c7a5805f02063d141448f5305063d3417081ff04fa3d3c1658403019a01f413580f3005a1c2c386917f0dde45e411f818707a2163c16442cf815e039c7af82871e960a0c7a681ff04fa3d3c16582891ea603340818f45020e041413585330a9a3d5c16786f5044d039e05780e71e9e09dc13c8f4d1e96121c38584cb0a6645f2265c4870e1602bc0738f4f04f23d2c13b8f4d03fe132c9b78f56899702bc0738f4f04f23d2c0818f4504f63d4c13b8f4d05c204142e180cd005a0de487e929907023d6c7ae86910a6e361a243c1031e8a02bc0738f4f04f63d4c13b8f4d05c209e47a581ff0806033413580f3005a45fc377823f030e163c2ca82c988fe0ecc7ac40e7820e041401580e71e960b247ab855904610b260738f4b05960b2478483d902063d14201807d04d600ac118853305a10b2605780b90036230a073c2cb080602bc0818f4500fa09ac1648f5b07b6121c78484cb1eae13f429b80e689fb132c7ab80331e8e017c16586d30e5223bc7a682811ea642dc30780e689970b2c29e93c7048e3d22243c40300be040c7a2807d04d645e48bb86d3228600442438f570a7a4dbc00a800506de457c22081470285121e20181031e8a01f413580dba39615cc01d80db1eb90b2600d802b05920f644c28f570a660dec1c183811eaa3c247ae860f251a254c36087a723a615c2164c05f0596100c05781031e8a01f4083810504d600b4369872922860b247a984871e1200cc7a390b70c1e24c2243c40300be040c7a2807d04d645e405780cd005a121c4728f56890f114c1bc85330d950b2606680b900220a047a681ff118a4dbc78482c91ead100e05780cd0172040c7a28107020a09ac0168021004a028c05681b5035206cc7ad8f471ea648e401982851ebe3c247a582c927fa3d5a164c011098a114c7ae854106f109160778f46815f0044057823b860a3d4a057c97b1e96017c0818f4500fa09ac079802b036602bc0f4871b0de608ec1e783ed07de0fa436a8f571eb63d643b8848526c20c8c17084cb073d08ee38d86f3015e07a40818f45036625ec7a5807d020e0414135802b002208ec299854d1eae0b3c7a682450592163c2d18f5b1eb20f5c242890c859f06cc13580f3005a07fc17088ef22fa061c1e8870b08fe3d648bf83b30b1e08fa164c2450b42168c321849913c108ee01280210022033c38d86f3015e07a40818f45036625ec7a58107020a03cc016802b0806259c11d8f5912de09148788f4d08fe252211dc02d015e259c4ef8f5703d2040c7a2807d04d606cc4bd8f4b00be041408380250042004406784030daa1dc4369871d0e361d0c37980f300563b8c191884b048a181c7a6868f0d3207fc17092950476190c38b8187059e0b2427e85b5090d212e02f80110b1e0e7c23f89e10c86168442549e18d3211542764967815e07a40818f4500fa09ac0d9897b1e96017c0168105020e00940108011019e100c36a87710e361bcc079802b1eb627847ac848526c20b847a682450b42163c321839f06463d5c22b896693c33d144b78495076525be02f858f0b46212eaa28f4c8807100c7ad83d707a63d5c7ac861d92ce25bc42544038022277c7ab840307a23d62201c61d0806102c3d28f9d0bc6190c22a84ea93bf114c4b3471b815e1afc0818f45036601f4135897b1e96017c0f480b1004a008400883cf120e033a30ec6010c0a167c34c864283d30084012801101a24642057c1031e8a25ec7a58021004a00447af80af01a2033c1ef83e107ba3d5c7ad8f59090a110c0f444cb8b1e09147a641e9a64a187426540af9ebe040c7a281b312f63d2c02f807d04d607a44c280b122f21e3c8bb80af08821c6c9918f568e3711040818f450042009400884531eb6132c23f84851eb250cc23040af82063d1403e826b036625ec7a5805f130a1b4c3c880af1eb61c6c29e85371eae26ae1c08f5c8e371a4413595fb0b1e1c6a057c985005a497c7ab8f5112f63d2c29e805f02063d1403e826b036645e435e91772c06051c0b380af1e112616082810307b60f641ea8f5b1eae3d6487e95fe83d33d7c4bd8f4b00be040c0108025002214cc4c2866b0cce050c38d81e9079e0f6c7ad90b509d507a62c785331ebe3d140d9807d04d61b4c05887910de61c142ef86911eb658dc0a381b301e600840128011019e13b4275847f09de07a40c38f4705e2079238dc1031e8a06cc4bd8f4b00be09ac015871a930b14cc7af81031e8a06cc4bd8f4b00be041c082826b0056190c286871b848a3d340ff82e10e3608fc2ca8f5911de00b4010802500220f3ca1983ae8e3701f413580f30e3645fc37986cd030e0f641ea847f1eae43e47ac45598aa21564321426b84c200ac116826a92f700ac116454f8a9e564a135cf4b04e23d4c1358f4d00564412492c2731ebe00441f1892492ef1a7431b85a492df0fa42cf9320910f0f641ea8f571eb202243f243c18a660f02423c3ed0022) (ReplayFast.packedGroup 6 0x3bc78487df1e8d082e7a782cb0415086605782cb01623d2c0138f4300023d5c10c84470fdd08660138f430042009400883cf019e03ac0778f09275e3d1a057c2cb03fe3d7c0588f4b004e05f4acc8f43036200047ab826b01e600b400880cd05120a0c7a98f4d059a0b84057820b030e0f5c1e8847f1eb63d641d985f72bca13b20ffc0b11e96009c7a181b100023d5c135853d07b20c0c14b8f4f059607fc16682191ea50a5e18180011eae02c47a5853d004e3d0c13b8f4d088e0a5a181c0011eae02c47a5853d004e3d0c008830308070c041a3c2cd04750c0e0138f4301623d2c0ff82cd04aa3d4a0ffc00103fe3d5a180c0011eae009c7a180f30042009400880d1019e0f841ee8f5b0fda3d62058c167005602c4086c285045902c62998f5301623d742a18547021907fe1ec81fe841700047ab81ff804e3d0c03e81b101e609ac223918a821b00047ab8f5f07b2009c7a181b100fa017413580f3005a00ac00881051e9e0b2c11693ff0d9a1b4c36a80cd1e9a1bbc3c8876b05c2061c23f85a707663d64191859526c20dbc2ef8f5b088249ba073c14f0a5902c6013800102fa159c058828712f502c6acc88630ab618f4086400187063c24000853301ce009c7a1826b01623d2c1668f530416028c0d8812b1e8a1fe47a681ff1242089a167c6b900e9082e0138f4301ce02c47a582cd1ea6082c000853304d6004410c830484ab0044182421984f60a047a78f4d059623ba058c20b0002039c0138f4300ba00ac2ab854b23464ffc1168f5f1eba3d3c7a682850c1e0b2c7a981b701624cbc17687291649082e47f8027260a082c0538074841b48647a9420b879e03cc05680271e861ae43708131088201ac073801107023d742228f5b04123d3c105840701de1394275817325964e7c4db846508d628c2105c6c10e521ae48ad80a7079e00040738021004a0044067820b1e96155c14295d51ebe3d4c7a681d105da02c2105c0010a66039c0138f4300420044166917d1ea64bfc7a64209804e3d0c010802500220822000c0271e8603cc01683df06f211041c18f09260a000405680a70262452c1054001805a0f7c1c18f0906f63d5401d8027260a0de42208f4301e600047ad81b9026215241a3400187be039c0138f430042009400880011e9e082691d80f11ea6476c1668f4a80030f7c1c18f0907023d740138f430042009400882cb000206ac0db8f471ea603bc91c84c51ebd04ce12a8130800300b41ef83790882009c7a1826b01e604cc09880010ec904ce01382091e85039e1ef80270266152435f83831e1208647a580e71e9e4c14165807484170dec10540e7805600440738279041908661c18f090266152435f86e9228609ac11282191e9e029c073421984d60862105d3050415086610c8070844b4a2c10cc005044904ce0138f43005a00441678f53043202b40d581b11e8e3d14019810902163c2409983790a9a03bc7af82ff870213147ae4133804e3d0c0798441260a04ca10cc0271e8603cc10c42cf804e3d0c07981b7043304bc104c209260a3c22073c0271e8603cc073827d04f209ec13b8f5f1e963d4c7a683811eba14dc696914307061ba4784930524f903a63738d2c81cf009c7a1826b01e600840128011019e03a406880ed1e123d1c0a781ab025e4594000c54900025712058c0e71e9e02c40828f4a841b221c9818f5e820b09e44bd40b1804e3d0c0db807f00ba09ac1668105079e0fac1f680b11eb63d7c3a191c8820b009c7a182cd03fe039c7a781b700fe017413580f3005a00840128011020a1c643a09179047e0c0c2e88f5f04fa211c0678f0901da3d1c0a7914c81cf009c7a181b700fe017413580f3005a08347ac80e71e960b3410c81050e8245e417f83d31e8e0b269048f5a84330f3c1f583ed265e3d6c7af87112391039e0738f450212042c10c420d81ce3d140858109041a3d2c10cc55902cd08361f280e71e8a009c7a181b700fe017413580f3005a07fc16681050e321d048bc823f0606163c47b913b1eb61c3c26185490fa10416372870d026e485469640e7804e3d0c0db82eb046e03cc0be80e7030e11fc082820d1eb243e42c79184841b03cc0138f43036e039c0c3826b00fe11fc10681051e960b3425d8f5b03fe00b410c83790882462c9af83992249086629982191a5a3d7c38788ed0e860bfc7a3420d87d60f947ad84851eb1041613580271e8606dc02e823702fa04149978791005650147af81670a6615442a592fd1eba3d6430785950bb1059e0158230820b00aca0283cf1ebe0f6c1ea8f5b1eb2575c97e863f21f9039e37886bd06f62402057c6f10e1a07fc1668224804f09ac079802d020604140838f4500fa02bc20180e71ebe09f41448283050e3d3c7a98f4d1e960b2c170805f059e009c7ab89df1eb618747ac936107a6455a013c01b015e02e40738f5f04fa3d3c1438f4b00be040c7a282891ea60a0c7a682e103fe0b2c201807d04d603cc7a881671e12009c0a3816500ea3d1c35c86bf0d820c4438a873f0dda1e5c3828729053e0c040f2823f030e0f4431840278022050c05780e71ebe0a1c7a582c905063d340ff826b003609f47a782270a723d7402f81031e8a0a247a982e105960414201807d020e03cc015820d004e061c37980b107ae3d6c10f84550a45009e00d80af0172)) (q (ReplayFast.packedGroup 6 0x82614d8209053d08a60ad81ad237242dc18882098b760822105c2cb0b863b8c772828905063d4c7a681ad237242dc18882510413079427a8fec83ff3d2c143854726b507b607782cb0c360f8c0ff820b1e9a1ae438a82091e960a1c0f6420b80663c24038803b070e3d52104c0010022456c89d91fd1e860b347a98289060907fe0198f0901de186c1f18011010e0a0cb1590c700d23d0c7ab9305088e01d48f295d31eb242742d1853311b60cd20f6c01100ce151caea932d0c023d347a4858f0479059e13e91b71eb901ae06c8f47125601e41658f4f002201ac097806501b23d1c14590b503d904de03c82cb1e9e0044035812f0fca3d5c7a18447260a3d0c03c82cb1e9e0044035812f0fca3d5c05380a3014a04dc7ad91eb00ce3d2c29c893d126e0da209bd3051e8601e41658f4f002201ac09787e51eae029c0b381370542019c29c8f4a82cf1d9c3b585490d86059c9e0412f9e1203647a3812f125607a60008011027904be7a1930505963d3c13c8f4b04f63d4c166827d1ebe14dc13b8f4d22fa456c35c870f0a92028c0978167800601ca09bc01101a201e41658f4f107e3d7c3f280cf1eae0f7497783231eb104ae09b812b1e9904de2e1838f046a4a24881412b8e2a1654095823d22623d22095cf4f050a5182086c32307aa1d841b4853d1e9614cc03087550e2a02040008011021a3d343f9859508fe04ac7a78279045e07dc11f82e121663d12095c2cb0f2e06dc0d98f4303223d12086c32307aa1d841e08368821706bc98f410986f63d5401d83811eba01e41ef80690022033c3f2943301a203bc7a7944b00e23d1c307858f0d721b043b687290aea42dc7a9410589e60c440f240e780220e047ae807900d20f6c7af80211e9e029c1bd8f55007601c435f8705015a56a47a3815b09e60794188823a804f0f5c01340af80163d6c7a38f09029e04a40b984f3136d0086078883e80173d1c784800b0042499c7a7400b81420044005827d23d5028604480791eb23d741e8802787023d5a010c06700423d2a005cf471e123d3c0108f4b004e3c2400580e6804f3d1c78480110d36002c1874021a75e0832005c28705123d2c9d78f52800300b40008f57015e3d14084810b00160f3c1ec83d707a23d7c7ad8f5909220ecc1d6859f0c861a641fc93d08017002c0f48f468017043409b8f5f0416002c7ad80a1020a059c7a580011eae009c7a1805d04d60084012803326263c247a7922303fe1da43b591430d860894095807483ff00047ab81371ebe002c7ad80331e12009c7a1826b00ba041408680a10416488cae988e31eb107a608681371ebe082c0058f5b014204140138f4304d603cc0d58302826f00047ab81671e9614f40058f5b021a028408280271e8609ac0108025016206ac9478f46821b04140b38f4b00023d5c0138f4304d6043409b81e91ebe14f41158f5305023d348be87130ed64c9445f8f5909ce3d5209bc0cd020a059c7a5800b1eb600047ab80271e8603cc05182cb1e9e082413e8277026e3d7c7a686e90a7a08a20f4c10502ce3d2c0138f4304d603cc14482831ea63d340db82cd23cd043608281671e96002c7ad80af1e8a009c7a1826b01e612447ac8081021a07a47af82891ea606dc8ea41e9821a02bc7a2800b1eb612447ac847f020a059c7a580011eae009c7a1826b0a7a08ac9948f530b2a0a047a6410d819a04140058f5b004e3d0c07980a305963d3c104827d04ee04dc7af8f4d0dc61dbc086416780023d5c0138f43088e059c29980271e8601744bd82791e9e0b2c135827f1e9a01fc1428f53036e45e48bb8001129d04360578f4500023d5c23f84910fe63d62082c0011eae009c4ad40e987ce599a050c021004a004406891e8801700ac0058f4b021a3d4c0058f4b020a3d3c16580271e8606e40008f57089212c40578f45021600ac118822d08c62532005c0271e86002c16680a11ea5002e0ff8f4f00023d5c0f48f5f0a7a03a40138f430372112413580f30602002c8c540a181423d1c0ff8f4f00023d5c0f48f5f0a7a03a425880af1e8a009c7a1826b01e6008401280111ea21fe41868f4d28d601fc14b80d101b2033c78483f721d50a5e0dc84492a0e1d92050c1ff1e9e00047ab81e91ebe14f407480271e8611241358011052e0284115823a852f07fc7a780011eae07a47af853d01d2009c7a1801108060a5a074c0011eae009c7a180f304ee09ec7a68f53059a03a490f429780023d5c0ff8f4f004e3d0c0dc844904d603cc008926d0ec907a60ff8f4f004e3d0c0dc80011eae112413580f3002209f40f4820b068e462a105c02b00fe02044a88f4c83ff009c7a181b900023d5c224826b01e60b2c0ff8f0900663d1c14b8f5f04160c0e0a88764841700ac10542978596009c7a181b900023d5c224826b043314f405841ff8596009c7a181b900023d5c224826b005602c429e8f5f03fe082e03f80811e9a3d64141939a83ff009c7a1826b037200047ab844901e64c143b240b1a52e2cb41b740af815e07fc7af8021004a004413e81e9016203c406740b183fe3d7c0138f43036201f40008f5700ba09ac1e783e907de1b547ac8f5b0ed60c8c2248366815f3d3c0138f4301623d2c10582cd1ea602bc12a420b9e9e02bc0588f4b00023d5c0138f430042009400882191ea6082c1e7890b019e) (ReplayFast.packedGroup 6 0x3c2400381ed1ea600147ab8069014248e2058c04d00d63d2c13282cb00663c2400381ed1ea600147ab806900220f6c1e98f5f1eb20a248b5400780020044003813c80eb4a3440f4007815a00147ab80331e12013416580010022051c0a284531eb60f6c7af80a123fe07fc7a987031ea205940828f46800b00040088075015a0014117800680eb01ac7a58023009a09940198f0905961a9a011c53d0045001e002806500ea0f440038f5880eb01340358f4b04ca0b2c0588219004714e40138f5e800f00448b5804d00d63d2c13280331e120b2c9fe8f5f004e0a0c29c8f4d22fa1c4c8ad876b0d720dac003928a800b0d94026806b1e9609940198f09059600447a180050a66008c7af802707c6159c03c86a707ae3d6c00584f9088e01d47a9869b247213ac9c993b080eb0b3469f870f22b6152435c87d100064a2a011c0331e1201340358f4b04ca0b2c9fe40059e8601340358f4b04ca00cc78482cb00b6008c7af853d07b20864445913f22ce1e5c002812d247d008e7a1804d00d63d2c13280331e120b2c00880270a72222c9f7916f22c23d647ad800b00463d348be915b0d724c1403a4023ac5642742d1802307f61e92038c1b71e86013416588d280d701ac026827f1e9a01fc1428f53050e3d7c13082cb00663c24095860f1eba0e041c38f571eaa0f6418f803b00e2472c35c81bb036606b43b0810d1eb63d147a383671eb213e422080e8825709841438f5f04fe3d341428f530256033416580331e12000409781370d721c9403a90b71ea23d1c3dc9304826f01fc16580331e12016c00887150eaa1db43cb892f0bb606ec0d98f470d1e0bf47ad8f4509f213a411f93d108fe00543558f58825f0a1c7af82851ea600cc78483d907b63d5c7ad837b1eaa4a343608729216e1c1a095c0331e120b2c03f805b0002163c2ca8f5911b63d5401d80710d721b043b08729025642dc7a88f470f723d0c0db879707b60b22095c60f0b9217147ae838124163d5a035c067002245ac7ac812b00d63d5a095c06700220f7c0678079135501ae0338011071e01ac7ad83e12baa033c7a68079004e3d7c2ca8079004e16a4447406b87a20204033804d059600cc784806b004e3d7c134812b05a2472c2998039265a3d22095c0331e12000400881bb03723d4c7a1812b027a1ae44ae406b809a0b2c0198f09002201e406783e31ebe14d4134916f1ea223440dc8f42809b3d3c02693151eb901360198f090002004403c804d0a6601ac7a58229266609ac7a4803907be3d5c29a8f5f00e20fa41f786b91eb23d6c3b0891b2ba501ae0268079002214dc29c8f5f1eae09f48f1404d809a2224026806900ce159c933855e809b01347af807900663c2400881371e9601ac8b480cf1e9a04bc8be915b0d7207a209bc22b009a3d7c03c80331e12000400891db06e63d5c1ee8f5906464bbc3b586c3225e3d2401c825500e604dc0a3813c845701e400882471e9608a413c93331e9209ac12a822a84d700cc784800101b204dc2aa8f4684ab00cc7848039079e00040088f6900e23d6435c83e70ec23d6c48d836c848f01347af8079006600440359169019e3d34097917d22b61ae40198f0903d301d40a381e9260901ae139807900663c2400880cd079e01ac353822b8fca3d5a035c0331e1201ac09b404d80f20044010403381d600cc29983831eae08ac7af838b1eba01e4031800100220f8c1c480cf1eaa0a1c1418289063e3d2c7a68f5322fa1c4c026876b1e860dac117c441028900ce075838b1eba08bc1158f5f00f2018c0088247006600847a740339e9608ac7af838b1eba01e4031801123220e2c7ae83831eae14e41158f5f00663d1c14182891e9a3d4c8be90f7216d091e1c18f5707163d741178f4b0a7208ac7af807900663d1c03180110c12091c7a783e3019e0a247a983111745091e115953f1ebd08be1158f5f07163d7403c806300220a1c075919084570e2c7ae822b0a6a2422115c383071208bc115961f1e9108ae1c18f5707b20e247aa831f06d21da48a1822f1e9603ac0318011048e3d3c115917d1e9908ae8b48277045508be11782351e9a4c1c9fb8f4f1e9209345ad422f87063d5c1ec838b1eba0e247aa831f06d245dc03085c300f200cc7a38063000200442af822f00960804018850f279a3d0c89793ff226206ac7a78f4d1ea60b2c496422f8b860e2c1c1855f0712532c9ff838b1eba0e24b4080eb00f2004448b91db04f208ae1fb82a484530044106c0f123b5082e1058f5301724cb47a486c10e5208d47a680ef27ca3d1a105c0b904a90826068807083ff0b2c00080110d7a01d40a3813d260907b67a181b711cd059e283852e804f08a47ae85451eae14cc0ff80eb1e12059c7a78f5103da082c7a582651e8e0b2c2e18ee31dca056c03a95b327de1b0438280ad004e1ca41048f5b06220832114c1ff01d63c240b38f4f1eba0f8c30d8f5103da02e47a382cb0b863b8c77286050d1e056c03a86bf0d821c143948381070e3d5c7aa82291ea648747ad8027035e13cc4b6420b8172151c11941ff87c63d7400881ff1eba3d440b38f4f07163c24132805f03da3d1c16583e30b8600447718ee502b601d435f86c10e0a1ca41c38f550076082c1148f53045e033c115808503523d12117c06502e62022115c3e30022033c3d480a122bd))) (q (q (ReplayFast.packedGroup 6 0x4d4a264ce3f08ea290a262c5ab0b4a130e14186048977172c0844487a97a13ea231c45f01fa54c222bd03b05c240fa228c63925b1113e0c09606880713fc11243c388062d4423284730786113c96a858913a9113e2c48c74879f446416a43c388e612942b383cf05ba27142c189d70786271a1e7d2010b6e11942398567139e0b742c190d718ee0f3c63e442d9dde47c2201cb6108e22d421e7c5cb0cfe12943248fec879b170c83086a48787197427f85b70c921a1415687e32cae10b435443c189b20efe20f92b0876719fc8c1406d80da18f4afc4373895645ca1b4c15724350d760aa9594868f13fc32d8634866b059c9a9805122f50c5e2a395f0860744843fa87350f0a5434172400587aa0012180c01d0056049a17fc0b924d50386070809c85fb1a143d942d18b0e4a82167c3d709e6110c1b3966508f1058690686a0814f1d8c35d8367014e01ba09ed5f502c246d4b1c813c859b146c0398f1d06890b2e1ee83ac859303dc36c42a1819602dc310840c853f070497a81f0852f1f24317851c85174abc891427f81fe5562135c0e10137013c04d4265884e1094867425d8cd21a7a12ad553198d091e2e085bd1901091617690a70d6e0c5a11fd4931d8508ee017824304920a0c9e742358056006c10f422f8bc61a7a115c5e70bc908a62c492cf0cf5089619d93c884330d7421e420b8c5e430a104c1d7242d07b6257868c83d319440f681e9238e2f4a0ffc4af0b721f220f4c1e903d907ee1ba937883db19345f641e983f607fc0f685e903d2082474885af0b8618a410586150f7e1eb42cc8d65047231fa105cc7f052a3702104c5fb0bf2542426a925706ea116cb11887d24b907b60fd864f1d1e3a8432786511cd635a492b82eb1622390c316864503d907fe0fd86510c9e18b432281ff03d217a47478e6b1d422c4492b8e4305d635a40f6c1ed0d5a320a0ffc64f0ca6343c5f0864b0ace15bc10481ff09ae1a840e5950906ea116a104d37b129507fe2fd8079216907ee2f7864f17c907b62568b1883d31ce474941e5a796079423a84771c69002e0058f851eee09347c041e5a79639d49e584731c7907462598e88836f3a4ca7e8eaa825704ac52a8a3108ca290209bc1c929e504be0978f9502b23c62097c153029a3c42095c12b233628a2095c471144904367738ee9284d04262db856909fe184c3e0851c820b12842d98397077e2452076d09b111903a620b963a81cf17041e140db8b820244257825c81630d5421d863d258502be2e195ca81430b5c22287c480eb08e4ac54071839e13aa036c3a50b5501aeb3984ad09523942026d17b079900ce34186492a6d009e2dd85c50a061c7a011c289262d005607f90b280231c8c44f82f505f627e2005c00b20ba094c81b400b84b2093c819400586424c02000c00b1e96000400289611225002e0028001016a2492000c00501de0054019800500163d647a380231eae00047a180b91e1200447a58407021202bc7af400b80023d0c01983d507a6002a008c0050172243c0008f4300663c240a780271e9e001406880b9002201b43608729009a3d349f2823a809b1b0439486b90eda009c7a7801500463d5c0028235217214cc2a58f5f1eba183c85b8f532266440c347858f0bad008e0008f43000a00cc1ec83d701de002e7af800b1eb5005600080331e124c1400a80011e860014026802303560912011c0230009013603f807d1e9a1fe47a2402381a200cc784805b0f2e0b3a00ac0011e86001406880331e123d4c0db80231e9e03b47a3814f002a4e3c7a54023800a03440198f0900b600047a18f53036e008c8bc870d0f2e1ae400a8f4b059a089200ac0331e12005401c8f490402001405c822c802b00047a18f53036e00cc784805b000a034401187970d720052011c0011e863d4c2288f4b059a218200ac0331e1208240024001800a03c400086b9120e0012000c0331e123d3c0ff87030f1a01340008f5708a63d6c7a780331e12110400280d1017203bc7a3815b035e13cc0f283111ea644cc34780e7099100067a7806b1e960994026844100021ae43b0915b0046089c00a836a800300cc784800501a20004008895d027901ae0008011027a013400280b900d63d5c227845726c501ae0a3800501a202e40198f0900d61ae4036890e80d701340a38f4f0882001406880b900663c243b093f92ba63d247ac806d041614cc1b693eb07b23d547af88db03f6168c7a6404d800200440a2402781e20012003c46b08e2368a002c007000a3d5c034804d00d63d2c13280331e120b2c02d801107be02840138079019e0a0c7a6807f00e245e435e807480e302840028f5700d20f7c008802700f2033c14480711ea502860508f5901023d7c0028f5707be001c026806b1e9609940198f09059600441c081ff01b63d7439387b50c1e14dc26281d10bba0be47a940a19ebe001c0028f57009a01ac7a5826500663c2416580a11ea602c4aff83811eba07b441a845303763d6a058c06b002200147ab804d1ebe02847a98f4b04ca00cc78482cb00020dd40a281ec814300147ab83df000e00cc784801105fd001e0028f5700d201340358f4b04ca00cc78482cb00220f3c00381ed260a3d4c97f8f4d01423d7c1bd8f55007601bc1c086b91eba456c29b917c814302c47ad804d00d63d2c13282cb0066) (ReplayFast.packedGroup 6 0x23a23bcc433052224e4091896c886703b4148886900d201940318813105e21f4460896d02f2043c0e98853095a10cc209841112aa2514266845a886710cc18a474f89fe3e32219c06900c61d2c3a787790d6610cc19c838d080a159c4c190a911752306148881301da20bc0fac1f513f121f646e82ed11f1204e076886908e221f44608813101d230644088c108ce206a460c06900ca3f149c984d5096220c42e487f113be209243ec471110210ac233813580c601940bc886900d204d443e845b1182570a43ec86910fa2334460c2ed11d521f625882eb03a6495c266887d0a8a230209ac1d301da21a4034806700ca018c9d28fd320ea40fc79988350ace596c7c39209026a41e241ac3150e9a1f5c33888350bda25bcae184d511c12856235881a940b0bb418a49f980ca018c0bc49df8ada277c41649e190d2031406182f5061a0a62076c147018602d40f5806500c603b214cc0650532111c7e9429980d2019c03289e08523435c450885f10d219f42c1858b018a030c1868893018e181405a82a905ea01a4033806320ca41f483a8f33207e0a4414c93fc93c32b747ee4603818e031403480670cc6180a4efc471080a220229fc4ff0a7d275e2c0937e8b8b16bc2e28612938f128c17e49c580d2019c28685ef285926ae9c5863d2561261609192ca8b9301a403393b1287e159c2e4497b8c8e50924b7c6510ca62332431c63f0c7619042b094ed10c525b6031806502ed259e2d285ab0506083a295c3530a51080628582010a552586a858c7308ce318a40bd34f25ae2c52192c0852829003e40b800f0649257607f9390891f123c1f3956c92b740647c281951ffd256632386491cb51c8e328872292a70a5453841e58ade2e9a095c1e502552546223844520e1253e2228447211d253621882ce8877048421d494b882a36921a2c431008a0d12213c4431fa910963218427084a00c24a4c471179924f66978deb05da363a276c69f09d924ee5738af708ce2ba249bc46708e22f52498cb9908ce2e6a496cc1316c20a545d4492b8b12222a0b2c16508b9249621a90e89243128428185c520a5151e350854709f5246e06583ac922f129ca4149158cfe1a146c9491382a604ca0a5c14b1e65243e2338a2e921b19148d0490b87d256f2484d0e72a69241e04393fa8fe7111430a47af8fe61ebc56749019ce23ad247fc58b273d23f620f845c91ef37ec25684ab15ed23be0488f6291db23b447789f508ce279a477c46908ea341a476c9e519d611bc67b48e7a1e61852131c07f04c645e2111cb7116f611c45b542178446085a472c70f23be574a471d1cd2635234e22184451fb9234631d863f0ab923164628e230b823262462c5bf0b7a316a461cca5193216d476448bf8b7e22ae2de8b4e915316e43f1489fac7618f495b43cf879e0c52447c5b7266d22360c087328f7706043da46338c8e53da172c7350f0a0b9431987ba80670604342803309e60a2a399c2ed0e661ed2445c353248d221e2be9394860712d418142f38cd2135435095a705e521f647e88e11276215c4ac848b85da122a425c2ed0bd9211e78981531f2d20fe0a88f0c906b0c548d2919c85df116c87382ee903f2af42518d3882cb13ec0b281bf0fd90bbe1c082ee891712b40c0841309151b9637287028917122cb0343038302128c18147f788c255b422f47f38f5e2a9a3f7d2f1241d1b9637286148f5f1ebc57282fb15511fb6b1181eb09f51f7e0e995908fa312a4a2d47c185da473a3dcc1dd26951ed617696068f5f0bc41768aba8f53199420f9099099a357a3d3c1dd2ad11dc6b3a84ad094a2b623b4d41b1b9d1d0e20f84d927c219a46af47418d42071c0b042719f6640740a48fd284db09c4136903a8bf317e46e78b2703ae294239fcf9d09251c9e0e3927e8e4b22a445546e7ac0e0b8c30a86e722f91c8e329864d1a111c7ea498eac8243046c09080308c3b06a430e471d8b76535a2a3c0ef0a8d0d760d4835c827b03f409e471b8cae51ba1d0c3a12ced1c6625089148e2f16dc88047138386496231ac63522551c46254929c8e1f0f449c441e989de07a2385c0f10aa51c1e28696348deb034c92d46f382be45b236cc14d2bb91b4e22195da8d9b105cb0d46cb8cfe516235bc68126f91a9e25494a08cf71a0485d4635a6fe511a318c35525c518b624f9004826f124409b420580aa081230ec0d52cf918560d896128c0f093cb0a424b8506168c1254601850a08ca2fcc5f903b2077c56f45f9a87228422f4c6471301179634287ae8bbf13649f1944b2555177617685988bb71cc431c910a8baf12dc2d045d1a312581a26ec4dd24c117262e187f68b4307742a2459f8b72184a2ccc2ad11bd15d6b04922d087115ce1a484368ae3128c0c094da8ab319ac1ba94308aaf172c184445986ea19ac20b84588aab1914a0945518ea654a22a6d2dd11b64aaa2a5c5bb0f91151e1f18022890f121c21b4545ac4a500a2a1c58321c115061c4817286df3aac0c08b448447088c76b85cd1db5088e2e385cb1da5085e76c8ee10b8a3b7a09ac0d3006a01bc35c86e10ec201ec02d81b907ae4f04224915f002604d4111836e807f07e412c803f042d14b6335845e8a4f16c42df8c448a4749cc24b425f812212bc85e825e89fb1704b3544f586a64b0a265c3a52c86109c0938057009e)) (q (ReplayFast.packedGroup 6 0xf94944448d8472123248ec1dd021b0244086490789ca05822cec2390b391e260c084150f1112361cb8415030250d424648398952243239bc4d70e6d1e263c48838842308bc108869c920b589c34f45478a8e1a72122c295048923e614a895a91d702e486a48e9a5ee1a8a470c6670bde1a9246ec1bf0285233605d80cb03d5231e2599116918319842a3946a91770bb40ef93730b31018e031936c9163018c483432580c60c92212c0630849151e03185468877018c21d420580c60812090c0630241099603182649143018c9ea489b80c6544a449c0632acd08ae031822a9113018c8b5488580c62472440c063221d008603180208047018c011487d80c64ab22f5c0630bd521de031957490e3018c8e8434b80c60d2a434c0632281217e031916890b7018c97f485780c64c62429c06324712146031923a909b018c8f5484380c6433a067c063019d20d603190b48063018c018483180c642b2417c063215d20b60ee93ba8ef3018c33084d50ef120a60eb831a904b0a0411748218bc61d1434e86390c6e12543fc95c6903b080cae3481b8c7618fc158822f220a571a40cc50d2b3d17460c085d0902f0ab417686532a56119c16b84750dcd2056329890c85330ab499d421185320a0410888032c1d0a6692282992b8d204e1cb8816901f018c2f195c90ffe25dc2d2923b0c6e08ba404c02b29dd200e31c956d091e49323bcc547238d180e2fb82428ae3027c9a4805102cd158e03191fa8867018c2688fa30a8e0d36268869c85534eeca74871c8533144ca9940af846e02ba103c5ef26a907ce26884fa833f128ca6d41338d06432a076c1bd03d5031e1a68436818b0c7c1a040c3896615c205acf2502a63eea034d3b50ce9019e23f83ac80cb190421e406380c603b405a88890266160c16f406383e601a40328067018a030c06386670ac24e4c4e2937b12ca157c2e18063040e0a644a0893f033e0e3430983390f7e1e6c9a74299826601a4031865108de20a4410838d0ade522a103c133105a11bc4a141f380d2019403380c50186031c3338561272618f44e2939f0266018c417894512fa0e3419c88db00d20194236888107f2249c0f9849312aa04141cb8443088a3f920f9c4b109a204144aa40c7826603b430182de818b02d444440c3816a04cc2b180c326fe4e7c412829912e5030e05a80c3080a220405a8133018a2024440847708e611b47e040c58266209423b8972818715fc0628974816b02d4103939f1142081c06180c5880a07ca061c433110a02d4103939f055202d4103939f018a14cc0638605018615a444940c3a73e019c0328fa90ef2030c7e3853d1fd5030e06280c3061a018c0a984471e7624144a3477980d2019c03280631e82054c16c42a9818a030c1868533018e18140998869105a20c440785690b960bd484b4207840e226a05ac2071136159c219858b110a216c44985b7018a02d41548133101221a4032806327463c5c3e34433840e10cc2c4889a8867081c44d806900c60e341aa81331f522024438846910ed07ce44094ff03e612dc43b4291a12e414429c9092840f04cc4048207273a193c449856d0ce21f743a9885b10d2019403182951e2e4eea103c207052201a4031838d0b0e2212148c20702662024442835508ea21c2103c20708660a422e4c2ed2b1e429a219c8930533101423b8880852304cc4044207a8a21f543cd84ff0ad64fd419c86090a3219bc299806900c616341c641f58d0656c20d8c94f1fbd05ae19c92dc826705ac099887100ca018c0fa416b81da01a4033816b052210e421f86390c7a06c41c38560836303b40b5829110be06c40e992e5257a10fc19c82070c8a586432986710faa1f743eb879b0ea60a642198923289e25a2219c869277650dc4584299909a25c448f89630b7212bc14b4291826621c20d8c13310e2048c219419f8ace15bc9bd893e826701a40328291040e1de4401813310a2210c22d93930962067c42b84d508e222020cfc5c9282e2132099c0c5016a0aa4031806910d203b414c831b0e961be42568065026605cc90490828267051c0328063021e05ac0cf81a51f763c940d880f901a604ca14cc0ed00ca018c0e982989007119c1034779840e0a44076886900ca018c23888811006074c18881730586119c3bc887700d2019422d9393096217243f889872c31200e42f820710d20a44238888100d201942338803106a0c543a490b10ef250bc3e2860f0962116c4a1477980d20194450877910ed200e43482eb05ea228492b88768ef3135422d40a3814601ba216c42d0635158e2c088888867030c05a806500c65a1c0b94207840e226a14cc2c102e50a4607682dd080a2204238889a840f0b7407641f5824605ca09ac5bd09fe081a076c29100d2018c0768433026a20bc40c864503ea0a6440d86510ac60e3420292dd07f2159c416881d102a19c42dc86830942467a2b1c29101da04d4417843310320a6440d865106720d541a88821102a513c412856313ae271441688290ade43022b1c0ed026a0a44417843310320a6440d883113c2203a14cd23524c6158c8d88815067256e441241f581da10cc09a881910d222040fa92911f8a20c4258880f0b42200a0fac29101da04d44178a15110104d60fa896d02460a6409a8778853325b4091843310d2231c9d2829905da) (q (ReplayFast.packedGroup 6 0x293c3d991730fea12c434a8b8916ca19bc1118d2b0b9a2fca5c4d44b11b650ac2944b65883e59e494090e721a64b0a56ec357069221c24fcc66b06ea105c23192b892471904aa34917839e072c22d48759d6a12a42578cde8ed318d458484ab15f118d625684af1bf917ce6ca84ad09562b422c8c9e5095a2632050c0a107f610142bcc917176612a453c40a1814215e499f89f88a1f143c61f45278a4e308c2d88c248a4f16d42df8d1e8a1f34d403a8daa88b30cec9a840a180f2159c31a86451b1a028454e8a73151a29dc17a91cf1ce2074c4918a808143101433780a105be3634322820d08b2048c97287770a1e170c7738bab0fa22fe2287c0790ace10e421f850f0c7221d222ccd8d1dbe11646b1847116ae16fc5f74459841a159c77387eb0b8624dc2588558854f149ca398dd6841b470cab140a180f2159c31a820d153a36345468a730ca619142b387af14ea1ecc156872d0fea17cc0508a7c841b01e42b38635041a0a9c20285671dca3634322845917562fe45b18b950b2207748e782ed16f911661838d8d23862e2482f8add16ca0ab432686450f661f8c3f5891f0e5a1fd43e284b1014211645e942a7880a0a3432282a717562fe45b18b95130216462df85b51d950a9e183828d1b1a083432691c3054e170c3b48ee7246a1dda153d58520be2b74146820d20fa16441538b6587f61dda153c6450fc60a9c48f87c5173916463228b4b16fe43442df85911af52b767688b64841b083403c85670c6a159c772840515b93b9e322864d23863c82772c6d10c452b7676f91c3060e36345c48edd20ca417c1568ee504a22b72772c6450ace17cc49b4b898c8a2d2c5bf906520be09443e88b889dc7119c5ef420d880a0832768cb7704722d22106d1512b0601e42b3861f041a3b4276fcbf908e22f4276ec66f04453b660ee85e4953b2a74a4c482fa9a620ba768c55f06ea24da75acaab094e2aca756c4b10a89392ea4f8b269ac74a7c63285b51cad357e6af8cd9095e2ab26afc4ad09562aaa57fcd63095a357a0fdc66b03f5251e57f89471c9513de71a84f717892b7656e8b588b3b0ab42ce4e93950a12bc5db4d018ca2194c680400181220002748c4a1094e3a3a1a6c63706993a3617a86769d1310744214e718fc642c4a0182f509e6473a57ace0d15ea128458e4e0d895e128c706472789a21c9a39cc7392a5d0dbe1b78d908e4f1c9c3504cdd895e128c66e4e6b9886375c11c8d3c9ca72c5c2508aee9c87310c6eb80751a7938fe2518e06800304440004e3785ea54a49c092e690c712b42558af48af3515410d857900b201e4282866b10c6190c21188849c6b12b42528a809823470c34a448d855a12325f9cc1117e62e3c54382e517cd218e03c856710c60ddc438473f81fa04fa1a6c63d09a21cfc1a64dfbab9648a46fac5f50759327e53b8b7f03022e7264ecc9d0ada42aa64ecc9d193d350634286811a8132762d785bb1939379633f86811db9271641889c49a672a242b68a849a5b34cc8ee85c71a5937065e4856d1799364e97391dd0d29361e6b5856d1792119c5ec4d6b979a119c5ed4d63975a12bc53d4d5f895629e26adc0eb22b1353e4a4856d1a5525264a48bf49a7734ec5d342a5819202dc1524d3f937615b44df4d3b8ada2e8a699cc0d0ada3012696c56d181534ae60d8bf0993f3b442da8c9e9a1f02e4066840c9a13556c5b1450b86aa56d4acb863d0a1628ba667c0790ace0d2c43e8528997f32fc5e28477136132fe238951088770d5421d4cb99a9611ac6a74cb79ca611ac71f4007800e36d42338da6949f52fc23894c2933f267c0eb81dd149d10ee2b3959700f214a431e850b0875329605d80cb03e1320e6ad846f140125be4b794fb1c6d2bc62558af092d34b2c4b492dc98ef16f4ae04c5da5964f64b17928124ea05e2625c5b3072e060494d4c3d987a15ac99a8477137530f64dc847717dd30b64b1856b266a306e2388bc8965b00bc00f821e962b2c546014afb95f62c965eb846b17dd2bee99a846b15f524064808e8c96334f641f38ae6962b15ac6054afb8ad62f62573c4192c852b762d88b5c9587128457d4aa788ee294e23589b2948710d43214a318832190a517c97308791da632286950fea1fec3d9875306262e6c2358768944b42845cd49e187ee27824fcc405126f24dc4fc4a15aa2a392a4fccbc108d62f124f0c409019d25ce09289728a1f144428749df89d6275e0e484988a1f18f428789c5824210e24c3cac3097a2b12264c4c908ce11bc519498381fe063a4bec97d1ce611bc529497d88ee11ac51f497589aa151a12fc5c104bd25ce08e803092db25b45eb49718e6e20d2269c4fb09a620d24b7c46f08ce28aa4b6c46f137125a61a4812092cb16e40fa496397de11c45e349558e0e253e9ff964a928f2bfc2568b22928b1a045fe44218842226a4a1c0ff024d2506308860b294924fe0a4914685cb0becad084b503020b943fa4939a39e1f7e3ef9172890f105c24392b88e1b1c348be4923ab221faa46bc12d055a0bec46b88de8f8b0bec858918912461f1246bc72d11ae1cd4491c4b11246581a493c5450e6612c4491c17d27b1247e0c084a3123d096e14a825a923f1f8c8c487cc8be719643d991730e5a1fd425882d505ae1a5411081290b8624222f8c5f10be6033a1f2c5f126d2) (ReplayFast.packedGroup 6 0x335a531cb3914c6370476a45178a2e510a716cd4112192bce50f8af31c5938fe2da85af188d38ee2d787c892470ab421743718c76248c1b8887099cb16cc6724e0d8d02357c3d98e0b8b6a16cc60e4dfda5ba27a26fbccdd155607d45584d978b6a59aa6a3c68118822b546db947f158e128c6cb92df1b652ca66a38c3695d737dc5754a0193aa4ea45004ae195c2077c5944b2396465104a078dca9bcb034c6f242198c8208624bac66912e9181e06986068417189c10547278c761c9a4b4c57d299d07ee2be81fa924b20044b4432b86562492389c0ef0e25256632289589bdf106ca8742978c8e0a5a145c68505150b3633f91ce802f016c00b403980720b32073c4af01cd0dfe1ec837e9bcb010492a4d4b806e475a1a3c647068d082e343820a85930564164492f81ba24ba353c5c10d4d2c8e56d899d03be2c8a4fecd4b08ce11d44fe4d4b93f611bc6a54af395e6338c6e0c1d72695368e50f84af13412c6657383af01964ad458c47278c821c9cafb4c5f98be218a6d0c7250b7e229a40bc817086d1b3620b92b90d9a047444d4abb99d212bc55d46a995ca12bc6d0442f8c8a1404860842f0d51364e72c96211665361e72684a9160535c656784a31ae1274625189d09b07128c4864ced99da12b424f8ab099db33b42518aac9a7f2ad42518d0c8e83106426887412bed2a3e54784a3186534ee3ee87530fb61acc14a96410e3934ce40a8d1484330ac44b9821910e1317e0508d5f158617cc62f87689297252c6d14b1b9a662c6c2508af29a67128c2578e0a967f24343288653296211dc4f3494581420ce41a8851d10ea384c32990c111eb527c72584af1c2d205e1ab834912e620c421c451d8c8a1f24486879d0c521944329851d19fd17ee1ba866b082e118c95f443b96be15b45ad42879b0615ac6be40a18876205c2b680a1050e2dd221dc8f50142205c2b78b72814302842fd843b261a251440b856f16492bee2e3871a92db2a9c5f749458bf610ec40b856f00f21914050898502464c345fe8bd717c64b9421c8415176a18e486684b1097a151c60140a1902e02842fd843b0ade58644fc896c8bf710ec40b856f128a10ec40b85fb0876205c2b78afb178e12ac1fc8bb495f710ec40b856f178e2ff42338b3f174110ee57d933f08752bee21d8afb1bf934b60fd94cd299d10ee40b856d01422bec5f884771a7e10ec0508afb1a9d32767318d551b624ea46374afb993a23d440b856d014201e41438d33180a370434096210fea34ec6c38afb1a5a50bc60548179b26205c0508def261a39c26c9cd9301422de26c9ce0d102e4c3470680a10e7201e4337828715f64c2414380a1193a370469d8d33095a19146f286810fc642c40508c1505ea364a706c8171c7e028403c866f0c8a2e9c5449309050e048c4c28e3b25ca10e4706840f0c72394c258854709f6074c3658c149ca702845dd8de50c8a43345f44e3f814223d41438d86902f38fc47a8816993b028464e9429194538fe40b80a1137e19bc98489f908de2f6a688c4a31a2137866ec856b1bc11536266854c9c770fe49ef4e37828257cc700c41d08712f9e73d856b1d01299673692df1c0128fe5328a5c926300b41d7481781422f3423a89be850f14cc05086451bfa28fca148ca3050e2f9c57f868d0e7a24c440b8b6b17962d449d48b82902f1914346873d0d6a119c5b6881717090a1e2b38286947f37f451f856f17ce2ff45e38a8316e62e842568467167f2f5c5ac86530c8a0a5433b8e3705d6495c6014a3f814228fc54484ad179928fe0508dfd147e2de42998645174e3b1c34686b50e7a2f3440b8b9095972adc59f8aa115c24ea45654dfd8ace37f414389369c63537c5a84287a99e07ec100c287040208b26fec5fb1bdf02844a44de581423032513ca270ada58c2677ce53095e38fa675ce31095e2d1266fcb5127762e625f3c6830d02363459d8be6947f379459d94f48a1f143c6d8490f921e38ec23a8a3e9677199c21949e599be11c423b89e488132cec2048cee967711c42358cea944f2cec2b58b32915f289c45784af094637ba57dc3f51bfa39a2578caf115f629e26fbc49d15d92bee2508a7e95e312bc2518bb0811f2bec0478af095872b0c58184ab15e52b0e25684af1bed22be5138ac31275218e43188ae9cef2a0c2578bb49a0b33fc23789ec93e7341423789f29ce32fd42358bda8bf715bc4b1428580f2159c333854709ae20d42fd95af050a15cc2af863d254539a692b92a5238d37f6203837524ae13548e391ff08b537e672c84671cf5365632886531a0934d60bd80fd02f132de4ce84af143924067e981531e6522be6fc84af160915ce2af855d06f654b2090c4390ae60482436c1d70d9517ae73489008a171384902440988ce33f2177ccb708e239da05fc0bf115d09762b58a3881430284202850a81431014204886d014224dc03c856704ba48c431191ff24320bba12ed6390bd60972695c6850d022e3a50ad4651429028620280a1185934063278d0099bf27ac23a8cee987b18fc15882b3184b0d2c9614bf3971615ac5c64b01a896236c1c6486d880a21b257dc08f1601267e4cf91ce90db21b4285c0a10a1630f49868afa97132e842b58ba28a1701e42b3850a96cb345c2388cf290db19bc0508edf10da30b449b8d8d297219142b383fb1be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c341798c5e8c5712bc2508ad68bf31204340817f01424c34315448182fe12041fc85f890572c14a6c8b08902731bc2338c7c90230ffc76347ad8b6a4ea456088148bf324dc2c8c12325c912060bf8591283a12042da85b32986119c627448182fe17e42c8941d080a12022fcc0a10d0217e4315ca4f1be220522fcc19f0b23194c05086710faa1a040bf87770b2218ac57f85f88c571e6c34096210c55164634080a1024654e42c8462b88ce18ac57446c59aa253646aa46b79cba119c73f462bacd22c3a2fdc65301421a04651890c8bf30284a61890c8bbf065c54a45c58ff21a8a2c8c98519de02843bb890c8a9b0d6c244c21b043a018a240c653014219c43ed86b30d0219bc40a8863115e317c59d85c5011d0e6624f8ad685c7549c4a5428b86b6227c6f78e89087907d66cb8670833f50740bfc17f033e27c423784751a0633d491a926313f2338c8d883391a4a513c68f419f82fe0284329819f142219c43e987dd21621d4c14581f5145a11c452889a1095a0e64536942f2a52155430682e2873320ac4ba42e3880a29a20fac28b02fe067c32980a10ce21f543cd87d70c8a48d40fa91b114b50a2e329817f0142067c33887d50f361f5c3228a3d1c7211ac52883f9143e07d452d835525ba10dc523863d12ca56d453441f5943e16f450f8da303ea0a5c0b58a46833f05fc050847508ee067c1458dab160639340eb85ed05d60bd492b8e628517067c23b817f05160b8c93183391622194c05086710fba1d4c91a89f923622bcc531944f1662370476542e38ca6028433887dd0ea617e4593934b246a3af470b85df095e5304a5f8814851705fc91a89f924c636746ef91b10672513c6eb419f88de05fc0508db91ce235720bfc0a10cde0b8c0bf819f11da27942c8828b13ca16cc1fc89e2851720442aa897513ed067e171817f0d0202840cf828b01d2278c2d9898d095e243432789ef06aa17ea145c19f05c605fc34080a113ce19441aa92dd086e27a431e95b513e616bc6c1898c833f0b8c0bf80a113da0a2c4c6819f0c9e19344f789f7162227ac25485fb067218ca145c2e302fe27b405089e70ca226340cfc5b10d0243044868339094637f20bfc2e3014219bc23a817f11da331455689e503ae067c2d983f919b1067e4648681033e33b44ba84cd083e33e4a36848119e5067e3228555239e548467c417f88de0b8c0bf819f236211bc3228aaf03ae4af41aa810f25ba10dc67d863d094656d44f985af051632ca0cfd1b1198d05fe23b846f05c602842a6817f108a498c19c8b110c8a48d44fc94b90ce243043ea8ab5158e33820bfc47708de2abc67e81d702fe12bc2518cdb25be33ea0bfcd050b62232c46786810c8a147448687b30fd2473c19c862b0c963404391874b0df61e2c17592dd087e151ca71831b225633ec08784b10b86099c4f9819f09120e640d286b702fe1b122a6ccc7199633349318b11246a27e419c8cc3167215344098cc8890346743e990b10faa1eb42e6946328ee0c241c7848124f65122422cd1519fa16c44fc92632a4a345a171c6810142194c1718845128a19c43ea8735134e16d49d4890d132212b44c749918e6a4ea44fd4945908a26441718a09095a27242da80a10ca61a04486484585c6194c0508475128a19c43e990b11326273c4e988450b6a27424e9c0a105c625144c989cf08ea358c4e8c0a10d02194c48686710fba1d4c3e990b10faa0bcc4e889d305ea4d2c97381d707fe2c124e9c735193927462028c5e939f11d423b8bc4932739c44fe494588ee11d417186530d0202846d38c3f0b6a24341fc85f2908b22b44ba8c6f285e17342e1896918cd0b8e17188452362194c05086710faa1f5c340864506aa4b744a285b5102a10dc95e81010836264cace898b9086227a4a2c653014219c43ea86451316273c563846b13960fe44e9484585c6194c05088450ce21f543cd8735128a105c21b8339269e28024a2c2e30142194c7408681128a16d440a83f90ce21f5c3ea8645196e430419c92dd1327264c56384a31431264e4cc81f51325251632986710faa1a04322898b13aa2b1c2d889cb102a4b7c4e84845935a0b8e17191b108de0b8c4a280a10ca619c43ee87530faa1f5c3408645257a0d5421b92dd0c7a040420d92c315b216d4486884503ae2b1c25193bb14c921164228b0b108607d444f8ae895b31a046388a9718f2128c71d4ad5961a128c733494585c611bc34080a12362194c3228c4106aa10dc96e863d1b664b0c6dd86710fae2b54251854a85c7194c34080a10c8a19c43ea879b128a0b8c9318339269e48d43bb854d19de1eca171c0a105c639c42378b84928b194c05086710faa11dc23789450d02028491a877715b2384c6994ad98ca64dac86049458d0231cc4b68b0d0b6a51fc251894525ba399a171c47708de194c05086450ce21f543cd873515b2351c9318339269e0b8a56ccdb5246a366c5638ad89d031a044b685b121820ce496e8e81121a12a42518a449d03266c23589969ce3194c33887d30e560ab417682d702a217b2735c05527b5394e5ae8e4b8b922e3a6cbcd970fa92b860eb8ae09137507c44d4e4394ee58845cc4d978d02191453b8b9f1b2e2d3256dc34f10e10b8e56d8d3d1cd6390c15682e305d23774175817d0302370cafb84d119a318e43504b3999a2) (ReplayFast.packedGroup 6 0x20f2141c283048520f62d385a90112158a41bc66d112520be8178f7904a640ea415c02d003e049a0e8c63d0c7220ba0dbc1d1036d20460968bdc8f9757bcb0186a08f632ef41cb8bea8f5b08e46364795895a127c58f41b79ce63b0425e81b683a353f40e881b6861f033489c4071839e01c4066830e8e7303bc206470d9f52105c95c866524c60df423146c5852a2d3a357ce911c12127470a4651894e5412315cb09094639222fcca95095e31322a5c54b1b51167e505846f1b65165e6ff846f1439152e2338db68a4f149c25784a11531149e54984a318a1143e28784af09422b12287cd4509462afa252c62b1b32128c568431594fe127c53d42a795a6128c6d241e99666060474d419f89461284576417f9502128c5f040e981d22ddc0bf83f9054d05fe0bf80e9033e357a0bfc2a70a1e07a4179817f01d2152c34080a1285252e418a41e981d2152c29382a70a1e067c0bf86810142191470687cf121a15543df87b10e7207a4a5c8cd7185625a42e187c283d3192c31491c70866170c0f48597072e129466183971991143e153819f01d2143c153868101d20284322854b2952243432586510e4652d439c8c210cee4ce43e1454b880a0a9a0cfc19f02fd149e2d78ce4894b1c7460e448199ba2aac2508ab082ff05fc07482a709021294287c3f91abd129634580a10c8a2614091843f067234fc9a7879d25ca37da200c4010131120615380e90142120417984a51a46149c2aa44a5854e0bcc07480a10b6215545be4481890203a42528cff08ce33c2252c68101d202842d8890d0ca22db2240c17f024610fc19c930d0d0203a405085270a3910be55984a31a150a9e074866f044612041534315a9522432153c0e910ea0a9c0748edc854f0a9c074868102fe02840918e0b121a0c5496094b4862b4b04486872301620c52153c0e910ea0a9a032c065058d0a9e074866f044602840748681054e24340bf930d0ca203a45b643cda8ea33c218ac6450f921f5c33886510c961f3c35987e90f2a52c46ca8cdb155e167c0ee87d105d60f32153c5b10b663382074c17f01d20a9c18a842f05162f2c2568a86885f0c54074817f1586261458d4315862a0fe425280e9085e194c6518645014219c43eb87c916ba1a143ed86b321523622252c0e9188a194c05086450ce21f5c2178de71a82152a217c405062b0a9c074817f062a23d41458d87094a12b4593431581d20a9c329817f01420c5428786710faa1f7439a8753051610bc40a85f91ae6323417686af214d17e62388bca85175674145450f862a03a40bf8911054e373c14584711b550a2e091828a862b03a432980a10a1e19c43ea87dd0e6a1d4c2178815165252fc17690a7062a0c4c0ee8251153d143e074865301423114ab58e2c854f03a4329817f0142191415386710faa1f7439a87530a1e2cc464a85f91af60bb485382fd0d5f094418945f9895a128c72b89851d31143e074850f0ca60a9c05086710fba1d4c3ea87350f3605fc36286af0bf21c345618bcb095a2b241768313052a0ffc565470d824610fc19c8e4b0a411b1640887768d5f03a4050842f102917e654f84ad094631a44c28c848a1f0a9c0748bfd0ca6028433887dd0ea61f4c39587d50e6a17e4287949b08fe1abc15682ed0f6a429ca95831505ae446c0cb80f9153e06142e486f1232e1c32357cac9095235ca2fcc0a10b7e2a746468c370bbf0774425450f8ca6028433887dd0ea61f5439a8e53204110be3428b8e854f03a46eb82a7085e194c0bf80a10b2236ac56f84ad1c5912062c8817e885f03a46ce8653014210bc6d584ab06760a5e33887d50fae1e6c14b442f81d23674329817f014226146e2862b121907d61aa93b281d3194c0508681090217e40fa86710faa1f6c3e986b32162143c21780e90bbe1eb435785af29b2588485486c48d5f12040fa850f085e17e407485df0f5a194c05086710fa642c43ea8681151258842da87cb12ea329ca1794290d5d1eb632980a10ce21f4c85887d50e6a2f34a6c882b19391b16552883712e9177e24085f9085e03a4287865303ea028433887dd0ea61f5439a86810f5a21142ef85af2c4211c454d45df959630e441e8c8e885f143c32981f5014219c43e990b10faa12043408ec7085e177cb1086c529b2205417988b712462b3a362c653014219c43ea86810a1e3b1c2ef96210e6a2b2a2efc42f090205fc0fa850f261a194c0508671179a20ac2ef442f82fe12040fa850f261a3b1c0508681085e38d440a442f885e1b12415c66912ea34ec45645df8ca619c43ee87530fa642c43ea87350bbe1b1634093d31029177e362882b0f6a065c2ef48b788561a04b108d9329b22cda287c65303ea028433887dd0ea617e4240850f01d20ffc3d6884508e22d5a422ca9518c630c441ec1dd14091eb632986710faa1cd434087ac8bbf0c549a582e68a1f07d42fc84810d02194c0bf80a107fe4c34217890d0b6216d445b8d62885f194c33887d50e6a1f4c340894715820ab417687b5275210bc2ef85ec83eb1204340817f01424c340fa8e3f0ee21a0432980a1121a19c43ea87350a1e12b4548883d157a25d403a8ae48a1f240c4ba850e8ee3194c3b841f58142194c2fc83ff03e90e6625683988ee31dc448645fb8afa34b22fcc4810bf2232442285fa919310142fc484582fe)) (q (ReplayFast.packedGroup 6 0x272e1b094b685530aa42dc85c113b10aa651089cb0552281a196c32d2785259e320863b12ce0ca439383ad2c22032c0b046998d3254cc2d24965875a58444b24a1d8456169a45cc8b914c90fce2f183ff07e6279cae38637045e591c34e49e7a1fe441406484e50e8925ce10882cb13cd0eae1d5897289a7033c0f384d28cf736fc2338db08c07158c01893310b4a180c2d5462b8c52147a143c2a714be1cec33d862b095a28720f4c1e90b760a1a4f8c9f10b6e16fc0c08c8694bf297c25684a318c129b639381f308660b1c4fec63924ee57da1e0cd11156d0a1e8848c80800f03a400383c108120a1c4168a9308e231942dd8e58905b16dc4fe85bf08e231aa1e6caa10b6e16fc61c4287953a2bf433786450d1a243439e8287152a20b472a83cd0ada07a43da482d8ade15ac72f84711d6d10263418685128e0ba4b2f8d68800f340450a80070812393c4b08a6d105901b63da806d214d2a8661a85bb1af92a7e342882d9972119c2388d5885d31a143418945186634e4562882d1ac9093697582e9049a4b4a54ec64f0ca62d9254acde10ade15b46ea4a939d6216ec6454a919c2625f4a424a278d061a146ab846b1ac90a1e6bc8286934b243440a864f1975165e4cd88ed1a0226942cb8c8319de243451395cd08de36dc322846f04120bb467f49a59a02266c47689a5121a29164be84a4934b15bc4d2846f17cd266e341868513fe11bc6ab497d8a4e2bd42878a6d0901167e4b68d0112fa16dc2b786710faa1f6c3e987dd0d661cac3a9899b291a167c3418a0a9337266c50586830d0a25144ff8c33298a35924cdc6452cde266c25489c715aa29142ee8d0a9337289c4cd849d153242a458e499b95aa2acc2ee899a8423178c1084a6d85da1ac252fca95093e2a62507c6450d62189c33b48cf93e207744fe48cb9196233a4f6c9ed0b7616fc6ec49ed988e16dc62148d783be075c595486791ae2c4a207c2ad0cb2191c3469173266e1cf4258840f28ce581a2c9c9ed0b26219a4cfcc3b13b622ec63d499394be34846bf88bb1cf921d62f086af8a1a5322036c23702fa01b2278c307132652e44f2899f290a386c28788750d5e13c42b5819f1ce229124cfc645121a15ac4cf8dcd08ee283a4e7c9cf1432077c5954a69a8ae577a502c95901d2230ca688ec91c46396c7628d211d9e28142e684ab0cba3c82532ce250b82326a531c2471c0d296e33f87d0949f191cb2a4a199426273c57149e9968212bc715407581d237a466a80750b8e19648d34991aad254743a585c30e6a4e84ae5467b8cfe16ec14a87b3235259c232acde90cf6312212dc25b1d9a3b84323865484b721bc48a825b1d9e2864656425b8caa191c4f48d7f1932376c12d87fa8cab21bc38f89151322293c3d987c90d1a1954396874b0fea1e7439e8f21263632a46f58d2f1b1e54ac2e4853725d5023e3f883090962170c4d5808f0b96218a528c4b10b8626aa527c67f1bc63b5c6948e8d19411dee19d877b0449291e33887d5121a51fc2db8caa932328144c88c98947f3bbc3d9407581d237a466a8c4900ea350a51ece6118da354c67b93a91b5d28b60eb8aa2943f287c0ad81511e35287e79481531f7d287624f8b20942328444374a19a9f237b2508c01108de068a505c97d12da15bc59f496f85ce068c233886e921f25bc2b7890e9413243ca9e498f8ed2263c2f94a059bb6348417a8ece8a9f14349ff854f0b4d264676686771bb523e64d18a6f142623e44ed481f8f5e128c40f8dc91ae20bb4689481f93220bd417d881e932346ec664471f8e3e32a42db8c98910b26444d1474f910a0b1a319c7cf0e9e18ca500c5e11ece55fc31149fd8b7e16dc64749fb837e15d24eac125102d1edeaaf87b69197232c2db89d486c30d8456d49f78f8a1f4a4f9cd7f047232624f8c5b70b7e2a824f5c9eb1a9127be81281511fb127ae6cf8ce718b64ea471546338c663b4a3d6ce610f5a354a4cac5370a6a41321d1c99513d63b3211dc51304760e8a4f6cd771ba60bb468d4255817202ec30241a38346095417d95531a6d1a4e33f86928f2b1e542de85bf18991bde0c086f693d716dc2de8e2e8f2b31942e08df287331e5472384a3160d0a9e1cc82a693d335fc7668ddb1d9e550c76242e785ce553417882f51961279e31b896893cb16fc45c85bd152630bc60e8c5305ca31424f1c5ab050616924e9c16710ee259a4e8c23f09c63c148048fb71f1e06645898b47287a2c7a4e7c1d903ae37424d2c56f147d26862db83b2932b16e42db8e22932707bc33f89a51de5205e4188816932329540ee8a12931f0bd46af478981d21e224c6c4a91c09147e323851e92d355842d24911805a24423c4ca6b134629045248a0314be288c3c489da92cb17d435143ab87562b9a4a5c6830d0a35ba4a3c6830d0a359a4a2c6830d0a35b2491d1ab1d3d24461d5960492072654256849f13310e8e1d185aa829f3cdc812814f1fb123d63428d8091db23b42dd85b90b6e3152476c8ed192e170471048ed8b7a16fc62c48cf9196276238fc5bb0b7e3b3211fd493047e1c7c2598e8a919716ec2df8a5c8297052c7e948c98f62303a210c50d283e1084018411781ea045a40cc5e1103120464e0881116f522de9ed8f66915b054c7e14539915a14dc29c9084915b410c29a904a9097145410f4845a7b6) (ReplayFast.packedGroup 6 0x1eac45485170f624d3228bd4211d75145648d896487330fe412b80e9257a1eb4a3e8649073238a44248ab5155e2a4c34681d30e7a27ac27d84b1181e43345f5425782ce0e1c9504019846a2112000c019000229a4965812a83d70e9496d40bd8b8a572a00cc0850032020c05980bd04ae07ac8ac82df1f4a22d4402450f8ace491c050443d95362a5c8528a9887e7273450485bb13362432154c9d918b616e4654414f929639d474a84151a323ae46ba8eb30cba0ab499b401d8b7616e45a7400185be0b1c000801d025504be0a78b2d025d053e2f1821b0a0e572c1f983a713cd00a66fd953328024eb4351401d85be0074014814f046a063c1fd80e903de51a455a8789116a2af20a7c21b043a0d540314029805204be1fd821112e618dc40e401d805207bc16f812f003a03a434088711c522924557949111ae3bc4352402980522cb2097c2150a9a4c242c68aab0b3e524438f87ba803b0b7ca34801d046a4c242c68141031e04bc025856327b6145a097c2a303de053c4db8a5311f1007610d821d25b637ec031940112c9000616f82c7003a00bc0168b2d0a1200a40008c250879000600e82df058e2cb4014802d031e0504284801f005e08ec1d3860325b64d9c1c79247258651a4000838b025d000615182df129627341cc80012a7a276414a8efb0bb904be2b3864b28d20b7c0978903109e19c448687d50f0a0aa428784fa8553074c17f87130551143e45a84b11332525c4cb42a98552170c474421f99be2f3200ec01d043e101421ec0e90f5a38a43248934843f007420280e9257a0fe4287401d85be0b1c00e85070a2a087c0258059087a0ffc4b9443d8b1a481a00ec43d05be0b1c00e874f043e08d4214864307f21a623a7c2df0e9e0b1a1f9c3f312e51d3e96d83f9059510f616f82c712f218f431b85070a2a10f411a874e92f30b7c1638979257a087c02c843e92f30b7c163801d803a00ac10183f90a2d1fbe92b9099038e1fba122cb351d9a32644f98eb31bb635fc69081dd048924d6a9d868107321774a9e488d9b3e2adc5114871954a284a287c68113ea0e8c55a8aaf111a191c2ee84810a4e143c49a89e8909f1a0c34289fe8b6325e42d894108b93354c67b85c918d91eb66a98cf71b5e31b473287ad126500ce4a5806b0d1a00cc3f447bb92961f3c346879f0e7a1eea196c32d0a5d113e4ac871f0f9e1e7c2278ddb1bc64c3c6f5444f92b21c7c3e7879f089e1a3439e884f11e64c3c59e8d2919423ae417682951db1213e690806d109d113e6c28d7f261e363a019c78b0e7a113c4ed887100662a844cf49db960e2c4c2328b2a806721c44cf803303021ed468c499f9cde119474a48719c7a391cadd8e50889f354c6b084651ae90d1e4a58ed71d0e363c7328ecd1a5e113c20883468f77113c3dd95191bb51eee45487bb10e1113e5a18d8f127a34bc2278ea88f774c3c3dd89da90e322a443892eb166921c645492eb0f7735fc69087bb1d390d7e31f887106be14ba412c99f18911a7636888250d39281e38f895912960e64a9e953b0bbb299c50387e314421cac2ee4a039406299c3528ae094d310cc26881f30c721fb40de849489a7101c26940cbac860ebc3d280cb256a1252319c6470c651a762f1869d045d295673e8e5b08ca3aca454cd85167a3a943dd8d288ba3252c7118ddb1afe3b3459a8d211d3a29542e888a894ab35fc1768d20909f376c7648d7f1a42213c64c49f393e63b224bbcca514a9247634186851a711bde7118d7f166a34847598e9d1932024437b49198b5616942fb90fe920f2c649988ae6907b07bc561465592ee29a4a4381ef0d02043cb1e8655107a247247dc97f10aa23ec45e89291232255a41ec977133e2acc54a40bb816e02ec48344c189821f8a28bc83d1bea16aa211c4230a2d299e8e78a93127900060008a12868f0ab439e834694ab438c9534a4994de288c5338a4114922954535841509662482560c1ef18922b8c66a8ac11b3d2b0e48e8a12958336f450c80912929267e614899f19212afe0eb80911ec2054c7854931926249d255ecab916262b3445d8b2a956f38646a48ce71176380a55acc4915c633546cf8dbd1a8612946e3848d1bd117760eb85dc93b72cf42b48b34800331245718d9f000236ba48ed48713b6288c4d1891d14a92a5654a8a6e932707bca4389929567191c549947f03ae1cb42eecab9162617745664aaf9db638bc6978e8719522d0c57a8ea9091a363a555c1ef0c8e2c8c77a4aa59b7a11b46e846818d0a1a046c546559bd6376c32a8de294cb494453246d18da244f434f488d966a075c74e8b351afe22346904a0394aa268c51087d093eb280c53789db13ea284c49a8a6a92ef25dc6ed44d59cd2495c26a80cb241d2a5654a8d8e954300cc6e8499393263122352c6a5140d1dee209877a940f19dc50391ce953b363c5378deb152b34bc74388bb1d7d13b61219105019203342fb84ec8d4b2a5454944ed89da1a9254ac8d714412a4e34691cf0ea64eec61d82ed1851264e5718d9f143204324bbc9931d651a6600f86370d322a4c4bb85a712361a8a549c01f003a17dc2fa8243075a16aa532d18d0d4128b60c681c703921a822e2c5c50929246e8828281060a00bc48d4a2194060bb44fa4a07945a276a4ecc5c10b7638ba1d3c3a70bea169234ed23d0d39))) (q (q (ReplayFast.packedGroup 6 0x1c9c15b82df081202664ac85c5115e2ea44a5834729762d82043c001010e0ae431f9418810f000415c80870002026405e428b81d21a6455a40bd817a1b12121c5c9087a0b7a05ec0e90c7e14bc1b0880111f5026615982b10c7e18ec320816706b2274a043c08705720002043c001010e1c9c2e440878c7e259c0b34001800202f200ec21b0ded006600e8b5f0b822eea000c019010e000409195f3013209060f7830b10223ef20f4c82503de57cc087963d111a20f45608abd11ae02447b740998002021c00c809903d22004092811d01d220841d585632b8e137c12089e083d307a42f481eb824601aa0f4c2a31002047409181e901d21a047148a9d104a07ac1d0898a83d7043cb1e8993290e280c14a8efa83d320041d5821b02e30d540b3409980321a9404c80bd80321d3a04cc019010e000409195f303de02642c69309155627bc42788cb0b3e2ea4a488a028133000404c82c5113d02660008355017a172200cc001003207cc4fe84328033101404380010032048c04c83f926121634151816f17520d1c0178b6082df23b498485c48033026400c812f07fe026400c8001060204bc41589730b9104be9848a071a02009c1f9401987f20062017c29520cd006600080190b9208443ff85e30e7618e431b89d50b4e10dc017851480330004af980990b1a4c24b1e8597003102661fc8001010e02642e48fa303e629b493b82652bed030e1a98166817b0b140b3409980020b1412b408785820002035caa717aa11bc4db402d95fa18bc016404b9d662cd40ee8dda805b340454f890c804f0c5425184ad178500664088bbd16c223bc5454007880e4562000c00101320b1c0438027005a001c36282350bc604bc410801909be012c0a2920902e1001e4ac82150b1a4c2405e80070e3e01ac3dd8f03089d02f6984858d0e8a37c44768d0101773c0c486402d805a4b944c285d0805b4b944c2821511da00b460094870c8e1eea016d3090053340451382a6804f009c1fd8087004e00a412180e9295603a40b78b60805302c4013c08701320b1c0008029051600b410a8027175207ac260402d81d207ac1744029810e00043c48087257a00a40748517155d00a60438099058e087495e821b25b600a40169331199e192c05d82a90982030a043c00101320b1c05e840507f21634596808709a24b2c41d81e90e6e514c29141e9869a24641d48fa3165a134c90385f700960062043d46926121634151808701d255e47c48b60810f1634596808710762cb490382cb0096212c48c40bd880a02641638215017a03a4013c027182502f60008099058e59b496d81e909a209941d480bd0bee134a0f4c3f903d1087e4a98a7683d3026416392db2cda141c00092bd043a086c0148407005a0e9c9988737019e0514667864b0bee05d4ae581d310d21a8c25881e909162ea20f4caff0ce21f543ee8753043e19146b58467003a0bf45c2416f81d201ac34081e917510266000809902de1e264c2874f926e1d165fb8bdd08ca2f3a39dc5e3248a169431b869c8def21f461246c581d234ac6078ba916c201ac2da81e88487178c28395cb0486161c0604243a1fe517c12143f587ea17a638f8bf718022ea45458b93125a17a221ec0e9130a2ea421e8c1287eb261449b416f880a0fd41fc858d2596134421981f30e6e18e40b785232bee57fc93a91f307190fd611283f909a210cc0f987370c72148c1fa89312bed089615f82568133026411286a587f6174234cc0e9098117462e485e3042218dcae385a512361d141f3953309ca00bc06482428b9303a4246cb6117d62a2c251848c89832fac5fb8bdd0966122a246cbeb181e2a2c5ee8b7b172612345de448b97d62f3c5458b7b09162e4a112c405013107a66078bcf16f62e4c11c86490981026604c81e90e3e0894a48814f0a822ea4972843d068d15065d494910e3e252c37b864714ce0774545422587f207a45d4800103d202642c6840912b222bc2e883470e3e252c98482a315261eec3e7868d03a61e7c3a9873d0b9222a49f384ff0e6e08940c6893b0d8a256a204c4390c7210fc39b81610aea48242a041e981324c2468081e908120a9c9728afd121a18be4168a148c0727b4a46890c8bbb0bb43da85ed0626065c4a942a791da2a4448641e99a02026498485dd25ca07a41538dad08ce36ea153c9450e7619c448687d5079a1cd46fc85bf13e21ed461341e98c8a19c43ea81e9123a0a9c4f687b283d319c43ed86b30faa1cd40f490a914be24343418685186507a61e685b703d216ec3da8c228bbb00040748099261223b404385c59a0222bc2a6c671121a1f54341862f0d0a251c3cd8d4d044a3512043c4390c7a200c2d585a5010e17dc4b84517887a31242dd80c2887b2fdc5e78a8b16c22e4c49686490b762602174c0e90a0e24641c783991a0219c43ea878505d22f6c5f490a517e90e662b3888a85d3340457e86710faa1f743c2875305d224342dd843d16ae2d545a995bb16950b8e1aa95e8804f303c6048b61172624b401340c39296371c6d78ae31b7a350c6e882e30c92030a05dcdf10ce21f743a982e9121a23cc2dd896081330afc000839904ae145c1a9852f0c6e142405d8977287602648c7801b02e605144af80c91209145e1cc825701d252447148849156a2abc0fa87ad0c921a343f18a670e7a) (ReplayFast.packedGroup 6 0x85c8374099844a0b1a019c98505bd00a60f481eb017600a408780010cda0264019812f023e04aa0f4c02903d602ec000812305be07d446281e883eb2c9450884f083d702ec014810f000219b405882a70067138c18380e9295621bc11f8f05006502ee05d81eb080a0262097c563025d026698488ed013107ae05d8029080a048c09280010cda16342e485630c86106c19581ea817700a4000866d01620a9c20280ba8163049443e8a430a5d00a60c780010052090c01480010cda02c4153828a816300a405881f48487090c21f874e84870c1c19c934904865244462886f13a1090eac68b2513ca4d642bc851d17b211ac99a41f5858e0004336824303ea0a9a014c2b9080a00a2097c6430852202499889688053000498488ed005222bc12d87230a9900a647693090b1a0004ac6843f27ce0ce409780290e4614744be8cee85731014000866d257a0a9c05d42b7816e5382153c50706590a7e43e84248533161c298424da8c2188a122c9c908de3102003c049000d09065a88b5308ce2d820f5cd5b240d01ae03581eb138108e65458bbd01222d82016cb61179e304c0168ba884232d4c103c46716a104be1518b6115162ef449680911f09038e2fb85f5019d014602880e2805b192433b402997464d645d04001800219a401484d90d4205840e392e8805300b420282070d8a000498680010e860004016812f2a4600a4895935709c20c141408f670d8904be014802d040e04bc1ff86c4825f081c01480e9295604ba103c02d00020fec103402980021d0c000923500022c44334802d040e03a45fb884905be28b434e94ab04222a2c0f780291fde403c778818105c21f446e3421181d22e4a103c669042105f62388a7a825f1a046048b7b1726303c5e78beb11922d8432e85030c92104c2ce402d8002081c097802d048a03a434085b1127a2d0c6f58ecd0c8e1f441798ebe805b04bc000817d1a5e363c5a18deb05e600b20bec001040e05f4282866901d217bc4a795cb048215920bec12f040e00040be824d1bd505f60978207000208e412280e90d0216c476d893d1b1e2d0c7178ecd0c8e14043e88ebf238e2c443f785c31cca312c754402d9d7e00b40be818127c23aa211cc12f0002081c11c80e9182508e628286690bde253c95982390ac904be09782070002093607482458a1a17bc4a7965084830904140850b060909061bb85ef10f2143433488e10896510c449821d06bd08e61bb85ef2bcd081e10380e91826000410384d501d208e2103c2071826081c097c12f04730a8c5b08bf716f62e4c545892d175216ec17684a903ba1794776829f1df9081e09782070c8a2e9c5c88bf516f22a2434281dd05da1f442f682410031081e0008743025e081c01382390af109061cc9308847348d40004207825e081c2dd82390d0a000412682411a9e16ec122877116cd093698486450b7608e4342868d0e7a1f243ce824516ce2e8c64f8ba1055a0932122c6450b7652ea120c4170a0e59b44e5944302ce0af495c4239acde2e345c3856d0d062692103c43b169a29c45a48b4b0bbe2d5a097c2f3000102f605e8b1f09422bda05ec4af0946383a000c12f0002199c05e869d1ece101436240bd817a04bc3a7414f8b7616dc5ac40bd8002199c21980bc826b18f4132852e817b199c05e86d101d2053a097c12f026a00048959357039e0c14066820709ca261416f96030481081e202813482df2e4c5458beb102206047dc413582de04d40978239130a081a11cc16f026a04bc103812325ca1232103c9f503d72fdc2368bdc82df000433381350da204bc3a0814f945a0a8c5b08c0f17262a2c4968beb047206047fb41358002199c09a8001017a199c2f7933f0a1a04bc38f8b6118022fdc5c98bdd1516191c25486850f9e1f8c3ba87832b762fac20c938b14622ef415986a7071e5812097c12f01d104d634e8f66825f00042f786670a1a253c2b28955025e0df40f5843e825f03a405ec20709ae17bca7183050502593a05dc0e92b4623dc5e7947b0c9203a46078c0916f60a645c94087867604d2017cadd2bd100b60ee87328053077450c400b8016341c32d8d288017197432f8e8280030004043800b005200b41fd8641005e0e84acd82190d8900be07482450c8e1a04461949117d6053c3f4878b17262f74add8a8a805b0fe400540298016021c00082b10c7e18ec40d823b13c64c2404483a5043213b42d389590b8600a457e802d12961c7c5d483470f862d82014c001056218ec005863f13c60e94276823b0b4e17dc0448219010e206c4b8812e8017021c000863b001600a43bb802f0176137436280e905661904b0283b1056e048c0f440bb805e002c2e8402f801600a407494870d02021c3bb9309048a172432386330fc60ce48c489eb067628f496389850ca900a6005808700021904159881b00525814044802f017a1d12017c02f11da4c242c68d01017a37c405d40bd85620eac56e92c6805f0fd416f40298016000440d808711da4c2401494870a82053a005c0010e4e17240008727010e0ac431d8641103613b4151858d261202f40b78ba916c2002c21c802f068d002e15e963d001505be043800110364c242c682a305621c9c31d84ed0c8205bc21c82bd2c7a0494005885d102d05be043800110361c9c0b740bd810e000440d88ed2612)) (q (ReplayFast.packedGroup 6 0x2dd4202814516e211ac5b641e581d2076e5c48ba7028a101451241d98cde076457f84af094229cc53f80010ca62a3453a89f70ce107662de866f0aaa00045be81f51029067e322867f0d960bd486881d503b601943f5826907b6349a0bbc645052e18a43138f9882e303241408a1c82df17e425595ea82cf194457541458b0221d209ac49d033d031e20d80c6825f56ac000411f8d0a247a065c64908b102ee05d8c0281873aac5a289c71b2102f60ec81a48163082c315890c81332d642b78b5e80eb19142aa80750f65023e7188bcc80eb1a0c64440658c8a19347904033894e4b4a017c17b02ee06fc0a2402b874a4e2c1f184c4805319bc00b800b018603a200bd66d01d1002e0058017000200ac014868b15fe39dc986926306724d644fc8e928053470c326867f01d219142208029005a1fac790868d0fc612c42e187530d6a1cf4017803300ca088c5b38b49080a19dc5bc40658b86159c22082ad05aa0b5c110853702521b9c4848475179100ce8e1864d0cfe19140198b6716e629cc5a487d10d622dc42028b7880671f3415687c505aa0b5c64f85370dce0544ab4402f8ace1abc5f940298c9a19fc8ce890d0faa00a4a3f88aa805722e4074864516c62eac5468bbf16fa2e54257865305da1a1448686770ace2c5443a8c14802f00ac00b80e915fe4a842b3855505a20062015c001002e1da407492a10ace2e543428b7d1a12205200bc17101d1002e00b802b001600cc017400b802e002c1598641000256b4437830702820b7c08f402b8002005c03288f7005e002c158863f011e30f44378307122a0a8c496802b1dfa43442b880751bd5023e00089150d1252ac154852f12d20ce41c78a8b177a039c5b04065801618fc1b0852e805f005c00fc001182d005e005801f002e00bc0168001008601942b38aff0cfe03a400087230c8a18fc4b78f210b8623449ff85a680cb000400f8017005a00fc021cee317a100be016802f00021c8c097803f2c322e24058867f0c8a473c3ef8c2c807f2bfc2aa402f800204bc58a8769060e1c8c48682b51e0100b645f802996b217045da4017802e002c320802e802f002c1598001005a04d400582b101d2000400f802d005218ec00b88190702280200bc00b056218fc0748001003e00b4014896905be0c1c1598141046204bcaff9075007e41cc18f80cb207240fc0fc8fb300863f4c07a80e1231e02747d28f3301a2202c00b403fa692032a016c00b05760b7c56e8064803f002c15982b101d20d2c0b3400b8002007c005802c8067547c3a78959000221bc48a88f7042d00ae151892d05523bf48688f83189200cc6cf400b803e002c015800101d20264047803f11da090a058c4051be1023e000801f013207a407488ed03ca023c4574099801602c408c809901d102c600f800b003600ac000809f0195007e005802b023a1074163812105bd002e000801f005a007c0058aff01d2000444380b10cfe02f44768723121a25bc3228d6b042215bc33b8ba0816302c420282ee81631da44b78224807f1604500402991da132457f890f0aa9007e00f963d001600040918141016205bc0148c171726231448a830705be21bc7c38fd31dfe580401f8091095e30a43e287e2807f268c4338ab8805300a400580bd01d100a6005801f01620494450802915ce1064091963d0a66000418382df054603a41d5891103ee153c109890b238641f481f90391f0e4194139803f044d00a6005801f0162106409288a1000203a41d5854f042608dc014416f8afa4a84a65834f163102c6005801f024605040c780b102dd09162f08f672c5a4ffc230855e83d72a342518bec82df048c00082df02de03a4b1e80bd0e46191416f83072b1a23b41518a111fa655f429389dd141624e412240b18016007c058857d259d007e0058001003e221c0f5802d91ee07a44378915005907ae07481eb017a090e57f81e58e4625bc0f282418cfe07d20f2c959121a24dc112893903c9089633d88130d6e283c6b541e583ca152a0f5c0e911da02f62c085e10a1a188c0609460817715bc60a401f858e0b7c0058985003d00ce0488ae2803f0004183958d031e00cc05e886f0176231421c863903d6007c24641eb854624b477e90d11b8e37b46de95411b3d02eea2a93b3054624b415493491f063ff477e8faf03324344571403380021c8c0748887006633bc52293b5003d00ce0748723087218e420d801f11da03a400f850d0c8a563448687b30ace1fd41f283ad251216ac2e18237182200a660a8bab16fa2e544998b62803f2064230962c801700043368029001600cc00f80bb0eee281407488f710de07aa05dc00b000219b40148033003e07a405d41eb922a30245c98c17081e2dea09ac3072c7a050418082df019621bc08fc8111fa5032e16f8307025e40e47c382412afa094cabf905e81770004047401f800219b4014800b060e095c074886f0176517c14f801f00ae04d40654033824a28c42b18906801700a400082c70066047c4ac81eb1b1a1d3c074800b11ee21bc10bcba9118a24e460b41f58d0a2e520f5c001058e00a4019811f011e07a6202874e811f023c47b825a811f23b4984858d12b20c1c39186710faa04bc78387b3011e1da2097c1a308ce0b9a08fc029058e00cc3a78001060e0264074886f080a02ee15185fd125a) (q (ReplayFast.packedGroup 6 0xa6c8228ff503aa03fc9b2940707b6411a059c0f1207a09a40758f2b00b603947bc803500f603bc80680d106f6410c1ec87010d721aec36087610f2e1b1c39481af035206ac8238ff51f8602cc81791f504b2075414d40b3820603ac0779279020602cc172844108aa11341b3831d04090b9607580ef016e4fa2170c1a903563fd49408fc285ab197417a85cb27050b46421802885970bac350869f0962170c88b83110c2d0afe33f8e40857b2ffc2568b8b0c8a19fc178867716b10aee83c844320e9011e02383f9013d0ad624895328563193c29f945084cb01fc920422f88fe138a0f4c123087218e4966418983d22e82060c08907ba0ac428392a1248e4d9c19480590182099444940c18562141c92392a1045e086c31c83dd26ce0224440849503120302158d45311b65272117c22f0a0e0224060c0c113c108be1ee924726ce4a84283848f045e032426d82b10c46178415a82b9857e19f215ac0590652022441b42b1a542141c30f90ff0b4d08be158822f0cc20002158c2b106520cdc294858500010ac61d787a507d21a8a153d2c30a12141ca29428b854e0a2ca8342a782ae05447d986f31fa50a2e241814707163ea414f800705150a7e0a18141016e492214bc15702b63c4a145c15102ae3e5a143cf35090a3c7a121c2430bd639fa032c67f00c9096e050864d1219095e324837284a70dd43358462848b1b843b0844907ae1e4c9e042438bd6248a11dc9511f9e110c7e6423790b208dc0a681571e2908de42c883f1e1d06c646981b0846313cc51b422796a62e6c14a8bda844b19840b04223908e08860ac814d1e3508664c484ad1361085e3238649178d084625683b284171804af8911083ef0f8c30241f5a0860f5c82341eba94625fa0f4cb59052a2ffa0edc9bf134e0a544d6419f8d06231a0bbc9c510620d3c21b416b982616ec5b04167a15616ec2d78b5c826b191c63b4121896a2f7a061c5cd0d25021e255808681771ef438e40b18cfe172c7f640998cb6172c25b869280eb19440b38135131901b6418812080870e1c21b403f830218b2015c03f0cde1464074858f00020844015856f0ad602ec5bc8ba711222254544804317d2128c0cf85bf0131010e33785192612143405d856f16f207945c8402b8cde0004021806d03ea00aa036c66f0002010c10886472b1a01b403a86530ce21f5439a80b10b6e07ac3d940b19b220dbc3da4075808619bc0008b7c80db19bc0008baa805719bc00082110ce21f6c35987d50e6a00fc074802b0a1a4e2c2e1804300ea01b45d540759a62335c38e8c2a808702c48ce87dd0ea61f5432680e90056143401f92370cde000410886470a3208ec03a8043079a1554143881f151e08643f886cd130e552c25186b11ad901d6058919d0faa1934108807502d605dc1e086b1169102c6074802b0a1a19bc000803f271602c42e18419083e25bc184402b8cde00040158211297219c43ee87530faa1cd4074803f0c8e2eac0f48b7d03b656340618a470bba35c20edc6710faa1cd4036c06d172905de337800104221ebc178820a82d7191c6648cd3195e2aa42db89c680eb08440b5402b844219fc3378001042252e433887d5007e1464015860302ee0bd42f68217119e076c03a4177842205dc0b5402b8cfe52e407483a5005618f495895f9096207243f881f70b2620e43d7422187f200fa10bc17f28fd084e848853d209d08461fd803e83cb01b49c5873d0b860792105d58d197a330465a85b70c9a360a0fcd42f14a2500a0fbcda12ae6148a0cbc19717d107d63298b7c83d31a1c3458a4682ef10bc254817682ff05fc254948e83b7076c24e84a31535076e63f84a91531065e1728b9082ef1274558416ba33a1f5433f947f0aaa16dc61340b1a7164ac42e19556808746743ea8735220e40c4ac5403f8cde14640008043007e02c42b7856b117e02845df8b6914f215e42c781f9172d02c633785190002010c01f8bbf0af222fc2aa40438b7a010c01f800b042a16f42bc80b0807f05dc01f856f080a2eea01fc1770cde00045df800b042a00fc47680b10cde0004326919d0faa1e6c0cb816b094a149c57a848105ea1ac20b5c21502d614820cbc5f302de218c4c786b0807f05dc0058215041603a43378001005a00fc6748af9102a18d425191971c22389ca4088b6807f002c10a919d0aaa1f543cd8521058a0ce453c803f09464b1c5d841778b7a05dc021c56f0ad603a40ed81e9008505de00594690cde000420285bd042a05dc0fa80b1095e33ac55d86a90ca6254c0cb41f58cde00042de82150c9a46743ea879b0a420ce421f82c303e905de337800115fe05da0fac3070b7a02c433884af0faa1ebc3cd8f87077614820a2c38f046e16aa005c66f00020c1c01481450e4a002c45995872d0907963fd942e83b319fc47a41978b7a18620bbc5bd0aaa05dc19d8bd0828b03a40ec81970ade15ac5dd8bb7028a10145d7846b1765065e0ec81e516d2194c5cb86710fba1d4c3ea873514f219bc0008bbf0aaa4d2c0cb87cd17010796014802c83b316f40ec856f0ad603a40f48029008607920f4c4af03e9010e2b3858f0cde00040f481f503ee10140fc8b1517f205141228477008626144e141f98c8a1b2c0ee887f1106067a0fbcc15112a22440cf41f595122a142028145150211ac53e41e996f2) (ReplayFast.packedGroup 6 0x188430d903d209609a48b1401580060f740609041058a41247bc80e50dea1aec3638035205e146c00a83b507f6035e3ec80d7105e40f4152885e802b103400586090aed000e001800582923de2001c015209201e401a800f000601dc060838d1e564104822832101ca379437a80d3076e1ae43ec8fd70eaa146428d902f00aa43649ed900d2076065412780051fea40f482581c504fa1f9200ac035000601dc79580c12082411419080e50702410c1e881491ef21bd41db81570d7211042218755208e0e6c1f081cd2789000e82280c12082039401a8fc300060e041c590431e56111c01d81572ba63de43b3876b0136152436183b50c2a1c044728ff502364032001d045018241048248003009e012402a8f791e5640bc28d8f3e80073f0c007800308821114223904720860f841c1801502f2552433e8000802b20ac09590e106f1000e7e1904502e203941c190432ba61d9c2a486151fea0304820800f128605a480681ab0262000c00a822b876a0edc9428f78802b574c3b3877f0ec61d64060904106420394472834308fe00ac00a847d039209620b8cfc30182410400780e51e5600ec03986b90dc218547fa894324ee05e2039cf2b01ca01ca060c00f01ca015c1c4837b070e3cac82181711f86111c060904502ae031e0298f7881833cac8218fc3088e031c824803511b60ca41ee8363081a030433e814d0382245c0bc812a82e30e1c824807900ae003c01a80fd0456236c1e3832907ba158c2068363018205c492e422ba08a003c11580fd06f6410c1c48f2b00ae039402981271ef2055c22084430f6e411a115c05721b1052601a9134823711fc13f41038c3a44d47bc40f989e63fa438040c781ca0f2c1e38f7902ae411204fc09b1ef1003e091809f01f2411493192dd2082031c21580e50206003c86b811b02923de41db8a1b08d6288a0a4c0c7006a026a08dca171469003e82280e5006a040c86b814907160e04795904302360f4482383e121ca139439f840d201a069c1508fc30bc6036481e8447209609a4007414981ca00d48249247101e1c1c206814907c20f7c82382058886410a081c0e509c6292c82340f9818e0f7404f92dd2ada10da04fc0c701ca00d421a837b20860e241c383492092027c27388db07ba1034081814d019203e482393d9064a071462e900d21a608c207cc1a71e560ad47fa81c3039a40347e180d901f2244a0a6c6090b1e01e48218035019e08ac130904b0a720f64b3141038882111c2218fc3208e0734916409f870e0e2479580c7006a0dec821843500ae10ac82281030236411c1f0840d101e027c22084e313ae562204fc0e502ae027c7bc411b8646039422182cf02ae40341358f788207031c1c384352092028482280e50cfa303c4e087b102365812063c14d20860d441ef80c7006a410421b92dd0c7218f420b867907060de41c08f2b285241242b98079020643d48ff8204820718e433c84170c8218f47e1824b02064032125c03521ca008c102d0470d4208fc0158242829b0ed421580e5029a40341a89041086e4b7418f8417059e411c1f884e5034e07240e68ff51f8603e422381310dc61bac3ac8781067e00ac23d414d86a205320c5c44702af598437a414d81ca410421b92dd082e439413f9113208e3fd47e1844511ce1b4a0a4ca3b04ba2902081c3f1076a10ac01d87010d721aec3708759018a0d04821801306420e0419987e1208a15cc22294450b46411cb2584e281d7435c00040e5806a051c072900d020603ac795410381ca403408184f9208e051c1c4904107160e0c82490430da61d8c3ac91bf24263eacadb902e820703948068103237e3eaa081c0e5201a053486e8fc281df00d48fc40eba3f222b2072c147006a056c79580e51f8605248ca8faa81cb03940ab8faa81cb056c795803500ed03461ae8ff48173065423f80151fe902ce7fa847f03223f0a01ac0d101ca03ac7bc8f2b006a040c03780ef201a0b8435d86c701d63cac077900d01ca3de4078903d017202cc7d5819b1ff2181c102902e81671aec36386b90ec2040c059904b01d63cac0728f7901de4034078903d01a202dc14d818b20860b941da8263070e4104369904705d647d4303824a85d706544ae8ff484c71aec36386bd1e56016c1c68b0109ce168c81d82630c0e07d40ca84911fe90ba6a038ff485cb1f6406b824f049740bc125903a83170cbc35d86c70166412c0758f2b01de40340728f7901e240f405b840707fa242c81d8607032a0c2c7fa8d3503150a6e35d86c701d63cac0728f7901e240f4822829b20860dec82083b7250e3cfc06b824f0a3240bc735903a85371ae43b080b3209603ac795805b01ca3de403d80ef201a03c481e80b707a2574cb05892f0882110c299903f208e487434d840b2b110966279904683ab4ad47fa410381d63cac077815b201902ce078903d04d203ac795805b01ca3de401a807b01de403406887010d7202cc82383db035e1e5a059c0d101e203ac0728f7901de403405990411e5600d438081030d761b1c81e80b903aa3fd40ca8607040b43fc81d41d58d7203c481e826901d63cac02d80e51ef201ec077900d01a207544978797207e06ac4788fc283ab0f641ea9043208a0ff474241038d821ca435d86c70d7a40f41348f2b00b640bc7fc80d723ea09647d583b7032a))))) (q (q (q (ReplayFast.packedGroup 6 0x74c01e80e51dee3be422380c1018a48cc0568116818b10c401e87630ece1d643bf834108f2129c1de911681831b6487986d280b30e3c00280031f56039406a81af033613cc0f183890e0641048bb86d3012d001679580d3000a4112007c0031f5606fc0e280d12019001625880031f563cac01b80e5006a0f74002800f081a01bc35c86bf0ec21b843b6877f0db23f0c02c88db06f60e1c82181f52092110c0a6836d034e072c29c86cf207e168c136405987ba00d420680031f56039482082a708621b4c821944b08c20e049658059201a05ec2798a2880b341242c786090112039401a90c704c2179c82583db0bb214ccaff8441185a11ea007c0031f5600dc0728035076a0f247bc800f0336066480694091fe900161fc84ef07ba12c404480031f563cac01b80e5006a01bc35c86bf0ec21b843c6877f0db23f0c02c904108621b4c23c90430882512c230832f2bfe11fc28692ed1fea001424a835d0be253940f3900c80b313bc79584e708fe12c404480031f5600dc0728035070e41241bd904303ea110c1bf84c7209606ec8ff903e802701240018fab007a039400786f50fce0ed435c86bb0ec245140608013244a3fd2009d03d00f2000c7d580e500b2031482580d706f6410c977831d00264ee441d40d7a096572c46d904501ae03ce1bd904281af0c8c97740c5806a154a02cd03d00b2000c7d580e527b652cc10185250226000c7d580f301ea21dc7e185a5038a0082060c05900063eac01e80e5049e40ec9ed82030a4a044c141824901e621dc2d2409f8112000c7d5803d01ca1bd400783b508c20ad423f8ff50083000c7d5819901ee1ae435d86ed0d8e06140018fab033200d40da81b3208e40fc1f3886910ae010204acfc3012a1b6c0018fab01ea066c07283892436410204ac0031f561b2404a83b7013d02e6072806e80ef000c7d5819301ee039403b921b1e56027e1c49040813700d444483dd00063eac3788183013640f442f827b08ad026e0018fab01ee06a4378818508fe00d4444809b2096039406e81e309de139c82080031f5603dc1ee80e500aa486c27986d7208e1d8427290f50882410c1ec92328137039413e8289207a005481f407780063eac06c82c92082139c23f835c80ab06a40018fab01ee3f0c02a8f2b01b2352c16486f12082061402bc47f09cd01560018fc31f5603dc07283892082486c36b86e12846025a00ac0dd03c1001684c849506f20e0431c855c8007005482180572082000c1c18f2b007601ca001c03500060fe404d8f790d7e1c140028fc309de039402a900d0c3a4a047fa4055837e057427c87ec800b015c820800309de039401a800501fe3fd402a8f2b007601cc35c86bf0dc21c143f9904707f213e404d900d0c3a3de202ac005006a04648ca400580aa3fd400280771e56005404bc383208501de80680572082000c27780e5006a012c35f870502050016001800509f2411a002c0551fea039401a87f30a921afc00291b31e550016072800480ab49dc9eb9047088a04a400a904300ae410400184ef01ca40341c18f2b02f200ec02580f90d7e1dfc23c842b01d2049c0c784cb00aa002a025c03b0e01005602b800309de039400a842b086e04040258fc3088e58343be87610dc20914ae98615208e0ba4822404b8006005402b843702024b74931842b20820c7c27780e5006a444c0c8900d1fea0b3c823813f02be3cac01d80d900de1aec35f87590e0a031430e83b5013d005600a83f90005005602b904101ca00d404d8f79002a41141db804b1f864f747958de50dea055c35c844108861d5488990470e1e40340e680b88097005482283d1006a026c7bc805720820edc0728447246623943b3847f0a9218544c18ff4802b00d404d8f7906ca000c27780e5002a3f0c223804b03ea13e480680772c923fd203bc6e50c39005602b904101ca4f7479586f50d721d8436990472ba20052025c0572082000c27780e5088e48cc3b385490f1e18547fa80ff280e411c0dc804b098d015e00184ef01ca0dec82180531ef2015c82283891e561bd40ab86bf0886111c38290471f8613e40e6900d0c3a075202bc3891e560ca41e388db0112014c7bc837b2086015c07286f50d721afc37087050efe01dc2158363070e4a8442180fd01fe3f0c7fa84470c2901de00184ef01ca583423c8fc30882110c07e9113208e501c7fa861d2019001637a8004809711fc0c7404987123caa020d03b0c0e40f200acff5000613bc07286f50d7e1c1430e914f2019003e37a80d324a5000e0018035001e0f2404d400f8006030482080351ef20054795838b070601dc82490431f86111c8ca8169201a0354007902f0a3601041fd82990cfa002c0254041a05e146c18f8f7900820f7401a840d076a0d0c3ab875b0ec21b24977836b012e412c299909d105d003e00a8f2b006a46540b4900d0706410c03b8fc3088e0e2c824804900060224060800f01ae29f45ea81dd1735035eaf693930a524c249f981d11135003e00a8f2b0706410c01a800f00ee3f0c22380c120820c7c1c5904900060f7404480e50c120fec33e874f2c66116c22f866927a23fd430a86e90dd61ca43b592ef2096214c30f903f207a42dc806816903dd005600a8f7901ca1bd436087290d761b1c00183dd006a0b14817811b081a0ed406b411b8c12) (ReplayFast.packedGroup 6 0x1b2c03284f3035e0f6c23a915301960af4009935080af159c074802b11160622028cbbb00a201560008c1480a3194c33887d3216215540fc849f17d1012614a8baa808f15443ee40458b9615b4985402383e613440118497092606f431c816080471344011946b0001008e26883e9008a008c05b82250001008e7d184d1064a008c66895f6808b1344a058000807b141cada403986aa143a01bc4f9254d00d62da8554804312bc2e087c8802b04443bd40138672143a007c027213213da004c5bb0ada1552002c2f52705000e004801500063eac0078f2b006e001435d8072800b000c7d5843101ca003c7958005208a0c8400480370702412401c902f006a1d641a083b5076e51747bc400f87060026010800f208600248068005208a000c7d580e5007a13bc00981631e56055c7bc95d300a61d9c820877f25f500f60108009201a003c002904520860c8c0018fab01ca00d486e8f2b006e055c7bc95d3014e014c3b3875920821dfc52b8431076a11eca2e800a80430024806800f037e00d40f890430886411c00484f92019004e00480ef2019003e8218fc3088e001482290431f86003cae980031f5603d4002904506460f4407280350ec61d9c3b78549073a4f0430a9659208e3fd481f808510a61fe49a3400f80063eac7e18005208a410c1e880e5076a003c82083b71ef24a147958447008a48cc3b3876b0a921b0c0519570801f3f0c82180531ef20124002904501ca062a004c005208a0204009904100120f4c0d7800f00963cac0018fab08620c840728383059e410a007c009007a003c79583830409003e01e82610012008410280031f5600d41ef838120921b6403c8fc3019e001482281c52bc2003a01ec0a5007a3cac0018fab00264104022800901ca01bc35f877f09e64bea01ec005208a004c82083210012000c7d580e50706253482140218a921afc05280031f56004c82080450171004e00980211fea021401e81c500920014822800907a606bc0018fab01ca00d402d803701b201bc35c86bf0ec21d54085870504c2078c06783e307be412c82183232ba6582c25985cf073d00f600480031f5603947e1803d1e5600dc06c806f0d720914079403d800a411404a80c680430024002904500063eac242835d0091004e0018fab0336031a004c005208a00241e89043002600561bd90408027411c002904500120f5482580031f56004c79580370e021aec3ac86b90e2a00d4218832106820ed41db839307223de41ae80831fea07244588021207640f411e945d205d004e002904500120f4404b40098012412c009903f035a411c00290450102000c7d58035007a3cac01b80d90e02015c35f826d0e0a22c400a81c91ef23fd40c982c900a100f6004904b002640fc8238005208a000c7d58035008e015401e826704da40f44589311039240bc7fa80f7032604e41c490492082146c1908369068a1d7c36f405580c2025a023d04707de074c0018fab01ca035406e8f79207a020c010861f07160734824918102ea0e24023902f0a624104993851b25ca10c4515403d8012412c009903f035a00148228081006a1e5c37f80150e123de200ac1ad00063eac072819b002a1c2c81e4009802640fc0d68005208a02040018fab04ea002482080551ef200f406a804900af016c89b870080ab0024028c05320810026009903f04ea06b400290450102000c7d580e50862012c795805100ba00247e180551ef2015c00290450642000c7d5804501ca0d043ab875d0eaa1b741cd811508fe064c0c88ff480ab0edc9134051800a41140408013207e06b413a804b1e56015406a80dd1ef240f41c5904900a21d5c3b08841012d014600290450642000c7d58431008a0d141a0851b076a01448174055800a411404081ad04ea012c795832100063eac218804522f21d6c11583408097016c06c91370095004e8238005208a000c7d58035039e0f8442d903b00264104022843106420154795805b01b2012c35c86bb0d7a1d543ac8341076e3de404188532096099435581a9035602ca02ac0031f56004c8208431208e001482280e5006a015482580df10a63de404283b7244e03dc7fa405580063eac0099041008a411c0e7803507c2216c81d81d3000a4114137805510a202140418ff5116a3de43fe83b722e101561c5805480af0ed49424055a07a40ec1378005208a165482090490c1e025c420853528f1004e02480d900063eac01b9047039e00d41f0885b20761c0435d86c700a63de40cd80930c0e20bc81e801304f646dc824404193be138a002c0051ef20f240028f79006a0272002c0031f56039401e8005201a03540cd8059208e0f740208ff50922139c82084312ba23f0c07a893f244e13bc1da93d1026e19a43fb4041800a403402c904700063eac0cd8055039a010436d807680831c0c04d40058112000c7d580e5015a3cac06986f5000a3fd40cc82c90082015c8204005815a3cac072809f20861bd435f877f0d761d6435c8761071e001482380031f56124427390e520821104218831f24664fac23d834507b215ac158409f871e02b4002904703863cac04f8ff50922063204fc32f00063eac0cc809e815b0e0c82180031f5603941c49041086202b47e181630182411c3698763228a4edcabb8ff48183058c38940ada0860c7c0018fab0862)) (q (ReplayFast.packedGroup 6 0x1a143e040258002435c01982a300aa0204028843f03de005409e802500e6008ca6a830b0169009600090d700aa014421f813d00660a8c0408015004a07bc011830b010602d2039c0330002435c151808100aa014400a843f027a043c01292dd00ea58f40f794eb11da1984011830b016a06243238089169a2d54341807281130a540868a7680a3009400094eb006623b49cf80510112159c00a802308e62e640ef87c6811300945d98bc500a2009400094eb006623b49cf85830ace00cc000801517de2e7c5f887a308050146000803300a24e7a041cb4f052a2e5a040c00107164e7a028c08103b50096000939f0716000433080830f96435c532813b027a53ac02a823502c2114c9cf85830566108c01982a303de0094972820b07fa038c011830b0102402c80b901500a2587480d408380024e7c1c580828103005404094d48107000486b81ef00460b0411b408188e6537c1e14077846e008a02ac0770001014679181591f4100ce47f80008047008c893800900aa26e2011c033043200244dc89bb00462704000856b138601442aa4023804600cc4d894ff1366101423289b6804700244dc801500460c2c0f789ad0b6e00cc10c864703b60a8c2164023935a005401982190102270401189c3224e00cc10c8015001226e42db864713760ecc4d440238066086400a80811382198401185670ce9008e00a8033043200244dc86470b6e008c4da868303b64b4a040c009137216dc337856f000215544e14033801226e404089c1135a26a40418015224e26ec01989af010b1cc422892e48107262400489b90c8e162c2ed939f135e270c2de867f05ea10143e889b68103002401589b880ab00ac4e04009901a01544e08081001226cc02a8467138102064d892bd06aa10dc080841b05a10156041805501020fe44d7408180aa101400a867f0b7218c44d8864909561ecc89387f51376172c0424009a362015404489b10102026c4d784ab138200a42028015101a000410e821b134e270c1b8867f04b6002421089ba8137026c04489c101420154040809d138608642aa409d901a25d204dc055136202244e0880d259226d424f89a7013625d44e1409b80aa101400a8009285226ea040c055080a020400a40899362192402a8405002a086404080551f5215ec4dd8567080a005405889c30046471c4da85c30d063fb2042c9a9285e26b2041d4eb138501564db80831362015423289b280ab539c02a40838c620152040c5bb134d015602a91b100d5015665f89c080671824019870d136500ce00a803300aa270c2e58081136a4b7419c8108810312f438b403389fe196c00a85690b7a191c40389b7094e02044da8683082a12cc4bd819f006602247f6851f111e04cc19e80dd04d21e2c0fe91ad01f606a41ca4081a5ba0ce425d89c300ef0e1c9cf4055802a008c4da8415101a19842a384b1124226f4330854709ae12c425086830ad216f43238a4f0f9e04cc19c86b3071e10dc309863d0b8616b48888281106901462df89a68043480416092b8802b00845fa8055137e01dc0288c1316f22e9c00a923508e62f3203bcba716f201544df802117ea2f6c45d8b9080ab2e9c5bc8051182600845fa82dd21ae305403b8bdb08ca2f344c28197151101460288bdb004211ac5fa4051974e2de43378001182a008404189bf1292105c01582e317fd008644b8ba7151201540108c13137e1914015808517fe2fa43418029042a086c10e8b5f02ee2f34028825f0101015602a8c15013653ac3238bfe8137015460a802317d2225c5bc877917b6105432f8a89224e53ac6038bff09fe23042588787172101565bc8ba7010626fc02a8b90812f0c5c10040938942024a027c04f0801025632c8990812716cc70f401d843a0072044c4a7077101560428be9151206042518b79025e0b7460a920100aa2f6a042cb79174e2a240118c150cfe0bd432c8985179a19242568b91060e0ab40448c130f520b745ed8679010a104431c86370cc62d7c2678c070d5a30340f284c51776006407095ff01223c84864853b1f1502263248ba70046305433f8b79151219bc01580e917fe141c0f28029177608545af805104bd021e90080858cfa13ec1c587b68043304c01084751799008660980851826000460a802100724672010cb5f0052086c10e8c150cfe191454488970fae00845dd835b058a018a042c02b17fd020e04181d71511020e0428bf501062f345c88545124e12d45f440859d5a02145ed8487179a11d403b8c12810b0bd49a5874d0e5e16645c8408388e62fd200ad4ff1776539c5ff8077182a4e7c86b95010ace301c27f82dd137e020c5f484a10e1a2a2400a8bcc81070e049f14077a402539ca7f8bff0c8e199433f82dd00ee2fd433a870d224e159c5e68c0707f2021c5dd408187f22eea03bc0770b422a2203bc4b1096a2fa420f88fd2aee1252039c7b3239e1efc165406185561c6202ec65d0b960bd405d40138026016202dc6710faa1f6c39086b3213e02bc38e405981b60514073405786b620c4517405585f64452028c92d01d201442df80190312141c02a85670a550156496805104a20a545bc86530ce21f5439a90a71721014614a8b79125a03a402b8051125a12ac2aa805480af0a545bc892d05260a3c02b8bbb00aa12ac3298891112a191433f82f504ae) (q (ReplayFast.packedGroup 6 0x1f52023c5bb0cfe00a410a80e90a0e191419c835315fe1ecc3a5804700b229dc53989532a51011e3228b69172e020c15f403d80520854074850704360874015858f1046000400b8645173e2fe45ab806d16e219fc17a8677002a161c27a852917660ce402c8a80802f005c5cf802b17de2d5c014821500022fe4326802316e203a417a803d002a016c0688039011500f60158bef0a0e00f427a84f71766170404240178002008c01b8029043a086c2028215002a005c07488170112012c327856d008e011417a80d080970054000804b0117191423a8e3116a22f245b585bb28522bfc15f4089806e00a410d821d002e205c0118475173100de015803716e50216326867f121a00e465f407f843a00a2036c06d09ed01ce249800880cb0fe457f40638c8a19fc17a867716b607ec10386450cfe0bd433b8b5280bf493c46f405da10241fc242900280af449c5ec404d810a0fe402e802b246a2c94000923506a25674a14889f0cda086c10e80571062018c026833721bd01762c883f925be48d400084e3047e0b7c03981ef2045011e5b3805b1691011600a805b16c5009e04b80ce8017191c2df82cc8013002c893800917c6191c0238a7f00022fb433f8b9d004e2dbc5aa804505ea16fc3e8840517c1011e53f800b001200045f681e900ba18e4398804717c6191c5ce8b6f00462bc4436405d801600240008bed221619d42b3805d002a2e745b78be5018a2d5202ecc811b863a6c74b805d1a190116323800117da00545ce8b6f13422f92009c5bd0d95002e0058bea8013002c5f580130c62539c004892b28520fe4a5684f7008a017c3248bc280bf2f4c0008bed0cfe1ecc3fa805f1d1e2bec750405f80022fb404c8be0808b13dc0008bed1c8a39b47538ea3036e192432b80c28013004c00a8bb1014629fc0008bed29ce18c433f8bc30c922d545e9825f08d2085400482dd0451004e00580b317d5002e00583fb002600045f68a7f002a2d542dd8555005601fc032804517c5004e00583f902fd002e578805f001608540008bed0c8a19fc12d855500562f8c53f8b551762141c00940818672016202fc019008e017c074404596aa16ec014821500022fb4322867f04be01145d8942917c9017e01482150a0e00045f686450cfe4b0c27a833914fe2d5402c8bb0806b163c0508034808f298c12385bf18a100de0158ba1005600140008c02800b011c074802b0cde017c0448005006e16840c48567080a3abc28685e11ece4ffca648573019500de074804700be00141468567006e188c074802b008e017c0c48004806f03a4015804700be022401b87b9000a06242f084051d5d00de17a86530e92492c01b40058ca654a49c280050b8600de3a580890ace19fc01586450962020401b808b01a6101470e8eaf09fa324a01bc4b10ace19bc9848559006d02063a9874b0cfe19144a080c1010100de5ed8df9006e12f44c28e9a811712c42ac874921621a3c015866f1ece1014121896d019607e44928203001502260158a8280bf011c17a802b01d2194c322867106121fc43ea87d30fba1f5c395875306262a0c13484b107b6170c17a867f0b1e4d2c0d780dd00be176430681ff010302ec5da89ab17c5017e3a38791015202b402f82d2808f0204202804700560622023c5330ca619bc0449309008e19c2044c4050103194c015808901022a0a044c02b05ea194c07486710fe21f4c3ee90b10ea62fbc3dc84b5162e07e40448aee81030bd4040854526961d2c3a687490df21cbc85886950a6e17542e983cf05a654ac157844503722fbc23b8471096a02ac09886e30dde061c388940d0116045a069c66f165e034c75785d71cf248d472a40d387fe5862068c56d0aad033e9ff964e80cb183c3088064804b15a401240cb942a2952063c2f1239d03162b4805c818316e40f640bb8d06578a05cc001041902de0d88bd9016b02c414840b38b0a0ae496840b1932a084a057d09509e640aa025c47517a10036006804a815b00349ae40ab801a1d92054c00d0da9029e006829c809330540248b62814b000418340a3a9ba2d5203fc00116de2e1c17d8bec80fb0bd4601407b80f62004ace88bd10aa59b44ab892903d6209a03dc35500fa049408e912d10fa106c03d407d86aa12249d9407b908614ba006c0a5015a1f5403d8865233a159c006807d00fe21ac03d864d2aaa170c056874b23520a34307862311b1003603e807f10d601ec3269555015a1f5439680a70b1e003405580a92a564664051919c815b0004432873510d601f403f92c51145029e074807b90d620cc03d81d303ba075c441880b010e227203dc83300fa01ec05381a1033a128c256810f10f64b2c43940a78df61d44430934b014b0004451408785ba021a051d22b0a6e235204fc477004502760008bf8811300ac3378b59000207642e083b51c2619143f4868d0df61d4c5418091013a258c965810f024602240d2409d800202746e18ddd1b9634f43928302813b00045f78b8b0f4e300a04dc11d1c010226039802b164502060ee8bee80ef2ea454581dd17ed01d65d48a8b182e296c5fb4073939e221202ac8dd2c0613ea028c3eb24be160c877403794ba11bc73d40258ade3022000c0010cc219d401b82f3004900de1c580eb058200043308025025e1f2c01b8076804b0004ad580248067) (ReplayFast.packedGroup 6 0x2e000800b02422f52005c4b3097a0272002c00500f60062002c0010186035c01880290056007c01f80050c8e0064010943d001600e2014c03f0142007c01f8029006e00040614029803e0014323867f01ae1a343a98019002e00d4044802b003256b40518028806b00ac002803d006a007a01fc04d003100f600f82f1008900de01e867f0142035c0028647003200843f190b100162e6c34b84050131002e04580d70142001400580190042075c011803701ae00143238019287a005cad6403d8cfe028406b80050c8e0064010806d007202248e786570fa2074c8b9959100fd00d600a867f01ae191c33b802a805320a4011401d8192447a00cc01d0056000432480350052030c06b80010152006201ac001003a192401480c3080a01d2014c029000202b4050809f080a00d42e08063009601fc03680d5012a011a01ac029007900c600285bf006900a61fd80c0804f12c425a8026804301ec01080d7000a191c02680a10052007c33f868d0dfa10140268021082e10e408781230046035c04580bb017a0212014d2b9082e00a4091825280534ae4010804d015a105c062807b0b1a4c2400080d72c7a00a433f803f1dd500a60028a4f067210da012c1df018d006605190d080270064893801280330d5400286470032004c19c804d050a00f404180350cfe01f200cc02500260d5c1a4837b0052006400a402980f2159c20b866b0a5a4ae407e88a1006244a4a634019804a014c0268739056e0e2400c84350aea05cc0354019806e0094029804d264e0dec1a48357002601e42b38339003210e4042802911b601cc070804101fe199c450803122521582014c567009a0adcb1f932b0aea01cc1c7803d0106428c3b9823b2162183c38d401980b2006404284b30ace58fc0418029005601dc2a24059809a00f408280610966000402c405387ba0f84029843500e61a0c1ef80130ace0f8c2af80cd004a0d540028647067201340558097007a08b49ff85110b5a00648c3809280a7004c1ef856707c6157c066822d0a224ed42ad4025804a0ce4029403f80b600fc048806280a7001420280010106182401580850856014a03ed3510115009699f80138026007c00980e9010a0094009802a804b004c074833908560d54002802500a7032c2de84a70102191c347867f011601d403b935105f20bdc1e28135222e02343a584b9014e0c6a009c0e901ca01f402980ef01e6004c0f480b480272e7c32383fb03d22ecc2bc830b002503ce00080e917f200045d580ef000203940f489c311762e52077c0530ace01f47d4800101ca03a45ef85671f522f542b38fa917360fec17a867f0c8e2ebc2de87d114f9014e0f480e901ca01f42b38fa9016600040298a3914c2283452685d71339014e2b3807d01d23ea4a5383fb071202cc0778b9b1bfe10e4af9805318ea07bc55f8b0e81df11b45f7407d80fa0052072c5671f5203a40f48b7116da02d6236802280fb01f405a856916e902d603e860906aa039468e407d81d20dec2b3838906aa4e7c03e8569016a302a075c017087102d62b48567273e182402682b71a1e0c3403c80b50c1e2e8c17a80ef28061fec3a980f30632056c07540f39e72213479740ef89621e845ec8575036102d62b48567273e182415b8d0f061a07dc5d182f51e7a02d4075c1e9004502d60ad951a80fb159c9cf8609009a0adc687830d174218240fb823317f6159c03e80b481d310141aa93090ace19f4160806881cf2dd4072c0150ad22dca033c3dd00cd025e24e84a1012d038e23f84e88013125c00440e18932002206fc49b00110376266800881b7107c004407b8c6201ea027c04f27cd01861cb84bd00c1035e06b84af0115035e01e804d011612b400e40d58112077403640d3888e3f82068c443088a0b62067d0691ffa121483540cb803a013401e4005800a300200fc005003d01ee002807a80ef001403b4075800a01d2062c0051811030e002886e818300140b540bb800a08e2056c005055102ae00283a28153001448a40a3800a24b2050c0051189027e00294aa8137001423d4099800a374204bc0051c31022e0028a8a811300145514085800a2fda041c005182d0206002889880ff0014648406d800a3122031c0051959016e0028e3280b30014761404b800a30ea023c005185101160028b92807f00145a3403d800a2ef201cc00518f500de0028bdc806b00145b0402b800a2ea2014c00516f500760028bce80330014607401788320022002c037002e0014000802900fe086c00c88a510620b8c04f4019809a00142778579007200a42aa896b0032026c00e4017802e05f40024017800a005c2388b82802f00041208005002e0054238800509de13dc000802b0c8a2f1c5e880290b0e08545a883fb006a2eb45e585070102491a00bc0050056005c01e8bc7005211ac10d85fb178100f62388004804f0efc0044017800a306c30480050c9e15b441c85bb00322d44327856d0ce21f543c2814f0b761824000800506a6059c5b18335007e0022002c02b0002005c5d08c03000a2dca00bc0e90002005c014821b042a00f4a0e8405002a009c5d58b7d17a2194c022856d181617ec7714027880a0054a0e80e9008e2d345a482f501a22d6ca14802702de018a023c64d0cfe101400a941d0052085407485bb008e143c8ce805b1c86)))) (q (q (ReplayFast.packedGroup 6 0x6600b80590546005400080211842196400c40218002005415180170cae0066008867f060e229c189906d1f5e3bf49c1874b0072171c30587b32542166c63484ab18ad005e000802880270044183812d1f9611a4173401180020064277806100420064277802500320c1c01080110056004c0218017096a12cc5ef402b8022006401081a3096600aa008c307004200440a38e37005e011450f402f8042004400c846d0345004600c8307002213bc010842b2052011479c80d900260e1c21f908d000600ec028802e802701240578639002610da022c38b071254b40244011803e004200cc20d0042012c026830700a60e1c1c080450716010c21f8bd5002e106c001840700ce00c40a38a1f01da13e400c4053809218e4005843880970c1c010804b00a2000c21f8439070e014a028c04d004201441c08045265606c2028c0490c7210dc1bd801301a64242025c307009613ec028805b00260e1c01080572122000c069405b860e012c010843f086e000c31c80490716287c018405180420dec02d80508097003427c806903620f7c02e4025845e00aa00ec4050b8600b40258073003e1a3c02280270c46593412691512b0600740a1802509ee01740314025805a191c33f8023171a2e8c5ad8bf10b7e0092039c01f14b21014757846d004e2f62016c5cb00e601d42e180270b9a00b403c8623080a03c403b40798a662ddc01395ff07ee1694289837880ef170c311868f049a48c413c801d01621a4482a402d8b96005401685cd174a009caae804500ed00b617a85cd0cfe007c03a80050046009c02283fb005a01dc5fe8bb90c8e082454340778a66170cb26824d0c4609dc13d85a92bfe02c203ac5cb002901ce022801480e3003446684c2800757d4001406f82da000a036d1fd0005011e023800280d72d6c5d18295002901a601089fa80c70c1c03140659eea473c5a64063816e02fc0d180d120a9018600f81ee80bb00841bc832700b7106c21b400581660012028c05100090166a73800480af01a40024053a94e0012027cfa90009012e2bf8004809319d400240478ce60012022c58b000901062bd8004807f160c002403d8b12001201cc2c3000500de0028fa900ad00d60048a7a806700245564031803e008a017c06f1fce026a015c00b01d500a60028bab00522fe400f802303be00ac60180b3002a2d8c9dd874b0b760a8c0248a8d03de12a47768a3e805700a40178bbf009a13dc3238bab17f2007c01181df16fa2d8c2df802a805f191c5d5802917f2007c01181df16fa129c2de802b80662e52014c24107f22efc0158c030b7a191c5d5801f004600a454681d7041a473a015c0050c622f44a738bdf003e11a4011402987f22efc2578a8c801b449c002400b8582000a004cb990012002c5e2800d0bae2daa006c001001a007e00282dd0005003667c8b9900162f140048a3311763552005c00117a22dac002800d0c8e2e6417a867f00060b7401181d7001601948e7400d800a2e6400691271c620b545e4400b8b6e16f400a83ff1759002600484f70946002c5e040099782001400494e7178d00360028bc701660052004c0051732191c0048bc50002007c16e802317a22f045b581d70d9616dc0064027a9fe0012006c00529fe0052005c0052402199406d80dd02c90026004800117a100265e0867f1732077432380090d96031c65840098a322e642df8d630f2a307c013854480070294002800901723c0477f8003003e2fc400580212bda53fc27b8ba3002a19dc1e1400b800a007c004800317e22f64005802303d211945e4400b97b211b45f840098a860012001c0052402001429980290172000401794710006181418783ef07da0aea001c02f005214cc11980030172007c000802b2bfe002403883eb09d6552483e9077064e069c80e82730a6e0f54839800d20f60e1479940098a6600bc01595ff005202e4000800b25da17fc800907720f21214004400b805e00ac01485330466000c05c80310a6e002c7e9844520f1002e0148233000609ccaff801f00020c3c1868379064e069c0e381c10662037c02e800b2112421c811838507aa003414340319fb61114845402b805214cc11980030172007c00095bf0bfe01c4015402f8a6600bc0028029000251c40fb402f805e00a42998233000602e400f800100e241f4adf8537070241ea017c0290a6608cc001801f005e2f5401880350a6e13cc1c09088806b13cc8454031805202e4000803520fa00c48134035805214cc11980030a6e0e0401480b9000241ec812803183820c32017c0290a6608cc00180b9003e00049c38bd52b7e000c279830d0382407c29e90268057000c9c38445084d00a605280050172007c475901d0a86480401480c90172007c000801d20f213cc5ea844508863f4c83a92ed2c1257fc06f4029800a033406480b9003e000407180a520f24804005401f8172001433e838b000a00a433e8589000a480400f8235058a00ba014c001060e001400f920100460b14014829f11ba553a014c14b242609c200fc0052402000433c83070c760b1c05c80070052007c4808022805300141148001060e51c405c82a30cf218ec1638015029e013c89381e9042e55f40008a7116b62d8c5a68b5104222d22003c005000e05a4043401f828257cc15982c680330a8c0d88227019d) (ReplayFast.packedGroup 4 0x66000800d002e0054001801900520bd45418799007e2a1200cc001001a00a400b801500060104542895305a9005e000800d002a000c53b8011173212b400f80230c9200a432c867f008e55745bf82ad002e1a348b9811f08d21ad42588b9b05ae036c094845c802f16ec5a6400d8002003400b84ad14e5005e0088b6a801b00445b58029002a192433f8b671692470c33b4003806200340018017022229da006c0010006005c0888015001a0a8c4a98018801b00040068021004a08340008307028e0e0c389845b0362089a012c015001a0a540008029014a30640108221000500860a3804f11b9003600681d3000200a400a8003002e044410683190e9242c498d8a8480330c1c3d7901302aa0a2c7974017802200d2009c011178a11b45e04003802a004c00082a3009e003400b801901ce0084096846900220a8c0a380031f2657bc1738fae800700445cc800d01ce0a8c00183071f960bd40144021809e00dc2b48bd680333ec40018fd102a2054c80c91bf1e61005e008804f0042023a009c013002201645cd84691731004e00a801700320a54009802505aa00da012c05916d9004e00880150032005c1518001002611a4019401380220a5433f8059028e0bd402f86250cee13dc02a80128033004402c8015003238c4010c469044d)) (q (ReplayFast.packedGroup 3 0x400f8007060e55dc10682a3005219fc0048215002a000c02381d300da237400d8107097e00d417f800f0c92083c032803d029d001e00080292386000c01f8011000200a400f80230032005c052800d005a0a8c0358bc91f9611cc0a98bf1000e3cba00cc0a5002e008400f80230032287a010c001000601bc01f82548033170c15180010052007c004821503a601c48c98f75169a2d245a586592a39005e000801f0046000c183820d0716088a006cfe302a2054c81691bf1e7900260088001001a00a400b82f50cfe0054001801f0046006400481d7095a192447191cf0b5e00840208b8d012a3012010c14f0029) (q (ReplayFast.packedGroup 2 0x1014013801f0002009c0028b9b08ca10145cf400180060004011802900260074004846917a900260ef84652a362db2002c0111731000e002803d0005001e00a801f0002008c15180072aee0c1c106800924060a2c87686f305b6087c8094009803e008c0008307041a002400582971f4e056479440098022) (ReplayFast.packedGroup 0 0xe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31774 : (runProg 6 (evenMask 217) (s31774,get4 s31774 0) p31774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h64 h84 h90 h91 h94 h100 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s31774 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3922 u96 96),(R Z7353 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4820 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z2071 104),(R (R Z5181 u20 20) u84 84),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2874,Z5722,Z2874,Z2874⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4162 u20 20) u84 84),(R Z7745 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4914 u20 20) u78 78) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2297,(R Z5286 u86 86),Z2297,Z2297⟩,⟨(R u62 (R u57 Z3129 57) 62),Z5808,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4428 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1577,(R Z5016 u78 78),Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R Z5476 u91 91),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3470,(R Z6535 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z609,Z4720,Z609,Z609⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u100 Z2698 100),(R Z5576 u93 93),(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3732,Z6980,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4026,(R Z7447 u28 28),(R u65 Z25 65)⟩,⟨Z917,Z4856,Z917,Z917⟩,⟨(R u121 Z2123 121),(R (R Z5213 u86 86) u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2923 104),Z5740,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4186 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z4934 u78 78) u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2356 62),(R Z5305 u86 86),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R Z3260 u125 125) u128 128),Z5828,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z481,Z4540,Z481,Z481⟩,⟨(R u1 Z1666 1),(R Z5035 u78 78),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2586,(R Z5497 u91 91),Z2586,Z2586⟩,⟨Z3528,Z6770,Z3528,Z3528⟩⟩,⟨⟨(R Z676 u30 30),(R Z4747 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1902,(R (R (R Z5121 u20 20) u84 84) u96 96),Z1902,Z1902⟩,⟨Z2758,(R Z5607 u96 96),Z2758,Z2758⟩,⟨Z3782,Z7068,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4084 u78 78),(R Z7589 u28 28),(R u1 Z42 1)⟩,⟨Z1062,Z4874,Z1062,Z1062⟩,⟨Z2189,(R (R Z5238 u86 86) u96 96),Z2189,Z2189⟩,⟨(R u121 Z2963 121),Z5761,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4314 u91 91) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4969 u78 78) u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2417,(R (R Z5430 u91 91) u93 93),Z2417,Z2417⟩,⟨Z3357,Z5851,Z3357,Z3357⟩⟩,⟨⟨(R Z543 u91 91),Z4606,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1734 u36 36),(R Z5052 u78 78),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2642,(R (R Z5517 u93 93) u96 96),Z2642,Z2642⟩,⟨Z3609,Z6867,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4766 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1948 u40 40),(R (R Z5148 u20 20) u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2792 62),(R Z5625 u96 96),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3828,Z7199,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7650 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z4893,Z1129,Z1129⟩,⟨(R Z2240 u108 108),(R Z5269 u86 86),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3045 121),Z5784,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4366 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1461,(R (R Z4988 u78 78) u96 96),Z1461,Z1461⟩,⟨Z2446,(R Z5458 u91 91),Z2446,Z2446⟩,⟨Z3422,Z5872,Z3422,Z3422⟩⟩,⟨⟨Z575,Z4664,Z575,Z575⟩,⟨Z1758,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1758,Z1758⟩,⟨Z2663,(R Z5557 u93 93),Z2663,Z2663⟩,⟨Z3642,Z6902,Z3642,Z3642⟩⟩,⟨⟨Z779,(R (R Z4800 u91 91) u96 96),Z779,Z779⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5165 u20 20) u84 84),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2852,(R Z5644 u96 96),Z2852,Z2852⟩,⟨Z3868,Z7263,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3978 u20 20) u84 84),Z7367,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R Z4828 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5185 u20 20) u84 84),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2878,Z5727,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4170 u20 20) u84 84),(R Z7766 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4918 u20 20) u78 78) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2316,(R Z5291 u86 86),Z2316,Z2316⟩,⟨(R u62 Z3188 62),Z5815,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4440 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u96 96),(R Z5020 u78 78),(R (R (R Z1602 u91 91) u93 93) u96 96),(R (R (R Z1602 u91 91) u93 93) u96 96)⟩,⟨(R u121 Z2541 121),(R Z5480 u91 91),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3498,Z6713,Z3498,Z3498⟩⟩,⟨⟨Z638,(R (R (R Z4733 u20 20) u78 78) u84 84),Z638,Z638⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2706 100),(R Z5581 u93 93),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3738,(R Z6999 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4034,Z7458,(R u65 Z30 65)⟩,⟨(R Z942 u20 20),Z4861,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2131,(R (R Z5220 u86 86) u91 91),Z2131,Z2131⟩,⟨(R u57 Z2939 57),Z5747,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4200 u86 86) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R (R Z4953 u78 78) u91 91) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u62 Z2364 62),(R Z5310 u86 86),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3319,Z5835,Z3319,Z3319⟩⟩,⟨⟨Z493,Z4548,Z493,Z493⟩,⟨(R u65 Z1692 65),(R Z5039 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z5501 u91 91),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3550,Z6784,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4753 u20 20) u84 84) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1911,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1911,Z1911⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z5611 u96 96),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3800,Z7076,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4096 u78 78),(R Z7595 u28 28),(R u65 Z63 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4881,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2207,(R (R Z5245 u86 86) u96 96),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5767,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4332 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R (R Z4975 u78 78) u93 93),Z1352,Z1352⟩,⟨Z2426,(R (R Z5435 u91 91) u96 96),Z2426,Z2426⟩,⟨Z3375,Z5858,Z3375,Z3375⟩⟩,⟨⟨Z547,Z4624,Z547,Z547⟩,⟨(R u100 Z1740 100),(R (R (R (R Z5058 u20 20) u84 84) u86 86) u91 91),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2647,(R Z5540 u93 93),Z2647,Z2647⟩,⟨Z3614,Z6887,Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4771 u86 86) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1954 104),(R (R Z5152 u20 20) u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2828,(R Z5631 u96 96),Z2828,Z2828⟩,⟨Z3833,Z7227,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4138 u20 20) u84 84) u96 96),Z7699,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z4898,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2246 44),(R Z5273 u86 86),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z3056 121),Z5790,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4382 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R Z5003 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2451,(R Z5463 u91 91),Z2451,Z2451⟩,⟨Z3428,Z6043,Z3428,Z3428⟩⟩,⟨⟨Z583,Z4682,Z583,Z583⟩,⟨(R Z1788 u36 36),(R (R (R Z5091 u20 20) u84 84) u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2667,(R Z5561 u93 93),Z2667,Z2667⟩,⟨Z3649,Z6923,Z3649,Z3649⟩⟩,⟨⟨Z802,(R Z4805 u91 91),Z802,Z802⟩,⟨(R u71 Z2019 71),(R (R Z5169 u20 20) u84 84),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2856,(R Z5648 u96 96),Z2856,Z2856⟩,⟨Z3876,Z7277,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3992 u91 91),Z7428,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R Z4834 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),(R (R Z5189 u20 20) u84 84),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2891,Z5731,Z2891,Z2891⟩⟩,⟨⟨Z267,(R (R Z4177 u20 20) u84 84),Z7780,Z267⟩,⟨Z1191,(R (R (R Z4924 u78 78) u86 86) u96 96),Z1191,Z1191⟩,⟨Z2336,(R Z5296 u86 86),Z2336,Z2336⟩,⟨Z3231,Z5819,Z3231,Z3231⟩⟩,⟨⟨Z453,(R Z4456 u96 96),Z453,Z453⟩,⟨Z1614,(R Z5026 u78 78),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z5485 u91 91),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,(R Z6738 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4738 u78 78) u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1873,(R (R (R Z5112 u20 20) u84 84) u93 93),Z1873,Z1873⟩,⟨Z2723,(R Z5585 u93 93),Z2723,Z2723⟩,⟨Z3756,Z7038,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,Z7503,(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4866,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u44 Z2151 44),(R (R Z5225 u86 86) u93 93),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z2945 57),Z5751,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4230 u86 86),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4958 u78 78) u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2401,(R (R Z5421 u91 91) u93 93),Z2401,Z2401⟩,⟨Z3333,Z5840,Z3333,Z3333⟩⟩,⟨⟨Z515,Z4564,Z515,Z515⟩,⟨(R u65 Z1700 65),(R Z5043 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z5507 u91 91),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3579,Z6837,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4758 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1921,(R (R Z5140 u20 20) u84 84),Z1921,Z1921⟩,⟨(R u62 Z2777 62),(R Z5616 u96 96),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,Z7126,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4110 u78 78),Z7604,(R u65 Z67 65)⟩,⟨Z1080,Z4885,Z1080,Z1080⟩,⟨Z2232,(R Z5260 u86 86),Z2232,Z2232⟩,⟨(R u57 Z3021 57),Z5772,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R Z4340 u91 91),Z334,Z334⟩,⟨Z1360,(R (R Z4980 u78 78) u96 96),Z1360,Z1360⟩,⟨Z2430,(R (R Z5439 u91 91) u96 96),Z2430,Z2430⟩,⟨Z3386,Z5863,Z3386,Z3386⟩⟩,⟨⟨(R u44 Z553 44),Z4636,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u100 Z1749 100),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2655,(R Z5548 u93 93),Z2655,Z2655⟩,⟨Z3618,(R Z6891 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z754,(R Z4776 u86 86),Z754,Z754⟩,⟨(R u7 Z1990 7),(R (R Z5156 u20 20) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,(R Z5636 u96 96),Z2839,Z2839⟩,⟨Z3854,Z7246,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4150 u20 20) u84 84),Z7715,(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2254 44),(R Z5277 u86 86),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z5796,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4400 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1557,(R Z5007 u78 78),Z1557,Z1557⟩,⟨(R u44 Z2455 44),(R Z5467 u91 91),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3445,(R Z6309 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z593,Z4698,Z593,Z593⟩,⟨(R u100 Z1793 100),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z5565 u93 93),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3670,Z6937,Z3670,Z3670⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4809 u91 91),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5173 u20 20) u84 84),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨Z2863,Z5710,Z2863,Z2863⟩,⟨Z3880,Z7298,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4010,Z7442,(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z4851,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 Z2115 121),(R (R (R Z5208 u86 86) u91 91) u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2904 u40 40) u64 64),Z5736,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4181 u20 20) u84 84),Z7830,(R (R Z294 u78 78) u86 86)⟩,⟨Z1202,(R (R Z4929 u78 78) u86 86),Z1202,Z1202⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5301 u86 86),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3254,Z5824,Z3254,Z3254⟩⟩,⟨⟨(R u90 Z469 90),Z4516,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5031 u78 78),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2560,(R Z5492 u91 91),Z2560,Z2560⟩,⟨Z3521,(R Z6754 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z657,(R Z4743 u78 78),Z657,Z657⟩,⟨Z1885,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1885,Z1885⟩,⟨Z2741,(R Z5600 u96 96),Z2741,Z2741⟩,⟨Z3775,Z7056,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4064 u78 78) u91 91),(R Z7522 u28 28),(R u1 Z38 1)⟩,⟨Z1032,Z4870,Z1032,Z1032⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z5232 u86 86) u93 93),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2956 121),Z5757,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4244 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z4964 u78 78) u91 91),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2409,(R (R Z5425 u91 91) u93 93),Z2409,Z2409⟩,⟨Z3351,Z5845,Z3351,Z3351⟩⟩,⟨⟨Z526,Z4582,Z526,Z526⟩,⟨Z1712,(R Z5047 u78 78),Z1712,Z1712⟩,⟨Z2623,(R (R Z5513 u93 93) u96 96),Z2623,Z2623⟩,⟨Z3594,Z6853,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4762 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1934,(R (R Z5144 u20 20) u84 84),Z1934,Z1934⟩,⟨(R u62 Z2786 62),(R Z5621 u96 96),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3824,(R Z7178 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4120 u78 78),Z7634,(R u65 Z71 65)⟩,⟨Z1088,Z4889,Z1088,Z1088⟩,⟨(R Z2236 u108 108),(R Z5265 u86 86),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3031 57),Z5776,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4359 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1366 u28 28),(R (R Z4984 u78 78) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2439,(R Z5454 u91 91),Z2439,Z2439⟩,⟨Z3413,Z5868,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z561 44),Z4646,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u100 Z1754 100),(R (R (R Z5067 u20 20) u84 84) u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2659,(R Z5552 u93 93),Z2659,Z2659⟩,⟨Z3633,Z6895,Z3633,Z3633⟩⟩,⟨⟨Z771,(R Z4781 u86 86),Z771,Z771⟩,⟨(R u7 Z1996 7),(R (R Z5160 u20 20) u84 84),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,(R Z5640 u96 96),Z2848,Z2848⟩,⟨Z3861,(R Z7255 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4156 u20 20) u84 84),(R Z7738 u28 28),Z194⟩,⟨(R u71 Z1161 71),(R (R (R Z4910 u20 20) u78 78) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5282 u86 86),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z5802,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4414 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1563,(R Z5011 u78 78),Z1563,Z1563⟩,⟨(R u104 Z2489 104),(R Z5472 u91 91),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3452,(R Z6411 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z597 u108 108),Z4710,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1817,(R (R (R Z5099 u20 20) u84 84) u91 91),Z1817,Z1817⟩,⟨Z2693,(R Z5572 u93 93),Z2693,Z2693⟩,⟨Z3708,(R Z6961 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4813 u93 93) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z5177 u20 20) u84 84),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2868,Z5714,Z2868,Z2868⟩,⟨Z3885,(R Z7333 u28 28),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u78 78),(R Z7354 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4824 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z2072 104),(R (R Z5182 u20 20) u84 84),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2875,Z5723,Z2875,Z2875⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4163 u20 20) u84 84),(R Z7751 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4915 u20 20) u78 78) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2304,(R Z5287 u86 86),Z2304,Z2304⟩,⟨(R u62 (R u57 Z3130 57) 62),Z5809,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4432 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1579,(R Z5017 u78 78),Z1579,Z1579⟩,⟨(R u57 Z2518 57),(R Z5477 u91 91),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3471,(R Z6563 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z620,Z4722,Z620,Z620⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u100 Z2700 100),(R Z5578 u93 93),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3733,Z6983,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4028,(R Z7450 u28 28),(R u65 Z27 65)⟩,⟨Z935,Z4857,Z935,Z935⟩,⟨(R u121 Z2125 121),(R (R Z5216 u86 86) u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2926 u118 118) u128 128),Z5741,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4187 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z4935 u78 78) u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2358 62),(R Z5307 u86 86),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R (R Z3261 u125 125) u128 128),Z5829,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z482 90),Z4542,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u1 Z1672 1),(R Z5036 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2590,(R Z5498 u91 91),Z2590,Z2590⟩,⟨Z3531,Z6779,Z3531,Z3531⟩⟩,⟨⟨(R Z677 u30 30),(R Z4749 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1903,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1903,Z1903⟩,⟨Z2761,(R Z5608 u96 96),Z2761,Z2761⟩,⟨Z3783,Z7070,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4086 u78 78),(R Z7590 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4875,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u44 Z2194 44),(R (R Z5241 u86 86) u96 96),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5763,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4320 u91 91) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1328 90),(R (R Z4970 u78 78) u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2418,(R (R Z5432 u91 91) u96 96),Z2418,Z2418⟩,⟨Z3359,Z5852,Z3359,Z3359⟩⟩,⟨⟨(R Z544 u91 91),Z4610,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1735 u36 36),(R Z5054 u78 78),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2643,(R (R Z5519 u93 93) u96 96),Z2643,Z2643⟩,⟨Z3610,Z6884,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4767 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1949,(R (R Z5149 u20 20) u84 84),Z1949,Z1949⟩,⟨Z2825,(R Z5626 u96 96),Z2825,Z2825⟩,⟨Z3829,(R Z7217 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4132 u20 20) u84 84) u91 91),Z7654,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),Z4894,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2241,(R Z5270 u86 86),Z2241,Z2241⟩,⟨(R u121 Z3046 121),Z5785,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4368 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),(R (R Z4989 u78 78) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2448,(R Z5460 u91 91),Z2448,Z2448⟩,⟨Z3424,Z6029,Z3424,Z3424⟩⟩,⟨⟨Z577,Z4674,Z577,Z577⟩,⟨Z1763,(R (R (R Z5072 u20 20) u84 84) u86 86),Z1763,Z1763⟩,⟨Z2664,(R Z5558 u93 93),Z2664,Z2664⟩,⟨Z3644,Z6915,Z3644,Z3644⟩⟩,⟨⟨Z780,(R Z4802 u91 91),Z780,Z780⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5166 u20 20) u84 84),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2853,(R Z5645 u96 96),Z2853,Z2853⟩,⟨Z3873,Z7264,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3979 u20 20) u84 84),Z7412,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R Z4830 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z2076 104),(R (R Z5186 u20 20) u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2879,Z5728,Z2879,Z2879⟩⟩,⟨⟨Z258,(R (R Z4171 u20 20) u84 84),(R Z7767 u28 28),Z258⟩,⟨Z1177,(R (R (R Z4919 u20 20) u78 78) u84 84),Z1177,Z1177⟩,⟨Z2318,(R Z5292 u86 86),Z2318,Z2318⟩,⟨(R u62 Z3191 62),Z5816,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4444 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5021 u78 78),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u121 Z2542 121),(R Z5481 u91 91),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3500,Z6716,Z3500,Z3500⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4734 u78 78) u86 86),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2709 100),(R Z5582 u93 93),(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3739,Z7002,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4036,Z7459,(R u65 Z31 65)⟩,⟨Z943,Z4862,Z943,Z943⟩,⟨Z2136,(R (R Z5221 u86 86) u91 91),Z2136,Z2136⟩,⟨(R u57 Z2940 57),Z5748,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4204 u86 86) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z4955 u78 78) u91 91),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u62 Z2365 62),(R Z5311 u86 86),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3322,Z5836,Z3322,Z3322⟩⟩,⟨⟨Z499,Z4552,Z499,Z499⟩,⟨(R u65 Z1694 65),(R Z5040 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z5502 u91 91),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3572,(R Z6808 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1914,(R (R (R Z5126 u20 20) u84 84) u96 96),Z1914,Z1914⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5613 u96 96),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3801,(R Z7097 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4100 u78 78),(R Z7596 u28 28),(R u65 Z64 65)⟩,⟨(R Z1075 u93 93),Z4882,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2226,(R (R Z5246 u86 86) u96 96),Z2226,Z2226⟩,⟨Z3018,Z5768,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4333 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1353,(R (R Z4976 u78 78) u93 93),Z1353,Z1353⟩,⟨Z2427,(R (R Z5436 u91 91) u96 96),Z2427,Z2427⟩,⟨Z3382,Z5859,Z3382,Z3382⟩⟩,⟨⟨Z548,Z4626,Z548,Z548⟩,⟨(R u100 Z1741 100),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2649,(R Z5542 u93 93),Z2649,Z2649⟩,⟨Z3615,Z6888,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R Z4773 u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u104 Z1963 104),(R (R Z5153 u20 20) u84 84),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2830,(R Z5632 u96 96),Z2830,Z2830⟩,⟨Z3835,Z7239,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4139 u20 20) u84 84) u96 96),Z7702,Z141⟩,⟨(R u7 Z1141 7),Z4899,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2248 44),(R Z5274 u86 86),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z3058 121),Z5791,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4386 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1553,(R Z5004 u78 78),Z1553,Z1553⟩,⟨Z2452,(R Z5464 u91 91),Z2452,Z2452⟩,⟨Z3430,Z6095,Z3430,Z3430⟩⟩,⟨⟨Z584,Z4684,Z584,Z584⟩,⟨(R Z1789 u36 36),(R (R (R Z5092 u20 20) u84 84) u91 91),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2668,(R Z5562 u93 93),Z2668,Z2668⟩,⟨Z3651,Z6926,Z3651,Z3651⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4806 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u71 Z2021 71),(R (R Z5170 u20 20) u84 84),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2859,(R Z5650 u96 96),Z2859,Z2859⟩,⟨Z3877,Z7292,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3994 u93 93),Z7435,(R u1 Z16 1)⟩,⟨Z859,(R Z4836 u96 96),Z859,Z859⟩,⟨(R u57 Z2089 57),(R (R Z5190 u20 20) u84 84),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2899 u40 40) u64 64),Z5732,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z268,(R (R Z4178 u20 20) u84 84),Z7781,Z268⟩,⟨Z1196,(R (R Z4926 u78 78) u86 86),Z1196,Z1196⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5298 u86 86),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R Z3232 u64 64),Z5820,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4460 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5027 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z5487 u91 91),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3506,Z6739,Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z4740 u78 78),Z653,Z653⟩,⟨Z1874,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1874,Z1874⟩,⟨Z2726,(R Z5586 u93 93),Z2726,Z2726⟩,⟨Z3759,Z7042,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4051 u20 20) u78 78) u84 84),Z7510,Z35⟩,⟨(R (R Z968 u84 84) u91 91),Z4867,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2161,(R (R Z5227 u86 86) u93 93),Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z5752,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4232 u86 86),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4959 u78 78) u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2402,(R (R Z5422 u91 91) u93 93),Z2402,Z2402⟩,⟨Z3335,Z5841,Z3335,Z3335⟩⟩,⟨⟨Z517,Z4568,Z517,Z517⟩,⟨(R u65 Z1701 65),(R Z5044 u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z5508 u91 91),Z2613,Z2613⟩,⟨Z3589,(R Z6839 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4759 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1923,(R (R Z5141 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u62 Z2780 62),(R Z5617 u96 96),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3818,(R Z7128 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4114 u78 78),Z7615,(R u65 Z68 65)⟩,⟨Z1082,Z4886,Z1082,Z1082⟩,⟨Z2233,(R Z5261 u86 86),Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z5773,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4344 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1362 u28 28),(R (R Z4981 u78 78) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2431,(R (R Z5440 u91 91) u96 96),Z2431,Z2431⟩,⟨Z3388,Z5864,Z3388,Z3388⟩⟩,⟨⟨(R u44 Z555 44),Z4640,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u100 Z1750 100),(R (R (R Z5064 u20 20) u84 84) u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2656,(R Z5549 u93 93),Z2656,Z2656⟩,⟨Z3619,Z6892,Z3619,Z3619⟩⟩,⟨⟨Z758,(R Z4777 u86 86),Z758,Z758⟩,⟨(R u7 Z1992 7),(R (R Z5157 u20 20) u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,(R Z5637 u96 96),Z2842,Z2842⟩,⟨Z3858,(R Z7248 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4151 u20 20) u84 84),(R Z7733 u28 28),(R (R Z165 u20 20) u36 36)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z4906 u20 20) u78 78) u84 84) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2255 44),(R Z5278 u86 86),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3106,Z5799,Z3106,Z3106⟩⟩,⟨⟨Z387,(R Z4404 u93 93),Z387,Z387⟩,⟨Z1558,(R Z5008 u78 78),Z1558,Z1558⟩,⟨(R u44 Z2461 44),(R Z5468 u91 91),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3446,Z6315,Z3446,Z3446⟩⟩,⟨⟨(R Z594 u108 108),Z4702,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u100 Z1797 100),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z5568 u93 93),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3671,Z6940,Z3671,Z3671⟩⟩,⟨⟨(R Z809 u96 96),(R Z4810 u91 91),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u104 Z2059 104),(R (R Z5174 u20 20) u84 84),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2864,Z5711,Z2864,Z2864⟩,⟨Z3881,Z7301,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4014,Z7443,(R u65 Z21 65)⟩,⟨(R u90 Z899 90),Z4852,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2117 121),(R (R (R Z5209 u86 86) u91 91) u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u104 Z2910 104),Z5737,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4182 u20 20) u84 84),Z7831,(R Z295 u78 78)⟩,⟨(R Z1203 u20 20),(R (R Z4930 u78 78) u86 86),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2347 u125 125),(R Z5302 u86 86),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3257,Z5825,Z3257,Z3257⟩⟩,⟨⟨Z470,Z4524,Z470,Z470⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5032 u78 78),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z5493 u91 91),Z2576,Z2576⟩,⟨Z3522,Z6755,Z3522,Z3522⟩⟩,⟨⟨Z663,(R Z4744 u78 78),Z663,Z663⟩,⟨Z1893,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1893,Z1893⟩,⟨Z2743,(R Z5601 u96 96),Z2743,Z2743⟩,⟨Z3776,(R Z7058 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4068 u78 78) u93 93),(R Z7568 u28 28),(R u1 Z39 1)⟩,⟨Z1044,Z4871,Z1044,Z1044⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5233 u86 86) u93 93),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z2957 121),Z5758,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4246 u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z4965 u78 78) u91 91),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2412,(R (R Z5426 u91 91) u93 93),Z2412,Z2412⟩,⟨Z3352,Z5848,Z3352,Z3352⟩⟩,⟨⟨Z532,Z4586,Z532,Z532⟩,⟨Z1729,(R Z5048 u78 78),Z1729,Z1729⟩,⟨Z2625,(R (R Z5514 u93 93) u96 96),Z2625,Z2625⟩,⟨Z3595,Z6854,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4763 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1942,(R (R Z5145 u20 20) u84 84),Z1942,Z1942⟩,⟨(R u62 Z2787 62),(R Z5622 u96 96),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3825,Z7191,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4122 u20 20) u84 84) u86 86),Z7637,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),Z4890,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2237 u108 108),(R Z5266 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3032 57),Z5777,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4360 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1367,(R (R Z4985 u78 78) u96 96),Z1367,Z1367⟩,⟨Z2440,(R Z5455 u91 91),Z2440,Z2440⟩,⟨Z3415,Z5869,Z3415,Z3415⟩⟩,⟨⟨(R u44 Z564 44),Z4652,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1755,(R (R (R Z5068 u20 20) u84 84) u86 86),Z1755,Z1755⟩,⟨Z2660,(R Z5553 u93 93),Z2660,Z2660⟩,⟨Z3635,Z6898,Z3635,Z3635⟩⟩,⟨⟨Z772,(R Z4782 u86 86),Z772,Z772⟩,⟨(R u7 Z1997 7),(R (R Z5162 u20 20) u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2849,(R Z5641 u96 96),Z2849,Z2849⟩,⟨Z3862,(R Z7256 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4159 u20 20) u84 84),(R Z7739 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4911 u20 20) u78 78) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5283 u86 86),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z5804,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4416 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1566,(R Z5013 u78 78),Z1566,Z1566⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5473 u91 91),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3456,(R Z6493 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z598 u108 108),Z4712,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2694,(R Z5573 u93 93),Z2694,Z2694⟩,⟨Z3713,Z6971,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),(R Z4816 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z5178 u20 20) u84 84),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2869,Z5715,Z2869,Z2869⟩,⟨Z3886,Z7334,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u78 78),(R Z7356 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z4825 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5183 u20 20) u84 84),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z2876,Z5725,Z2876,Z2876⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4166 u20 20) u84 84),(R Z7753 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z4916 u20 20) u78 78) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z5288 u86 86),Z2310,Z2310⟩,⟨(R u62 (R u57 Z3131 57) 62),Z5811,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4434 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z5018 u78 78),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,⟨(R u121 Z2535 121),(R Z5478 u91 91),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3472,Z6589,Z3472,Z3472⟩⟩,⟨⟨Z621,Z4728,Z621,Z621⟩,⟨(R u100 Z1854 100),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2703,(R Z5579 u93 93),Z2703,Z2703⟩,⟨Z3735,Z6990,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4030,(R Z7451 u28 28),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z4859,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2126 121),(R (R Z5218 u86 86) u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2937 57),Z5742,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4188 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z4936 u78 78) u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u62 Z2360 62),(R Z5308 u86 86),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3263 u125 125),Z5830,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u90 Z486 90),Z4544,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u1 Z1675 1),(R Z5037 u78 78),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2596,(R Z5499 u91 91),Z2596,Z2596⟩,⟨Z3545,Z6782,Z3545,Z3545⟩⟩,⟨⟨(R Z678 u30 30),(R Z4750 u78 78),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1905,(R (R (R Z5123 u20 20) u84 84) u96 96),Z1905,Z1905⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5609 u96 96),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3789,(R Z7072 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4088 u78 78),(R Z7591 u28 28),(R u1 Z44 1)⟩,⟨(R Z1072 u86 86),Z4876,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2196 44),(R (R Z5243 u86 86) u96 96),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5765,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4328 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z4971 u78 78) u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2420,(R (R Z5433 u91 91) u96 96),Z2420,Z2420⟩,⟨Z3372,Z5855,Z3372,Z3372⟩⟩,⟨⟨(R Z545 u91 91),Z4614,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1736 u36 36),(R Z5055 u78 78),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,(R Z5534 u93 93),Z2645,Z2645⟩,⟨Z3611,Z6885,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4769 u86 86) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1950 u40 40),(R (R Z5150 u20 20) u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2826,(R Z5628 u96 96),Z2826,Z2826⟩,⟨Z3830,Z7220,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7688 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z4895,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2243 44),(R Z5271 u86 86),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z3047 121),Z5786,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4372 u93 93) u96 96),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1470 u30 30),(R (R Z4990 u78 78) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2449,(R Z5461 u91 91),Z2449,Z2449⟩,⟨Z3425,Z6031,Z3425,Z3425⟩⟩,⟨⟨Z578,Z4678,Z578,Z578⟩,⟨Z1765,(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),Z1765,Z1765⟩,⟨Z2665,(R Z5559 u93 93),Z2665,Z2665⟩,⟨Z3645,Z6920,Z3645,Z3645⟩⟩,⟨⟨Z783,(R Z4803 u91 91),Z783,Z783⟩,⟨(R u71 Z2016 71),(R (R Z5167 u20 20) u84 84),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,(R Z5646 u96 96),Z2854,Z2854⟩,⟨Z3874,Z7272,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3980 u20 20) u84 84),(R Z7413 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R Z4832 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z2080 104),(R (R Z5187 u20 20) u84 84),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2882,Z5729,Z2882,Z2882⟩⟩,⟨⟨Z262,(R (R Z4172 u20 20) u84 84),Z7773,Z262⟩,⟨Z1182,(R (R (R Z4920 u20 20) u78 78) u84 84),Z1182,Z1182⟩,⟨Z2320,(R Z5294 u86 86),Z2320,Z2320⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z5817,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z436,(R Z4448 u96 96),Z436,Z436⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5022 u78 78),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 Z2544 121),(R Z5482 u91 91),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3501,Z6731,Z3501,Z3501⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4736 u78 78) u91 91),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2714 u84 84),(R Z5583 u93 93),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3750,Z7003,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4038,Z7460,(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4864,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u44 Z2138 44),(R (R (R Z5222 u86 86) u93 93) u96 96),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u57 Z2941 57),Z5749,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4216 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),(R (R Z4956 u78 78) u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2367 62),(R Z5312 u86 86),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,Z5837,Z3326,Z3326⟩⟩,⟨⟨Z503,Z4556,Z503,Z503⟩,⟨(R u65 Z1695 65),(R Z5041 u78 78),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u122 122),(R Z5503 u91 91),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3574,Z6823,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1919,(R (R Z5138 u20 20) u84 84),Z1919,Z1919⟩,⟨(R Z2771 u125 125),(R Z5614 u96 96),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3803,Z7112,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4102 u78 78),Z7598,(R u65 Z65 65)⟩,⟨Z1077,Z4883,Z1077,Z1077⟩,⟨Z2228,(R Z5258 u86 86),Z2228,Z2228⟩,⟨(R u57 Z3019 57),Z5770,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4334 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,(R (R Z4977 u78 78) u93 93),Z1358,Z1358⟩,⟨Z2428,(R (R Z5437 u91 91) u96 96),Z2428,Z2428⟩,⟨Z3384,Z5860,Z3384,Z3384⟩⟩,⟨⟨(R u44 Z550 44),Z4628,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1743,(R (R (R (R Z5060 u20 20) u84 84) u86 86) u96 96),Z1743,Z1743⟩,⟨Z2651,(R Z5543 u93 93),Z2651,Z2651⟩,⟨Z3616,Z6889,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R Z4774 u86 86),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5154 u20 20) u84 84),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2836,(R Z5633 u96 96),Z2836,Z2836⟩,⟨Z3837,Z7241,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4140 u20 20) u84 84) u96 96),Z7703,(R Z162 u20 20)⟩,⟨(R u7 Z1143 7),Z4900,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2249 44),(R Z5275 u86 86),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3069 u91 91),Z5793,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4392 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1554,(R Z5005 u78 78),Z1554,Z1554⟩,⟨Z2453,(R Z5465 u91 91),Z2453,Z2453⟩,⟨Z3441,Z6305,Z3441,Z3441⟩⟩,⟨⟨Z586,Z4692,Z586,Z586⟩,⟨(R Z1790 u36 36),(R (R (R Z5093 u20 20) u84 84) u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2671,(R Z5563 u93 93),Z2671,Z2671⟩,⟨Z3661,Z6934,Z3661,Z3661⟩⟩,⟨⟨(R Z806 u78 78),(R Z4807 u91 91),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u71 Z2022 71),(R (R Z5171 u20 20) u84 84),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2860,(R Z5652 u96 96),Z2860,Z2860⟩,⟨Z3878,Z7295,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4006,Z7436,(R u1 Z17 1)⟩,⟨Z864,(R Z4837 u96 96),Z864,Z864⟩,⟨(R u57 Z2095 57),(R (R Z5191 u20 20) u84 84),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2900 u64 64),Z5733,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z269,(R (R Z4179 u20 20) u84 84),Z7794,Z269⟩,⟨Z1197,(R (R Z4927 u78 78) u86 86),Z1197,Z1197⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5299 u86 86),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R Z3233 u64 64),Z5821,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,(R Z4464 u96 96),Z462,Z462⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5029 u78 78),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z5488 u91 91),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3517,Z6749,Z3517,Z3517⟩⟩,⟨⟨Z654,(R Z4741 u78 78),Z654,Z654⟩,⟨Z1876,(R (R (R Z5114 u20 20) u84 84) u93 93),Z1876,Z1876⟩,⟨Z2735,(R Z5598 u96 96),Z2735,Z2735⟩,⟨Z3762,(R Z7043 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4052 u20 20) u78 78) u84 84),Z7513,(R u1 Z36 1)⟩,⟨(R Z969 u91 91),Z4868,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2171,(R (R Z5229 u86 86) u93 93),Z2171,Z2171⟩,⟨(R u57 Z2948 57),Z5754,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4236 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4960 u78 78) u91 91),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2404,(R (R Z5423 u91 91) u93 93),Z2404,Z2404⟩,⟨Z3339,Z5842,Z3339,Z3339⟩⟩,⟨⟨Z518,Z4576,Z518,Z518⟩,⟨(R u65 Z1703 65),(R Z5045 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R (R Z5511 u93 93) u96 96),Z2619,Z2619⟩,⟨Z3591,(R Z6845 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4760 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,(R (R Z5142 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u62 Z2781 62),(R Z5618 u96 96),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3821,Z7139,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4116 u78 78),Z7630,(R u65 Z69 65)⟩,⟨Z1083,Z4887,Z1083,Z1083⟩,⟨Z2234,(R Z5262 u86 86),Z2234,Z2234⟩,⟨(R u57 Z3029 57),Z5774,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4348 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z4982 u78 78) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2433,(R (R Z5441 u91 91) u96 96),Z2433,Z2433⟩,⟨Z3390,Z5865,Z3390,Z3390⟩⟩,⟨⟨Z557,Z4642,Z557,Z557⟩,⟨(R u100 Z1752 100),(R (R (R Z5065 u20 20) u84 84) u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2657,(R Z5550 u93 93),Z2657,Z2657⟩,⟨Z3620,Z6893,Z3620,Z3620⟩⟩,⟨⟨Z761,(R Z4778 u86 86),Z761,Z761⟩,⟨(R u7 Z1993 7),(R (R Z5158 u20 20) u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,(R Z5638 u96 96),Z2843,Z2843⟩,⟨Z3859,(R Z7250 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4152 u20 20) u84 84),(R Z7734 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2258 44),(R Z5279 u86 86),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z5800,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4408 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1560,(R Z5009 u78 78),Z1560,Z1560⟩,⟨(R u44 Z2467 44),(R Z5469 u91 91),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3447,Z6341,Z3447,Z3447⟩⟩,⟨⟨(R Z595 u108 108),Z4706,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u100 Z1799 100),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z5570 u93 93),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3675,Z6950,Z3675,Z3675⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4811 u91 91),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5175 u20 20) u84 84),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2865,Z5712,Z2865,Z2865⟩,⟨Z3882,(R Z7322 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R Z7444 u28 28),(R u65 Z22 65)⟩,⟨(R u90 Z910 90),Z4853,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2119 121),(R (R Z5211 u86 86) u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2911,Z5738,Z2911,Z2911⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4183 u20 20) u84 84),Z7852,(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1205 u20 20),(R (R Z4931 u78 78) u86 86),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 Z2351 62),(R Z5303 u86 86),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3258 u125 125) u128 128),Z5826,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z476 90),Z4532,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1659,(R Z5033 u78 78),Z1659,Z1659⟩,⟨Z2581,(R Z5494 u91 91),Z2581,Z2581⟩,⟨Z3524,Z6761,Z3524,Z3524⟩⟩,⟨⟨(R Z673 u30 30),(R Z4745 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1894,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1894,Z1894⟩,⟨Z2744,(R Z5604 u96 96),Z2744,Z2744⟩,⟨Z3778,Z7059,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4072 u78 78) u96 96),(R Z7578 u28 28),(R u1 Z40 1)⟩,⟨Z1046,Z4872,Z1046,Z1046⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5234 u86 86) u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z5759,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4248 u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1322 90),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2413,(R (R Z5428 u91 91) u93 93),Z2413,Z2413⟩,⟨Z3353,Z5849,Z3353,Z3353⟩⟩,⟨⟨(R Z540 u91 91),Z4596,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1731,(R Z5049 u78 78),Z1731,Z1731⟩,⟨Z2632,(R (R Z5515 u93 93) u96 96),Z2632,Z2632⟩,⟨Z3596,Z6855,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4764 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1943,(R (R Z5146 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u62 Z2789 62),(R Z5623 u96 96),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3826,(R Z7192 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4124 u20 20) u84 84) u86 86),Z7641,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),Z4891,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2238 u108 108),(R Z5267 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3033 57),Z5778,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4362 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1436 90),(R (R Z4986 u78 78) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2441,(R Z5456 u91 91),Z2441,Z2441⟩,⟨Z3417,Z5870,Z3417,Z3417⟩⟩,⟨⟨Z573,Z4656,Z573,Z573⟩,⟨Z1756,(R (R (R Z5069 u20 20) u84 84) u86 86),Z1756,Z1756⟩,⟨Z2661,(R Z5555 u93 93),Z2661,Z2661⟩,⟨Z3637,Z6899,Z3637,Z3637⟩⟩,⟨⟨Z774,(R Z4783 u86 86),Z774,Z774⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5163 u20 20) u84 84),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2850,(R Z5642 u96 96),Z2850,Z2850⟩,⟨Z3864,Z7258,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4160 u20 20) u84 84),(R Z7740 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4912 u20 20) u78 78) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 (R Z2267 u36 36) 44),(R Z5284 u86 86),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z5805,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4418 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1569,(R Z5014 u78 78),Z1569,Z1569⟩,⟨Z2507,(R Z5474 u91 91),Z2507,Z2507⟩,⟨Z3458,Z6497,Z3458,Z3458⟩⟩,⟨⟨Z599,Z4714,Z599,Z599⟩,⟨(R u100 Z1847 100),(R (R (R Z5101 u20 20) u84 84) u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2695 100),(R Z5574 u93 93),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3725,Z6973,Z3725,Z3725⟩⟩,⟨⟨(R u1 Z819 1),(R Z4817 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z5179 u20 20) u84 84),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨Z2872,Z5716,Z2872,Z2872⟩,⟨(R Z3898 u78 78),Z7344,(R Z3898 u78 78),(R Z3898 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3977 u20 20) u84 84),Z7364,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R Z4827 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5184 u20 20) u84 84),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2877,Z5726,Z2877,Z2877⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4168 u20 20) u84 84),(R Z7756 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z4917 u20 20) u78 78) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2313,(R Z5289 u86 86),Z2313,Z2313⟩,⟨(R u62 Z3181 62),Z5814,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4436 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z5019 u78 78),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨(R u121 Z2538 121),(R Z5479 u91 91),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3489,Z6595,Z3489,Z3489⟩⟩,⟨⟨Z625,Z4732,Z625,Z625⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2704 100),(R Z5580 u93 93),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3737,(R Z6992 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4032,(R Z7452 u28 28),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),Z4860,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2128 121),(R (R Z5219 u86 86) u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2938 57),Z5746,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4196 u86 86) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R (R Z4952 u78 78) u91 91) u93 93),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u62 Z2362 62),(R Z5309 u86 86),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3318,Z5832,Z3318,Z3318⟩⟩,⟨⟨(R Z488 u78 78),Z4546,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5038 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R Z5500 u91 91),Z2602,Z2602⟩,⟨Z3547,(R Z6783 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z705,(R (R (R Z4751 u20 20) u84 84) u86 86),Z705,Z705⟩,⟨Z1909,(R (R (R Z5124 u20 20) u84 84) u96 96),Z1909,Z1909⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5610 u96 96),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3799,Z7073,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4092 u78 78),(R Z7594 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4879,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u44 Z2198 44),(R (R Z5244 u86 86) u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5766,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4330 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z4972 u78 78) u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2423,(R (R Z5434 u91 91) u96 96),Z2423,Z2423⟩,⟨Z3373,Z5857,Z3373,Z3373⟩⟩,⟨⟨Z546,Z4618,Z546,Z546⟩,⟨(R Z1738 u36 36),(R Z5056 u78 78),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2646,(R Z5538 u93 93),Z2646,Z2646⟩,⟨Z3613,Z6886,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4770 u86 86) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1951 104),(R (R Z5151 u20 20) u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2827,(R Z5630 u96 96),Z2827,Z2827⟩,⟨Z3832,Z7225,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7695 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z4896,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2245 44),(R Z5272 u86 86),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u121 Z3055 121),Z5789,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4380 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1471 u30 30),(R Z5002 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2450,(R Z5462 u91 91),Z2450,Z2450⟩,⟨Z3427,Z6041,Z3427,Z3427⟩⟩,⟨⟨Z580,Z4680,Z580,Z580⟩,⟨(R Z1787 u36 36),(R (R (R (R Z5089 u20 20) u84 84) u91 91) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2666,(R Z5560 u93 93),Z2666,Z2666⟩,⟨Z3647,(R Z6922 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z791,(R Z4804 u91 91),Z791,Z791⟩,⟨(R u71 Z2018 71),(R (R Z5168 u20 20) u84 84),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,(R Z5647 u96 96),Z2855,Z2855⟩,⟨Z3875,Z7276,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3990 u91 91),(R Z7424 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z4833 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,(R (R Z5188 u20 20) u84 84),Z2083,Z2083⟩,⟨Z2885,Z5730,Z2885,Z2885⟩⟩,⟨⟨Z263,(R (R Z4176 u20 20) u84 84),Z7779,Z263⟩,⟨Z1184,(R (R (R Z4923 u78 78) u86 86) u93 93),Z1184,Z1184⟩,⟨Z2332,(R Z5295 u86 86),Z2332,Z2332⟩,⟨Z3211,Z5818,Z3211,Z3211⟩⟩,⟨⟨Z440,(R Z4452 u96 96),Z440,Z440⟩,⟨(R (R Z1605 u91 91) u93 93),(R Z5023 u78 78),(R (R Z1605 u91 91) u93 93),(R (R Z1605 u91 91) u93 93)⟩,⟨(R u121 Z2547 121),(R Z5483 u91 91),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3503,Z6733,Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4737 u78 78) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1871,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1871,Z1871⟩,⟨Z2719,(R Z5584 u93 93),Z2719,Z2719⟩,⟨Z3754,Z7006,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z4865,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2141,(R (R Z5224 u86 86) u93 93),Z2141,Z2141⟩,⟨(R u57 Z2942 57),Z5750,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4224 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1251 57),(R (R Z4957 u78 78) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 Z2368 62),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3328,Z5838,Z3328,Z3328⟩⟩,⟨⟨Z514,Z4560,Z514,Z514⟩,⟨(R u65 Z1698 65),(R Z5042 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5506 u91 91),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3575,Z6830,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4757 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1920,(R (R Z5139 u20 20) u84 84),Z1920,Z1920⟩,⟨(R u62 Z2774 62),(R Z5615 u96 96),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3805,Z7119,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u78 78),Z7603,(R u65 Z66 65)⟩,⟨Z1079,Z4884,Z1079,Z1079⟩,⟨Z2230,(R Z5259 u86 86),Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z5771,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4336 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1359,(R (R Z4978 u78 78) u93 93),Z1359,Z1359⟩,⟨Z2429,(R (R Z5438 u91 91) u96 96),Z2429,Z2429⟩,⟨Z3385,Z5862,Z3385,Z3385⟩⟩,⟨⟨Z551,Z4632,Z551,Z551⟩,⟨Z1746,(R (R (R Z5062 u20 20) u84 84) u86 86),Z1746,Z1746⟩,⟨Z2652,(R Z5544 u93 93),Z2652,Z2652⟩,⟨Z3617,Z6890,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),(R Z4775 u86 86),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1977,(R (R Z5155 u20 20) u84 84),Z1977,Z1977⟩,⟨Z2838,(R Z5634 u96 96),Z2838,Z2838⟩,⟨Z3841,Z7245,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4148 u20 20) u84 84),Z7704,(R Z163 u36 36)⟩,⟨(R u7 Z1145 7),Z4901,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2252 44),(R Z5276 u86 86),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3071,Z5794,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4396 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1555,(R Z5006 u78 78),Z1555,Z1555⟩,⟨Z2454,(R Z5466 u91 91),Z2454,Z2454⟩,⟨Z3443,Z6307,Z3443,Z3443⟩⟩,⟨⟨Z589,Z4696,Z589,Z589⟩,⟨Z1791,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1791,Z1791⟩,⟨Z2677,(R Z5564 u93 93),Z2677,Z2677⟩,⟨Z3663,(R Z6936 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4808 u91 91),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u71 Z2023 71),(R (R Z5172 u20 20) u84 84),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2862,Z5709,Z2862,Z2862⟩,⟨Z3879,(R Z7297 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4008,Z7437,(R u1 Z18 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4850,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u121 Z2112 121),(R (R Z5192 u20 20) u84 84),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2902 u40 40) u64 64),Z5734,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4180 u20 20) u84 84),Z7796,Z270⟩,⟨Z1198,(R (R Z4928 u78 78) u86 86),Z1198,Z1198⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5300 u86 86),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R Z3234 u64 64),Z5823,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4468 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5030 u78 78),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2556,(R Z5489 u91 91),Z2556,Z2556⟩,⟨Z3519,Z6753,Z3519,Z3519⟩⟩,⟨⟨Z656,(R Z4742 u78 78),Z656,Z656⟩,⟨Z1879,(R (R (R Z5116 u20 20) u84 84) u96 96),Z1879,Z1879⟩,⟨Z2740,(R Z5599 u96 96),Z2740,Z2740⟩,⟨Z3763,Z7044,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4056 u78 78) u86 86),Z7520,(R u1 Z37 1)⟩,⟨Z1023,Z4869,Z1023,Z1023⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z5231 u86 86) u93 93),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z5755,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4240 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1317 90),(R (R Z4963 u78 78) u91 91),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2407,(R (R Z5424 u91 91) u93 93),Z2407,Z2407⟩,⟨Z3341,Z5844,Z3341,Z3341⟩⟩,⟨⟨Z519,Z4580,Z519,Z519⟩,⟨(R u65 Z1704 65),(R Z5046 u78 78),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R (R Z5512 u93 93) u96 96),Z2620,Z2620⟩,⟨Z3593,(R Z6846 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4761 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,(R (R Z5143 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u62 Z2783 62),(R Z5619 u96 96),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3823,Z7142,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4118 u78 78),Z7631,(R u65 Z70 65)⟩,⟨Z1086,Z4888,Z1086,Z1086⟩,⟨Z2235,(R Z5264 u86 86),Z2235,Z2235⟩,⟨(R u57 Z3030 57),Z5775,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4356 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R Z4983 u78 78) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2437,(R (R Z5442 u91 91) u96 96),Z2437,Z2437⟩,⟨Z3412,Z5866,Z3412,Z3412⟩⟩,⟨⟨(R u44 Z559 44),Z4644,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u100 Z1753 100),(R (R (R Z5066 u20 20) u84 84) u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,(R Z5551 u93 93),Z2658,Z2658⟩,⟨Z3632,Z6894,Z3632,Z3632⟩⟩,⟨⟨Z770,(R Z4779 u86 86),Z770,Z770⟩,⟨(R u7 Z1995 7),(R (R Z5159 u20 20) u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2847,(R Z5639 u96 96),Z2847,Z2847⟩,⟨Z3860,(R Z7254 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4154 u20 20) u84 84),(R Z7735 u28 28),(R Z188 u84 84)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z4908 u20 20) u78 78) u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2261 44),(R Z5280 u86 86),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3119 u122 122) u128 128),Z5801,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4412 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1562,(R Z5010 u78 78),Z1562,Z1562⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z5471 u91 91),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3451,(R Z6409 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z596 u108 108),Z4708,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1805,(R (R (R Z5098 u20 20) u84 84) u91 91),Z1805,Z1805⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z5571 u93 93),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3677,Z6957,Z3677,Z3677⟩⟩,⟨⟨Z811,(R Z4812 u91 91),Z811,Z811⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5176 u20 20) u84 84),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2866,Z5713,Z2866,Z2866⟩,⟨Z3883,Z7332,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R Z7446 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4855,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u121 Z2121 121),(R (R Z5212 u86 86) u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2914 104),Z5739,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4184 u20 20) u84 84),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1207 u20 20),(R (R Z4933 u78 78) u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 Z2354 62),(R Z5304 u86 86),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z3259 u125 125) u128 128),Z5827,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u90 Z480 90),Z4534,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u1 Z1663 1),(R Z5034 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z5495 u91 91),Z2582,Z2582⟩,⟨Z3527,(R Z6769 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R Z675 u30 30),(R Z4746 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1897,(R (R (R Z5120 u20 20) u84 84) u96 96),Z1897,Z1897⟩,⟨Z2757,(R Z5606 u96 96),Z2757,Z2757⟩,⟨Z3780,Z7062,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4080 u78 78),(R Z7588 u28 28),(R u1 Z41 1)⟩,⟨Z1049,Z4873,Z1049,Z1049⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5237 u86 86) u96 96),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2962 121),Z5760,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4252 u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z4968 u78 78) u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2415,(R (R Z5429 u91 91) u93 93),Z2415,Z2415⟩,⟨Z3355,Z5850,Z3355,Z3355⟩⟩,⟨⟨Z541,Z4598,Z541,Z541⟩,⟨(R Z1733 u36 36),(R Z5051 u78 78),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2635,(R (R Z5516 u93 93) u96 96),Z2635,Z2635⟩,⟨Z3606,Z6866,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4765 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1945 u40 40),(R (R Z5147 u20 20) u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2790 62),(R Z5624 u96 96),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3827,Z7193,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7643 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1102 u30 30),Z4892,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2239 u108 108),(R Z5268 u86 86),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3034 57),Z5780,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4364 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R Z4987 u78 78) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96),(R (R (R Z1445 u84 84) u91 91) u96 96)⟩,⟨Z2443,(R Z5457 u91 91),Z2443,Z2443⟩,⟨Z3420,Z5871,Z3420,Z3420⟩⟩,⟨⟨Z574,Z4660,Z574,Z574⟩,⟨Z1757,(R (R (R Z5070 u20 20) u84 84) u86 86),Z1757,Z1757⟩,⟨Z2662,(R Z5556 u93 93),Z2662,Z2662⟩,⟨Z3641,Z6900,Z3641,Z3641⟩⟩,⟨⟨Z777,(R (R Z4799 u91 91) u93 93),Z777,Z777⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5164 u20 20) u84 84),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2851,(R Z5643 u96 96),Z2851,Z2851⟩,⟨Z3866,Z7262,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4161 u20 20) u84 84),(R Z7742 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4913 u20 20) u78 78) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z5285 u86 86),Z2295,Z2295⟩,⟨(R u62 (R u57 Z3125 57) 62),Z5806,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4420 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1574,(R Z5015 u78 78),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z5475 u91 91),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3469,(R Z6533 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z603,Z4716,Z603,Z603⟩,⟨(R u100 Z1848 100),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2697,(R Z5575 u93 93),Z2697,Z2697⟩,⟨Z3729,Z6976,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z823 1),(R Z4818 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z2070 104),(R (R Z5180 u20 20) u84 84),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2873,Z5719,Z2873,Z2873⟩,⟨(R Z3918 u93 93),Z7351,(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31774 ok31774)
