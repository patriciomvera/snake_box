import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s23611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116992771199516700) (lf 57349) (lf 57349)) (node (lf 7449485359) (lf 1053965465221333056) (lf 7449485359) (lf 7449485359)) (node (lf 114912724066449) (lf 6789167515727921758234) (lf 114912724066449) (lf 114912724066449)) (lf 135255098540210)) (node (node (lf 112159649513604) (lf 954873077803057192) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925158) (lf 8634085149367948017748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 7969786166841337839658) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227927)) (node (node (lf 3825475607) (lf 1117019159478976556) (lf 3825475607) (lf 3825475607)) (node (lf 55530505183301) (lf 6272586616372495335436) (lf 55530505183301) (lf 55530505183301)) (lf 140202833862863) (lf 3260747)) (node (node (lf 2886000675) (lf 963880277192015930) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 7969714097152671875092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 127008828350631) (lf 3506553))) (node (node (node (lf 1335435) (lf 1008916274136809500) (lf 1335435) (lf 1335435)) (node (lf 16040583343) (lf 8633995070778330677320) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 7453313356075991760928) (lf 14295916739) (lf 14295916739)) (lf 17114783927)) (node (node (lf 3288473613) (lf 1053962166686400552) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 9372062999808240975958) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 7969885249331675054128) (lf 66526426865737) (lf 66526426865737)) (lf 3195173)) (node (node (lf 86871821664394) (lf 1008906378532094006) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311429) (lf 7010501415318493364236) (lf 125907840311429) (lf 125907840311429)) (lf 53332287299617) (lf 3490133)) (node (node (lf 10773348921001831055364) (lf 1117012562409111610) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921925) (lf 7231979442191768993812) (lf 44535388921925) (lf 44535388921925)) (lf 61030076604459) (lf 1116992772475125814))) (node (node (node (lf 1613957) (lf 1053965465221333020) (lf 1613957) (lf 1613957)) (node (lf 12416606373) (lf 8412697192288196706376) (lf 12416606373) (lf 12416606373)) (node (lf 117112149942421) (lf 7231916400593078714404) (lf 117112149942421) (lf 117112149942421)) (lf 140204310257855)) (node (node (lf 1812111379) (lf 109955995090988) (lf 1812111379) (lf 1812111379)) (node (lf 96114251522628260181950494) (lf 9150639029324633423974) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9150593986187843240136) (lf 8781587028970692018232) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3522861)) (node (node (lf 4228128799) (lf 9371864823832450269238) (lf 4228128799) (lf 4228128799)) (node (lf 963883583378350274) (lf 7305703363693911605260) (lf 963883583378350274) (lf 963883583378350274)) (lf 15369789603) (lf 3375461)) (node (node (lf 126455515504802) (lf 1053952271081603136) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449747535) (lf 6125057705276382412822) (lf 7449747535) (lf 7449747535)) (lf 13503516619794991923246) (lf 1117012563684425818))) (node (node (node (lf 106507) (lf 4295442472) (lf 106507) (lf 106507)) (node (lf 65425170161703) (lf 9150639012831959007304) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 7305739406784581795878) (lf 119311441748167) (lf 119311441748167)) (lf 3318163)) (node (node (lf 14295408773) (lf 963880277192015916) (lf 14295408773) (lf 14295408773)) (node (lf 11806208975238511067168) (lf 7969660049559096819724) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 122060489244826) (lf 3350935)) (node (node (lf 14966579351) (lf 8634112154473037873206) (lf 14966579351) (lf 14966579351)) (node (lf 13490512069) (lf 6051225691885624573972) (lf 13490512069) (lf 13490512069)) (lf 125909249589412) (lf 3285391)) (node (node (lf 95668988559498) (lf 1053958868151468096) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 7305766419586253045782) (lf 16040845519) (lf 16040845519)) (lf 1958065) (lf 4295327772)))) (node (node (node (node (lf 548871) (lf 139646432919580) (lf 548871) (lf 548871)) (node (lf 4228243495) (lf 1053967664244621376) (lf 4228243495) (lf 4228243495)) (node (lf 15101206729) (lf 6789140497428692369440) (lf 15101206729) (lf 15101206729)) (lf 8121147479)) (node (node (lf 1302673) (lf 1026930672914726952) (lf 1302673) (lf 1302673)) (node (lf 9076653868811560468630) (lf 9150621005030519259220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 7231979454286396899370) (lf 53332287348821) (lf 53332287348821)) (lf 3162395)) (node (node (lf 5973155873) (lf 900819985864540214) (lf 5973155873) (lf 5973155873)) (node (lf 97926090784102505085681668) (lf 7305604284502109274124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 140202699612319) (lf 3457357)) (node (node (lf 15235063971) (lf 1035937872303685690) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 7969732111551181389844) (lf 120410282221763) (lf 120410282221763)) (lf 9076870067985174806694) (lf 3359103))) (node (node (node (lf 1597603) (lf 1026932871938015260) (lf 1597603) (lf 1597603)) (node (lf 26941055115281) (lf 8265096218100487585864) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134419) (lf 7969849211738563002400) (lf 14430134419) (lf 14430134419)) (lf 9372063017957162926262)) (node (node (lf 5436219409) (lf 1117015860944044072) (lf 5436219409) (lf 5436219409)) (node (lf 1414164371814629418) (lf 9150621008329054142554) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510288969) (lf 8191327243009885143088) (lf 6510288969) (lf 6510288969)) (lf 3260711)) (node (node (lf 981871590588432522) (lf 1116992771199598646) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412634141899923931268) (lf 7010510422517748121612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 123709958062288) (lf 3424599)) (node (node (lf 1368103) (lf 1144039658134208570) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 7453367392674450538516) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 131407411962059) (lf 112159514787904))) (node (node (node (lf 11074183301) (lf 1117019159478976540) (lf 11074183301) (lf 11074183301)) (node (lf 12013838485) (lf 8412724213885960978504) (lf 12013838485) (lf 12013838485)) (node (lf 972894631594852500) (lf 7674674287159932289060) (lf 972894631594852500) (lf 972894631594852500)) (lf 140204243140798)) (node (node (lf 12013707411) (lf 112155286831148) (lf 12013707411) (lf 12013707411)) (node (lf 139650796011694) (lf 5682263784414951669772) (lf 139650796011694) (lf 139650796011694)) (node (lf 1117015867454570696) (lf 7674737351848366751806) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3359031)) (node (node (lf 6375596059) (lf 9371900852629469298742) (lf 6375596059) (lf 6375596059)) (node (lf 1035945575865442498) (lf 7453313345080875483148) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 15772442819) (lf 3506533)) (node (node (lf 26940786663461) (lf 963882476215304256) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 7969732112650693017622) (lf 6375989319) (lf 6375989319)) (lf 16040943823) (lf 2953117724))) (node (node (node (lf 1155211) (lf 109955995140136) (lf 1155211) (lf 1155211)) (node (lf 101717107957927) (lf 8265105227498765598796) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 8191183122324250886182) (lf 135804250415303) (lf 135804250415303)) (lf 3178765)) (node (node (lf 5838725143) (lf 1035937872303685676) (lf 5838725143) (lf 5838725143)) (node (lf 5033746499) (lf 5903633720499123699724) (lf 5033746499) (lf 5033746499)) (lf 1826911) (lf 3227973)) (node (node (lf 6509830173) (lf 109955995140154) (lf 6509830173) (lf 6509830173)) (node (lf 1646791) (lf 7010456383720266088468) (lf 1646791) (lf 1646791)) (lf 13208400242012121219110) (lf 3359091)) (node (node (lf 26941055131685) (lf 1035945568885194816) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 7674728322658879438870) (lf 53331750363153) (lf 53331750363153)) (lf 974931) (lf 123151745122332)))) (node (node (node (node (lf 286739) (lf 123151745286172) (lf 286739) (lf 286739)) (node (lf 11879702695) (lf 1117019159478976576) (lf 11879702695) (lf 11879702695)) (node (lf 8265082710607389065360) (lf 6272640670563140157472) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7986798679)) (node (node (lf 1433739) (lf 954875276826345512) (lf 1433739) (lf 1433739)) (node (lf 66524816023607) (lf 9150566962934502342742) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332287348809) (lf 7453313364872084783152) (lf 53332287348809) (lf 53332287348809)) (lf 3326235)) (node (node (lf 1269787) (lf 1026920777309962294) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 6272613637970259607564) (lf 125907840311491) (lf 125907840311491)) (lf 9371954918371161129118) (lf 3211601)) (node (node (lf 12013887651) (lf 1117004865827602490) (lf 12013887651) (lf 12013887651)) (node (lf 129207314800843) (lf 7969741118750436147220) (lf 129207314800843) (lf 129207314800843)) (lf 2040039) (lf 136348770959388))) (node (node (node (lf 2483134469) (lf 1026937269984591900) (lf 2483134469) (lf 2483134469)) (node (lf 11879694480) (lf 9150539933640156676168) (lf 11879694480) (lf 11879694480)) (node (lf 1744981) (lf 7969930276531855818784) (lf 1744981) (lf 1744981)) (lf 136905708208312)) (node (node (lf 14026940557) (lf 1117021358502264872) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 9150612004428334268512) (lf 1564735) (lf 1564735)) (node (lf 119311441764553) (lf 7674701319752812838968) (lf 119311441764553) (lf 119311441764553)) (lf 3457321)) (node (node (lf 18143888187405) (lf 8265042165009354391606) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 6789167508031340363788) (lf 1630279) (lf 1630279)) (lf 123709555343520) (lf 3440987)) (node (node (lf 56628540203047) (lf 1144050653250650170) (lf 56628540203047) (lf 56628540203047)) (node (lf 936861435992506508) (lf 6051225692985136201750) (lf 936861435992506508) (lf 936861435992506508)) (lf 130857656139978) (lf 136348770959424))) (node (node (node (lf 319495) (lf 109955994976296) (lf 319495) (lf 319495)) (node (lf 1351829) (lf 9371954905720602493000) (lf 1351829) (lf 1351829)) (node (lf 52232775721031) (lf 7674701308757696561188) (lf 52232775721031) (lf 52232775721031)) (lf 1040481)) (node (node (lf 14161207443) (lf 123151745286188) (lf 14161207443) (lf 14161207443)) (node (lf 1144019320927797406) (lf 6272559594774731063308) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 50033349713947) (lf 3359035)) (node (node (lf 10805829787) (lf 8634058111277509328950) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852103) (lf 7305766414088694906892) (lf 48933703852103) (lf 48933703852103)) (lf 195719848542276) (lf 3424615)) (node (node (lf 1333096278779019300) (lf 1053954470104891456) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14027448519) (lf 7969759134248457289750) (lf 14027448519) (lf 14027448519)) (lf 17114718383) (lf 109955994943516))) (node (node (node (lf 1155085) (lf 119852807749672) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 9150621000632472748108) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 7674701309857208188966) (lf 122609976631447) (lf 122609976631447)) (lf 3293453)) (node (node (lf 118209782210711) (lf 1008922871206674476) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 7231799293808627335180) (lf 15235326147) (lf 15235326147)) (lf 105785658228184424664121374) (lf 3227975)) (node (node (lf 87046201075363972919820304) (lf 123151745286202) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646789) (lf 7969687075554907602964) (lf 1646789) (lf 1646789)) (lf 15504007335) (lf 3506547)) (node (node (lf 1351106279510458404) (lf 1008926169741606976) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644407632502259728) (lf 6272613645666841002010) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 679987) (lf 136347495268380)))) (node (node (node (node (lf 1204357) (lf 136347495432220) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 1144050653250650176) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 7305703374689027883040) (lf 6107619411) (lf 6107619411)) (lf 16712130775)) (node (node (lf 1695919) (lf 1026937269984591912) (lf 1695919) (lf 1695919)) (node (lf 4362543145) (lf 9150611998930776129622) (lf 4362543145) (lf 4362543145)) (node (lf 8120901719) (lf 7305766433879904206896) (lf 8120901719) (lf 8120901719)) (lf 3473693)) (node (node (lf 50031738740763) (lf 900819985864589366) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377215173) (lf 7305631306099873546252) (lf 125908377215173) (lf 125908377215173)) (lf 53332690018385) (lf 3375445)) (node (node (lf 24741763391523) (lf 1144030862041055290) (lf 24741763391523) (lf 24741763391523)) (node (lf 8634058124478226456714) (lf 7969786154746709934100) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16711983305) (lf 9328656428))) (node (node (node (lf 4630814725) (lf 1117010363385823260) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 8412679177889687191624) (lf 1466531) (lf 1466531)) (node (lf 1531270608053633044) (lf 7231889378995314442276) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 69826438225983)) (node (node (lf 11879587985) (lf 900819985864507436) (lf 11879587985) (lf 11879587985)) (node (lf 69823216705591) (lf 9372063005305799114848) (lf 69823216705591) (lf 69823216705591)) (node (lf 136903762043081) (lf 7969885253729721565240) (lf 136903762043081) (lf 136903762043081)) (lf 3309867)) (node (node (lf 1279039888305586188) (lf 9150485880549023481910) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98531217785703672605851654) (lf 7453250294686092181516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7181492323) (lf 3277151)) (node (node (lf 88859811120685952352403462) (lf 981894675969933376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 6125039690877872898070) (lf 1695823) (lf 1695823)) (lf 1957999) (lf 1008916274136809479))) (node (node (node (lf 13422952580) (lf 900819985864507432) (lf 13422952580) (lf 13422952580)) (node (lf 34638441930775) (lf 9371972920119112007752) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151174) (lf 6789194543922755797030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 794689)) (node (node (lf 1220629) (lf 136347495432236) (lf 1220629) (lf 1220629)) (node (lf 4362592289) (lf 7231790286609372577804) (lf 4362592289) (lf 4362592289)) (lf 122610245066955) (lf 3506491)) (node (node (lf 10671579287) (lf 9371954895824997842998) (lf 10671579287) (lf 10671579287)) (node (lf 1477229061658452038) (lf 7305793435686459179020) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 15369789637) (lf 3391851)) (node (node (lf 58827831877675) (lf 981901273039798336) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 8781442895090918227990) (lf 14966972619) (lf 14966972619)) (lf 140203773485231) (lf 128649974317084))) (node (node (node (lf 81000834017446539126980612) (lf 128649974513704) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015642742935) (lf 9150548947436481200212) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 7969930279830390702118) (lf 135804653068439) (lf 135804653068439)) (lf 3244303)) (node (node (lf 117659959279767) (lf 1117012562409111596) (lf 117659959279767) (lf 117659959279767)) (node (lf 14161633475) (lf 7969669056758351577100) (lf 14161633475) (lf 14161633475)) (lf 123710025195727) (lf 3490121)) (node (node (lf 123156108132496) (lf 136347495432250) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663051) (lf 7010483405318030360596) (lf 1663051) (lf 1663051)) (lf 16577781959) (lf 3408249)) (node (node (lf 1433647) (lf 1117012562409111616) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 7305631313796454940698) (lf 14027448521) (lf 14027448521)) (lf 2023603) (lf 918834384642424860))))) (node (node (node (node (node (lf 155653) (lf 1144014369366392860) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 1117015860944044096) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 7969786158045244817434) (lf 15101206733) (lf 15101206733)) (lf 2023543)) (node (node (lf 647185) (lf 963880277192015912) (lf 647185) (lf 647185)) (node (lf 9076653869361651925142) (lf 9150593983432754987092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 7453313361573549899818) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079)) (node (node (lf 5972959255) (lf 1117021358502264876) (lf 5972959255) (lf 5972959255)) (node (lf 55531042054213) (lf 6789095450437302304780) (lf 55531042054213) (lf 55531042054213)) (lf 140202833862815) (lf 3342667)) (node (node (lf 11208532131) (lf 981894675969933370) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 6272631656766815633428) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 135805726941383) (lf 3187075))) (node (node (node (lf 1597579) (lf 1026930672914726940) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 9150503904843137646664) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7674674284960909033504) (lf 14295916691) (lf 14295916691)) (lf 16577781975)) (node (node (lf 5435957261) (lf 1117012562409111592) (lf 5435957261) (lf 5435957261)) (node (lf 16644513974) (lf 9150593986731289870426) (lf 16644513974) (lf 16644513974)) (node (lf 5973385289) (lf 8781541988576371720240) (lf 5973385289) (lf 5973385289)) (lf 3162407)) (node (node (lf 981871590588432522) (lf 1026920777310011446) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 7674584201973245181964) (lf 125908377182341) (lf 125908377182341)) (lf 123710025179345) (lf 3539285)) (node (node (lf 15369281699) (lf 1117015860944044090) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 7305766418486741418004) (lf 44535388921869) (lf 44535388921869)) (lf 1630363545429098570) (lf 9328656442))) (node (node (node (lf 10000375941) (lf 1117015860944044060) (lf 10000375941) (lf 10000375941)) (node (lf 12416606357) (lf 8486484168583169130568) (lf 12416606357) (lf 12416606357)) (node (lf 119311307415701) (lf 7674638258362913259556) (lf 119311307415701) (lf 119311307415701)) (lf 140203773386943)) (node (node (lf 1812127763) (lf 136347495383084) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833775) (lf 9372063008604333998182) (lf 140200551833775) (lf 140200551833775)) (node (lf 1008925627905638600) (lf 7305793463174249873470) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3178801)) (node (node (lf 6375612447) (lf 8265096208204882935862) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177416278210) (lf 7969786150348663422988) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 15772475619) (lf 3391845)) (node (node (lf 126456052375714) (lf 1117002666804314176) (lf 126456052375714) (lf 126456052375714)) (node (lf 5302214727) (lf 6493992586751244533782) (lf 5302214727) (lf 5302214727)) (lf 110621361574202983892762670) (lf 1117015862219309152))) (node (node (node (lf 221195) (lf 109955995090984) (lf 221195) (lf 221195)) (node (lf 93696104730989123407855654) (lf 9372062992111659581512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 7453313359374526644262) (lf 119311441748119) (lf 119311441748119)) (lf 3514795)) (node (node (lf 116558232961156) (lf 981894675969933356) (lf 116558232961156) (lf 116558232961156)) (node (lf 1597507) (lf 8191020978444014092300) (lf 1597507) (lf 1597507)) (lf 122060489179290) (lf 3522881)) (node (node (lf 14966841503) (lf 9371981917422762115126) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 6125012668180596998164) (lf 13490512069) (lf 13490512069)) (lf 1892455) (lf 3309935)) (node (node (lf 1053937981793255562) (lf 1117009263874179136) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1712209) (lf 7674701301061115166742) (lf 1712209) (lf 1712209)) (lf 1712305) (lf 109955994976284)))) (node (node (node (node (lf 155659) (lf 109955995140124) (lf 155659) (lf 155659)) (node (lf 7449468967) (lf 1117018059967332416) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 7305649331493499338784) (lf 123709085524113) (lf 123709085524113)) (lf 8121147447)) (node (node (lf 1433745) (lf 1035937872303685672) (lf 1433745) (lf 1433745)) (node (lf 1515577) (lf 9150639019429028773972) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 7453340383171314171946) (lf 48934106603593) (lf 48934106603593)) (lf 3195163)) (node (node (lf 1261056277933637652) (lf 954863182198292534) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 97926681079912863791333380) (lf 7674539165976971395084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 140202699579599) (lf 3490125)) (node (node (lf 11476983971) (lf 1053952271081603130) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 6494001592850987663380) (lf 129206375243971) (lf 129206375243971)) (lf 1892581) (lf 3383707))) (node (node (node (lf 873787397950750852) (lf 1117004865827602460) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 91880723694654925561987088) (lf 8412670170690432434248) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569923) (lf 7969876233336327274528) (lf 14698569923) (lf 14698569923)) (lf 2039929)) (node (node (lf 1187981) (lf 1144037459110920232) (lf 1187981) (lf 1187981)) (node (lf 1414164371814629402) (lf 9371981937213971415130) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120967257) (lf 8781623053369664536624) (lf 8120967257) (lf 8120967257)) (lf 3309863)) (node (node (lf 18143888236565) (lf 1144014369366474806) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 7231871351402665394188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 123709958062240) (lf 3490135)) (node (node (lf 56627600613411) (lf 1117019159478976570) (lf 56627600613411) (lf 56627600613411)) (node (lf 1495237412451287052) (lf 7674728321559367811092) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 131407411962027) (lf 119856096297024))) (node (node (node (lf 13221666949) (lf 1117021358502264860) (lf 13221666949) (lf 13221666949)) (node (lf 1515685) (lf 8486511190180933402696) (lf 1515685) (lf 1515685)) (node (lf 117112082825364) (lf 7969822192339821985828) (lf 117112082825364) (lf 117112082825364)) (lf 140203706269886)) (node (node (lf 14161191059) (lf 116553870213164) (lf 14161191059) (lf 14161191059)) (node (lf 139650796011678) (lf 5903624713299868942348) (lf 139650796011678) (lf 139650796011678)) (node (lf 1117015867454554312) (lf 7969885257028256448574) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408183)) (node (node (lf 4228112407) (lf 8634040096878999814198) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 7674674273965792755724) (lf 1646665) (lf 1646665)) (lf 15772442787) (lf 3539301)) (node (node (lf 31339370061863) (lf 981896874993221696) (lf 31339370061863) (lf 31339370061863)) (node (lf 7449731143) (lf 6789149499130388987926) (lf 7449731143) (lf 7449731143)) (lf 16040943791) (lf 100059182333980))) (node (node (node (lf 1269899) (lf 112155286831144) (lf 1269899) (lf 1269899)) (node (lf 101717107957911) (lf 9150566957436944203852) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 8781478932684030279718) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 5838921751) (lf 1117002666804314156) (lf 5838921751) (lf 5838921751)) (node (lf 13356277955) (lf 6051207673089068548108) (lf 13356277955) (lf 13356277955)) (lf 53332690034775) (lf 3342661)) (node (node (lf 53328528777233) (lf 112155286831162) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027399365) (lf 7231817312605183361044) (lf 14027399365) (lf 14027399365)) (lf 13208400238163494748198) (lf 3391859)) (node (node (lf 26941055131661) (lf 1053959967663112256) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 7674755344256643710998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974899) (lf 125351036813340)))) (node (node (node (node (lf 548899) (lf 125351036977180) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 1144040757645852736) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 6789149504627947126816) (lf 1728595) (lf 1728595)) (lf 7986798647)) (node (node (lf 1695883) (lf 1026932871938015272) (lf 1695883) (lf 1695883)) (node (lf 3825655849) (lf 8412724221582542372950) (lf 3825655849) (lf 3825655849)) (node (lf 6510288983) (lf 7674674293757002055728) (lf 6510288983) (lf 6510288983)) (lf 3375389)) (node (node (lf 32437673631771) (lf 1035927976698921014) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377182403) (lf 6789122472035066576908) (lf 125908377182403) (lf 125908377182403)) (lf 9371954918370892693662) (lf 3244369)) (node (node (lf 15235113123) (lf 1144026463994478650) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 6494019607249497178132) (lf 129207314768067) (lf 129207314768067)) (lf 1892553) (lf 9328656424))) (node (node (node (lf 4630618117) (lf 1035944469373550620) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 9371900862525073948744) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 6789149506826970382372) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 1319057) (lf 1144050653250650152) (lf 1319057) (lf 1319057)) (node (lf 35738356244535) (lf 8634112177562782056544) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762043093) (lf 7969849224932702535736) (lf 136903762043093) (lf 136903762043093)) (lf 3522857)) (node (node (lf 1279039888305635348) (lf 8412616117599299239990) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56629748359235) (lf 7010528436916257636364) (lf 56629748359235) (lf 56629748359235)) (lf 1859683) (lf 3473755)) (node (node (lf 88858040197222780681601030) (lf 918844280247222336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114362968260748) (lf 6125012669280108625942) (lf 114362968260748) (lf 114362968260748)) (lf 130857656139946) (lf 139646432968715))) (node (node (node (lf 581639) (lf 136347495268392) (lf 581639) (lf 581639)) (node (lf 101167016476820) (lf 8486529204579442917448) (lf 101167016476820) (lf 101167016476820)) (node (lf 52232775720983) (lf 7969849213937586257956) (lf 52232775720983) (lf 52232775720983)) (lf 1040449)) (node (node (lf 12013756563) (lf 125351036977196) (lf 12013756563) (lf 12013756563)) (node (lf 35738356228145) (lf 6493920523659648335884) (lf 35738356228145) (lf 35738356228145)) (lf 1558297154224275530) (lf 3391803)) (node (node (lf 10805829783) (lf 9150566945342316298294) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852101) (lf 7674701295563557027852) (lf 48933703852101) (lf 48933703852101)) (lf 195719848542244) (lf 3457383)) (node (node (lf 1333096279248805926) (lf 1117004865827602496) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 14966989007) (lf 6789194535126662774806) (lf 14966989007) (lf 14966989007)) (lf 140203773485287) (lf 112155286634524))) (node (node (node (lf 42334217805837) (lf 123151745286184) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 9150639015030982262860) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 7969849215037097885734) (lf 118211661586583) (lf 118211661586583)) (lf 3326221)) (node (node (lf 100066162565266) (lf 1117009263874179116) (lf 100066162565266) (lf 100066162565266)) (node (lf 13624729795) (lf 7305586270103599759372) (lf 13624729795) (lf 13624729795)) (lf 105785658228184424395685918) (lf 3293511)) (node (node (lf 10805821584) (lf 125351036977210) (lf 10805821584) (lf 10805821584)) (node (lf 14564335817) (lf 6051252713483388846100) (lf 14564335817) (lf 14564335817)) (lf 16577847527) (lf 3539315)) (node (node (lf 1351106279510458380) (lf 1026940568519524416) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912858317001) (lf 6789122479731647971354) (lf 114912858317001) (lf 114912858317001)) (lf 1666396739890462770) (lf 100059450884124)))) (node (node (node (node (lf 1335429) (lf 139646432968732) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 8265060189303468556360) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 7969786161343779700768) (lf 5839151171) (lf 5839151171)) (lf 16712130743)) (node (node (lf 927837191354318986) (lf 1117009263874179112) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 66524816023593) (lf 9150621006130030886998) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332287332425) (lf 7674701315354766327856) (lf 53332287332425) (lf 53332287332425)) (lf 3490077)) (node (node (lf 85231410240267290920763402) (lf 918834384642506806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853765) (lf 7674566187574735667212) (lf 117111478853765) (lf 117111478853765)) (lf 6510338129) (lf 3391829)) (node (node (lf 24741763391493) (lf 1008923970718318650) (lf 24741763391493) (lf 24741763391493)) (node (lf 8634058123378647646346) (lf 7010591491709087449108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2040009) (lf 136348770959404))) (node (node (node (lf 1155205) (lf 1117012562409111580) (lf 1155205) (lf 1155205)) (node (lf 1466515) (lf 8634040106774604464200) (lf 1466515) (lf 1466515)) (node (lf 1531272257522401300) (lf 7674611236765148987428) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 14093884494345342271550)) (node (node (lf 14027071633) (lf 1116992771199516716) (lf 14027071633) (lf 14027071633)) (node (lf 96111964126363120197550110) (lf 9150621013826612281444) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622493385) (lf 7674755362948341383224) (lf 123709622493385) (lf 123709622493385)) (lf 3391789)) (node (node (lf 1302559) (lf 9371846809433940754486) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 7969759128750899150860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15504023779) (lf 3318163)) (node (node (lf 127005875298467) (lf 1008916274136809536) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 6493974572352735019030) (lf 5436465227) (lf 5436465227)) (lf 69826438324327) (lf 1026930675532202056))) (node (node (node (lf 1638532) (lf 1026920777309929512) (lf 1638532) (lf 1638532)) (node (lf 31339772698647) (lf 8634112164368642523208) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 7453277330577507614758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3187075)) (node (node (lf 5704425491) (lf 139646432968748) (lf 5704425491) (lf 5704425491)) (node (lf 35737953509409) (lf 7305577262904345001996) (lf 35737953509409) (lf 35737953509409)) (lf 122610245066907) (lf 3522875)) (node (node (lf 12819095707) (lf 8634103147273783115830) (lf 12819095707) (lf 12819095707)) (node (lf 1477229061658452036) (lf 7674737324360576057356) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 15369789605) (lf 3441003)) (node (node (lf 90067113590792198824411146) (lf 1008922871206674496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 7010591492808599076886) (lf 16040714443) (lf 16040714443)) (lf 140203773452463) (lf 136347495235612))) (node (node (node (lf 81000834017453136398098442) (lf 136347495432232) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 135802505322647) (lf 9150566961834990714964) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 7010555475006696325162) (lf 135804116066455) (lf 135804116066455)) (lf 3260687)) (node (node (lf 963870386419851410) (lf 1144034160575987756) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 15235375299) (lf 5903651734897633214476) (lf 15235375299) (lf 15235375299)) (lf 140202833862875) (lf 3162443)) (node (node (lf 15033704592) (lf 139646432968762) (lf 15033704592) (lf 15033704592)) (node (lf 58829979623499) (lf 7231844334202947633172) (lf 58829979623499) (lf 58829979623499)) (lf 15503777959) (lf 3424633)) (node (node (lf 3288719403) (lf 1144034160575987776) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 7674566195271317061658) (lf 15101206735) (lf 15101206735)) (lf 1859795) (lf 954863182198259740))))) (node (node (node (node (node (lf 286725) (lf 4295442460) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 1144037459110920256) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556881) (lf 7674674281662374150170) (lf 123709085556881) (lf 123709085556881)) (lf 8523817079)) (node (node (lf 81605370723245044590002182) (lf 981894675969933352) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 9371954912317672259668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 7674674290458467172394) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490073)) (node (node (lf 3825475605) (lf 1144050653250650156) (lf 3825475605) (lf 3825475605)) (node (lf 55530236715013) (lf 7010456379322219577356) (lf 55530236715013) (lf 55530236715013)) (lf 140202699612375) (lf 3375437)) (node (node (lf 11476967587) (lf 1008916274136809530) (lf 11476967587) (lf 11476967587)) (node (lf 113813212455107) (lf 6493992585651732906004) (lf 113813212455107) (lf 113813212455107)) (lf 135805726941351) (lf 3219847))) (node (node (node (lf 1335443) (lf 1035937872303685660) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 7896161336625625464904) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698602707) (lf 7969822190140798730272) (lf 14698602707) (lf 14698602707)) (lf 16577781943)) (node (node (lf 3288604689) (lf 1144034160575987752) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 9150612001129799385178) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901717) (lf 7969903263730184568880) (lf 8120901717) (lf 8120901717)) (lf 3211559)) (node (node (lf 119857371897994) (lf 1035927976698970166) (lf 119857371897994) (lf 119857371897994)) (node (lf 8412670172896167502018) (lf 7969732107153134878732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 123710025179297) (lf 3359063)) (node (node (lf 15369281669) (lf 1144037459110920250) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 7674701299961603538964) (lf 42336231399437) (lf 42336231399437)) (lf 1630363545429098538) (lf 128652189450298))) (node (node (node (lf 11074117765) (lf 1144037459110920220) (lf 11074117765) (lf 11074117765)) (node (lf 1466533) (lf 8634058121173113978952) (lf 1466533) (lf 1466533)) (node (lf 118761551708356) (lf 7969786163542802956324) (lf 118761551708356) (lf 118761551708356)) (lf 140204243271902)) (node (node (lf 10134659219) (lf 139646432919596) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 9372063010803357253738) (lf 140200551833759) (lf 140200551833759)) (node (lf 1117015867454570708) (lf 7674728344649111994430) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3211569)) (node (node (lf 2080595991) (lf 8634031089679745056822) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575462789314) (lf 7010591487311040937996) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15504007363) (lf 3424613)) (node (node (lf 126456052433063) (lf 1144024264971190336) (lf 126456052433063) (lf 126456052433063)) (node (lf 6375989323) (lf 6789140491931134230550) (lf 6375989323) (lf 6375989323)) (lf 16040943847) (lf 1117021359777448042))) (node (node (node (lf 352267) (lf 136347495383080) (lf 352267) (lf 352267)) (node (lf 93696104730989123407855638) (lf 9150539935839179931724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 7674674288259443916838) (lf 122610110881991) (lf 122610110881991)) (lf 3547567)) (node (node (lf 1237015) (lf 1008916274136809516) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 8781316788803793485836) (lf 4765294659) (lf 4765294659)) (lf 120410617757850) (lf 3547567)) (node (node (lf 1318945) (lf 9150639002936354357302) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 6272586620770541846548) (lf 14027399367) (lf 14027399367)) (lf 61029808136231) (lf 3342703)) (node (node (lf 128654538793098) (lf 1144030862041055296) (lf 128654538793098) (lf 128654538793098)) (node (lf 53331750412361) (lf 7969849206241004863510) (lf 53331750412361) (lf 53331750412361)) (lf 15973613744) (lf 112155286667292)))) (node (node (node (node (lf 286731) (lf 117653516058652) (lf 286731) (lf 286731)) (node (lf 7449600047) (lf 1144039658134208576) (lf 7449600047) (lf 7449600047)) (node (lf 14027399313) (lf 7969732118148251156512) (lf 14027399313) (lf 14027399313)) (lf 8523800679)) (node (node (lf 1695889) (lf 1117002666804314152) (lf 1695889) (lf 1695889)) (node (lf 35737953558569) (lf 9372062998708729348180) (lf 35737953558569) (lf 35737953558569)) (node (lf 66526426882133) (lf 7969903260431649685546) (lf 66526426882133) (lf 66526426882133)) (lf 3277083)) (node (node (lf 1261056277933719574) (lf 963870381587251254) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 117111478853827) (lf 7969687071156861091852) (lf 117111478853827) (lf 117111478853827)) (lf 140202699579551) (lf 3539277)) (node (node (lf 12013854883) (lf 1117002666804314170) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 6789149498030877360148) (lf 129207314784459) (lf 129207314784459)) (lf 16711999717) (lf 9328656412))) (node (node (node (lf 1089541) (lf 963886874261880860) (lf 1089541) (lf 1089541)) (node (lf 11215841098488869093392) (lf 8486457146985404858440) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569875) (lf 7969885240535582031904) (lf 14698569875) (lf 14698569875)) (lf 1693419988264353848)) (node (node (lf 10805715085) (lf 1117018059967332392) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814563866) (lf 9150639022727563657306) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120901705) (lf 7231979461982978293816) (lf 8120901705) (lf 8120901705)) (lf 3326247)) (node (node (lf 18143888236557) (lf 7527172402059630149686) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 7305658327697637818380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 123709957996704) (lf 3359067)) (node (node (lf 56628003282983) (lf 1144040757645852730) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082885) (lf 7674755343157132083220) (lf 114912724082885) (lf 114912724082885)) (lf 131407411765419) (lf 123154631229504))) (node (node (node (lf 13221798021) (lf 1144050653250650140) (lf 13221798021) (lf 13221798021)) (node (lf 1515669) (lf 8634085142770878251080) (lf 1515669) (lf 1515669)) (node (lf 118761551593620) (lf 7231979450987862016036) (lf 118761551593620) (lf 118761551593620)) (lf 1148553160883421374)) (node (node (lf 10403111059) (lf 117653516058668) (lf 10403111059) (lf 10403111059)) (node (lf 139650795946142) (lf 6051198665889813790732) (lf 139650795946142) (lf 139650795946142)) (node (lf 1794139) (lf 7969930293024530235454) (lf 1794139) (lf 1794139)) (lf 3424567)) (node (node (lf 6375596055) (lf 9150548930943806783542) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 7969822179145682452492) (lf 44535120453701) (lf 44535120453701)) (lf 8634112179769926238370) (lf 3359079)) (node (node (lf 31339370061861) (lf 1008918473160097856) (lf 31339370061861) (lf 31339370061861)) (node (lf 7449862223) (lf 7010510428015306260502) (lf 7449862223) (lf 7449862223)) (lf 17114718439) (lf 3892641820))) (node (node (node (lf 1400971) (lf 116553870213160) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 9150593979034708475980) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 7231979452087373643814) (lf 135804250415255) (lf 135804250415255)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 1144024264971190316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13624713411) (lf 6272568601973985820684) (lf 13624713411) (lf 13624713411)) (lf 69825364451415) (lf 3162439)) (node (node (lf 53330676293661) (lf 116553870213178) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270277) (lf 7305604288900155785236) (lf 14564270277) (lf 14564270277)) (lf 16040911075) (lf 3424627)) (node (node (lf 24741897609229) (lf 1117010363385823296) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 6051252716781923729434) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 811091) (lf 126450682658844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682822684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040468655) (lf 1117021358502264896) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 7969741125347505913888) (lf 5839167571) (lf 5839167571)) (lf 7986667575)) (node (node (lf 1433759) (lf 1117004865827602472) (lf 1433759) (lf 1433759)) (node (lf 66524279136297) (lf 8634085150467459645526) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426882121) (lf 7969822198936891752496) (lf 66526426882121) (lf 66526426882121)) (lf 3391773)) (node (node (lf 32437539397651) (lf 1053942375476838454) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747322053) (lf 7010483400919983849484) (lf 117111747322053) (lf 117111747322053)) (lf 9371950412022486253726) (lf 3260753)) (node (node (lf 8338730055520019054755) (lf 1008922871206674490) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 7231889370199221420052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2040037) (lf 109955994943499))) (node (node (node (lf 2483200005) (lf 1117009263874179100) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 8043744296414825070664) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 7010510435711887654948) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8523800639)) (node (node (lf 1450129) (lf 100059450884140) (lf 1450129) (lf 1450129)) (node (lf 69823350956091) (lf 9150621011627589025888) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709622509769) (lf 7453367412465659838520) (lf 123709622509769) (lf 123709622509769)) (lf 3195179)) (node (node (lf 1279039888305635340) (lf 8486403093894271664182) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687899719) (lf 7231889365801174908940) (lf 56630687899719) (lf 56630687899719)) (lf 6913040483) (lf 3490139)) (node (node (lf 88859811084653856798556166) (lf 954873077803057216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713499443340) (lf 7969687076654419230742) (lf 112713499443340) (lf 112713499443340)) (lf 130857655943338) (lf 139647305891904))) (node (node (node (lf 1179780) (lf 100059450884136) (lf 1179780) (lf 1179780)) (node (lf 1499191) (lf 8634103157169387765832) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 6789167522324991524902) (lf 48934106488855) (lf 48934106488855)) (lf 991329)) (node (node (lf 14161240211) (lf 126450682822700) (lf 14161240211) (lf 14161240211)) (node (lf 35738356228129) (lf 6789068428839538032652) (lf 35738356228129) (lf 35738356228129)) (lf 1558297154224275482) (lf 3440955)) (node (node (lf 12819112095) (lf 9371927874227233570870) (lf 12819112095) (lf 12819112095)) (node (lf 12101460473106039095364) (lf 7969849200743446724620) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1603336999258325028) (lf 3506535)) (node (node (lf 1333096279248805924) (lf 1144026463994478656) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 16040730831) (lf 7010555464011580047382) (lf 16040730831) (lf 16040730831)) (lf 131407411994831) (lf 119852807553052))) (node (node (node (lf 80999653353768227677749252) (lf 125351036977192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642841255) (lf 9372062994310682837068) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 7969876236634862157862) (lf 135804653068487) (lf 135804653068487)) (lf 3162383)) (node (node (lf 117658348609682) (lf 1008923970718318636) (lf 117658348609682) (lf 117658348609682)) (node (lf 14161600707) (lf 7453160222693544607756) (lf 14161600707) (lf 14161600707)) (lf 105785658223678075989245982) (lf 3342663)) (node (node (lf 123156108132496) (lf 126450682822714) (lf 123156108132496) (lf 123156108132496)) (node (lf 1712329) (lf 6272613642368306118676) (lf 1712329) (lf 1712329)) (lf 16040911047) (lf 3252619)) (node (node (lf 1351104630041640972) (lf 1035947767908483136) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573325) (lf 7010483408616565243930) (lf 123709085573325) (lf 123709085573325)) (lf 2023651) (lf 100059853537308)))) (node (node (node (node (lf 1597573) (lf 954873077803057180) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 8412634141893413404744) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 8191147090228696973344) (lf 14430150867) (lf 14430150867)) (lf 17114783975)) (node (node (lf 1187857) (lf 1008923970718318632) (lf 1187857) (lf 1187857)) (node (lf 8120705081) (lf 9371981935014948159574) (lf 8120705081) (lf 8120705081)) (node (lf 66526963769429) (lf 7969849220534656024624) (lf 66526963769429) (lf 66526963769429)) (lf 3522845)) (node (node (lf 85232590831888008332066826) (lf 954863182198341686) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377247941) (lf 7969714092754625363980) (lf 125908377247941) (lf 125908377247941)) (lf 53332689952801) (lf 3424597)) (node (node (lf 55528357437477) (lf 1117010363385823290) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 7674674278363839266836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136354878750920) (lf 100064886784054))) (node (node (node (lf 1220741) (lf 1026943867054456860) (lf 1220741) (lf 1220741)) (node (lf 12282388643) (lf 9150548940839411433544) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530437) (lf 7969759141945038684196) (lf 119311307530437) (lf 119311307530437)) (lf 140204310388959)) (node (node (lf 14027202705) (lf 1144014369366392876) (lf 14027202705) (lf 14027202705)) (node (lf 96114251527134608856825886) (lf 9150639028225121796196) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 136904298930389) (lf 7969930289725995352120) (lf 136904298930389) (lf 136904298930389)) (lf 3440941)) (node (node (lf 2214846491) (lf 8633995060882726027318) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 6789194529629104635916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15772459235) (lf 3342687)) (node (node (lf 127005875364007) (lf 1026930672914726976) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 6789122477532624715798) (lf 5436465223) (lf 5436465223)) (lf 61030076833871) (lf 1117004867103031372))) (node (node (node (lf 1638544) (lf 1116992771199516712) (lf 1638544) (lf 1638544)) (node (lf 34638307680295) (lf 9150620998433449492552) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215052822) (lf 7010591501604692099110) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3195139)) (node (node (lf 5704491029) (lf 918844280247222316) (lf 5704491029) (lf 5704491029)) (node (lf 4362543153) (lf 7453151215494289850380) (lf 4362543153) (lf 4362543153)) (lf 122610245001371) (lf 3277119)) (node (node (lf 14966579355) (lf 9150611981338590085174) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614661) (lf 5682272796012252938260) (lf 114912455614661) (lf 114912455614661)) (lf 125909316706469) (lf 3457387)) (node (node (lf 90068884478223274941366282) (lf 1026937269984591936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 7674674279463350894614) (lf 14966972615) (lf 14966972615)) (lf 9372022478413690945710) (lf 100059182366748))) (node (node (node (lf 79174300680324) (lf 139646432968744) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968320663) (lf 8412724220483030745172) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 7231916403891613597738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293455)) (node (node (lf 2214780949) (lf 1117015860944044076) (lf 2214780949) (lf 2214780949)) (node (lf 1613893) (lf 6051225687487578062860) (lf 1613893) (lf 1613893)) (lf 123710025195679) (lf 3195211)) (node (node (lf 2617548835) (lf 918844280247222330) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 7305631310497920057364) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407143526599) (lf 3449251)) (node (node (lf 3288719399) (lf 1026943867054456896) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 7969714100451206758426) (lf 123709085556937) (lf 123709085556937)) (lf 1859763) (lf 1008906378532012060))))) (node (node (node (node (node (lf 548869) (lf 136347495383068) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 1035953265466703936) (lf 7449468971) (lf 7449468971)) (node (lf 14027432081) (lf 7969822186842263846938) (lf 14027432081) (lf 14027432081)) (lf 8121147495)) (node (node (lf 1187979) (lf 1008916274136809512) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 9150611997831264501844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 8191183124523274141738) (lf 1777753) (lf 1777753)) (lf 3522841)) (node (node (lf 5972959253) (lf 100059853570102) (lf 5972959253) (lf 5972959253)) (node (lf 55531042086981) (lf 7231817308207136849932) (lf 55531042086981) (lf 55531042086981)) (lf 140202699612367) (lf 3391821)) (node (node (lf 12013838499) (lf 1026930672914726970) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 7010501419716539875348) (lf 129206509478091) (lf 129206509478091)) (lf 135805189808295) (lf 3416479))) (node (node (node (lf 1597587) (lf 1117002666804314140) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 8043735289215570313288) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134467) (lf 7231979448788838760480) (lf 14430134467) (lf 14430134467)) (lf 16577650871)) (node (node (lf 5436088337) (lf 1035951066443415592) (lf 5436088337) (lf 5436088337)) (node (lf 32439015923739) (lf 9371972930014716657754) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 7969930285327948841008) (lf 66526963769417) (lf 66526963769417)) (lf 3227943)) (node (node (lf 119857170497674) (lf 1053942375476887606) (lf 119857170497674) (lf 119857170497674)) (node (lf 7822338331541218279556) (lf 6789149493632830849036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 123710025113761) (lf 3408215)) (node (node (lf 125355399856260) (lf 1117018059967332410) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 7969849205141493235732) (lf 44535388872717) (lf 44535388872717)) (lf 1630361895557480490) (lf 136348770959418))) (node (node (node (lf 13221601413) (lf 1117018059967332380) (lf 13221601413) (lf 13221601413)) (node (lf 1466517) (lf 9150566955237920948296) (lf 1466517) (lf 1466517)) (node (lf 118761551708308) (lf 7010591500505180471332) (lf 118761551708308) (lf 118761551708308)) (lf 140204243271870)) (node (node (lf 10403094675) (lf 109955995140140) (lf 10403094675) (lf 10403094675)) (node (lf 105015575691422) (lf 5534689831825006821388) (lf 105015575691422) (lf 105015575691422)) (node (lf 1117012018962530504) (lf 7969876249829001691198) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244337)) (node (node (lf 4228112411) (lf 9150539923744552026166) (lf 4228112411) (lf 4228112411)) (node (lf 1035945575865450695) (lf 7231952416195958210572) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 15504007331) (lf 3457381)) (node (node (lf 1035927981531652258) (lf 954875276826345536) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731147) (lf 7010501420816051503126) (lf 7449731147) (lf 7449731147)) (lf 17114718443) (lf 1144050654123114616))) (node (node (node (lf 614411) (lf 139646432919592) (lf 614411) (lf 614411)) (node (lf 93696104703966975552176150) (lf 8043744298613848326220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 7969822193439333613606) (lf 122610110881943) (lf 122610110881943)) (lf 3383707)) (node (node (lf 5838659603) (lf 1026930672914726956) (lf 5838659603) (lf 5838659603)) (node (lf 5033730115) (lf 5682272791614206427148) (lf 5033730115) (lf 5033730115)) (lf 999919527894007962) (lf 3195205)) (node (node (lf 4362346525) (lf 9372062982216054931510) (lf 4362346525) (lf 4362346525)) (node (lf 14564270279) (lf 6789095454835348815892) (lf 14564270279) (lf 14564270279)) (lf 13208400242012121219142) (lf 3482023)) (node (node (lf 128654337392778) (lf 1008923970718318656) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750395977) (lf 7453367393773962166294) (lf 53331750395977) (lf 53331750395977)) (lf 974947) (lf 116553870049308)))) (node (node (node (node (lf 548875) (lf 119852807749660) (lf 548875) (lf 548875)) (node (lf 11879702699) (lf 1053968763756265536) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 8191093047033168429088) (lf 15101206673) (lf 15101206673)) (lf 8523800663)) (node (node (lf 1302667) (lf 1144024264971190312) (lf 1302667) (lf 1302667)) (node (lf 4362543159) (lf 8265123247394833252438) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 7010591507102250238000) (lf 5973401685) (lf 5973401685)) (lf 3293467)) (node (node (lf 1261056277933719572) (lf 1008906378532044854) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 117111747289283) (lf 6051252709085342334988) (lf 117111747289283) (lf 117111747289283)) (lf 8265145767599913156766) (lf 3178833)) (node (node (lf 15235080355) (lf 1144024264971190330) (lf 15235080355) (lf 15235080355)) (node (lf 129206509461699) (lf 7010510426915794632724) (lf 129206509461699) (lf 129206509461699)) (lf 15504023753) (lf 123154631229468))) (node (node (node (lf 1409392645) (lf 981901273039798300) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132681310224) (lf 8634031099575349706824) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8043744303020015894674) (lf 7969903254934091546656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16711884985)) (node (node (lf 11879456909) (lf 1117019159478976552) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 9372063002007264231514) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709622509781) (lf 7305766438277950718008) (lf 123709622509781) (lf 123709622509781)) (lf 3408169)) (node (node (lf 15944730714125) (lf 8043681236124437119030) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167501956) (lf 7453232280287582666764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1013431976446263456) (lf 3391835)) (node (node (lf 56628540153895) (lf 1117021358502264890) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362968260804) (lf 5903651740395191353366) (lf 114362968260804) (lf 114362968260804)) (lf 129207851638955) (lf 128652189450304))) (node (node (node (lf 188423) (lf 4295327784) (lf 188423) (lf 188423)) (node (lf 12416491669) (lf 9150593976835685220424) (lf 12416491669) (lf 12416491669)) (node (lf 1761367) (lf 7305766427282834440228) (lf 1761367) (lf 1761367)) (lf 1040505)) (node (node (lf 12013723795) (lf 119852807749676) (lf 12013723795) (lf 12013723795)) (node (lf 1144019320927797406) (lf 6124985642184786214924) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 52232909840411) (lf 7969930299621600002122) (lf 52232909840411) (lf 52232909840411)) (lf 3522871)) (node (node (lf 6375858207) (lf 9371909859828724056118) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964805) (lf 7231979437793722482700) (lf 48933166964805) (lf 48933166964805)) (lf 1876069) (lf 3408231)) (node (node (lf 10920724719606218145828) (lf 1035940071326974016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027448523) (lf 7453250300183650320406) (lf 14027448523) (lf 14027448523)) (lf 17114718415) (lf 4295295004))) (node (node (node (lf 1663115) (lf 117653516058664) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 9150611993433217990732) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 7305766428382346068006) (lf 122609976631495) (lf 122609976631495)) (lf 3260685)) (node (node (lf 118209782145171) (lf 1117004865827602476) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 7010438364923710062604) (lf 14161584323) (lf 14161584323)) (lf 105784551419033653416149022) (lf 3211591)) (node (node (lf 6510092321) (lf 117653516058682) (lf 6510092321) (lf 6510092321)) (node (lf 14564270277) (lf 7674539170375017906196) (lf 14564270277) (lf 14564270277)) (lf 15504007367) (lf 3473779)) (node (node (lf 26941055082509) (lf 1144031961552699456) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 6125039693076896153626) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 811059) (lf 128649974349852)))) (node (node (node (node (lf 1138821) (lf 128649974513692) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 1144042956669141056) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 7969759139746015428640) (lf 6107603027) (lf 6107603027)) (lf 17114800375)) (node (node (lf 1695903) (lf 1008922871206674472) (lf 1695903) (lf 1695903)) (node (lf 8120639543) (lf 9150593984532266614870) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 7231979457584931782704) (lf 5973401673) (lf 5973401673)) (lf 3440925)) (node (node (lf 50031738724379) (lf 1116992771199549494) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840344261) (lf 7231844329804901122060) (lf 125907840344261) (lf 125907840344261)) (lf 1843297) (lf 3342673)) (node (node (lf 1351717) (lf 1117009263874179130) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 7010555462912068419604) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1876169) (lf 136348770959400))) (node (node (node (lf 4630683653) (lf 981902372551442460) (lf 4630683653) (lf 4630683653)) (node (lf 1499315) (lf 8265105225299742343240) (lf 1499315) (lf 1499315)) (node (lf 1531272257522515988) (lf 7010528450110397169700) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8523735103)) (node (node (lf 1712273) (lf 100059853537324) (lf 1712273) (lf 1712273)) (node (lf 69823350956087) (lf 9150639026026098540640) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930391) (lf 7674728341350577111096) (lf 136904298930391) (lf 136904298930391)) (lf 3260715)) (node (node (lf 1279038238836817932) (lf 8633977046484216512566) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98530627489893313900199942) (lf 7305676342096147333132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7181475939) (lf 3162463)) (node (node (lf 88859811120685952419553286) (lf 963880277192015936) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114362968211596) (lf 6051252714582900473878) (lf 114362968211596) (lf 114362968211596)) (lf 129207784521898) (lf 963880277192015879))) (node (node (node (lf 13422952580) (lf 100059853537320) (lf 13422952580) (lf 13422952580)) (node (lf 34638441930791) (lf 9150611991234194735176) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232641372183) (lf 7453250308979743342630) (lf 52232641372183) (lf 52232641372183)) (lf 991297)) (node (node (lf 7748434236364146507923) (lf 128649974513708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356162593) (lf 7010429357724455305228) (lf 35738356162593) (lf 35738356162593)) (lf 1558295504352788506) (lf 3473723)) (node (node (lf 14966595743) (lf 9150593966940080570422) (lf 14966595743) (lf 14966595743)) (node (lf 1477229061188665412) (lf 8191210129628363997196) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 195719848296484) (lf 3359083)) (node (node (lf 1400875) (lf 963886874261880896) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 7969786155846221561878) (lf 13893198023) (lf 13893198023)) (lf 140203773485263) (lf 123151745089564))) (node (node (node (lf 81000833945388945089052676) (lf 126450682822696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015642841239) (lf 8265105231896812109908) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 7969885243834116915238) (lf 122609976533143) (lf 122609976533143)) (lf 3211535)) (node (node (lf 117659959222418) (lf 1117010363385823276) (lf 117659959222418) (lf 117659959222418)) (node (lf 15235342531) (lf 7674521151578461880332) (lf 15235342531) (lf 15235342531)) (lf 123710025195735) (lf 3457353)) (node (node (lf 15033704606) (lf 128649974513722) (lf 15033704606) (lf 15033704606)) (node (lf 1777865) (lf 6789122476433113088020) (lf 1777865) (lf 1777865)) (lf 16040911015) (lf 3375481)) (node (node (lf 1351106279510409228) (lf 1053962166686400576) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027448525) (lf 7231844337501482516506) (lf 14027448525) (lf 14027448525)) (lf 2023635) (lf 900819985864507420)))) (node (node (node (node (lf 1204363) (lf 981894675969933340) (lf 1204363) (lf 1204363)) (node (lf 16040452263) (lf 8486421118188385828936) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 7010591498306157215776) (lf 14698586323) (lf 14698586323)) (lf 17114783959)) (node (node (lf 2214731789) (lf 1117010363385823272) (lf 2214731789) (lf 2214731789)) (node (lf 8120639529) (lf 9150639020528540401750) (lf 8120639529) (lf 8120639529)) (node (lf 6510288981) (lf 7969876242132420296752) (lf 6510288981) (lf 6510288981)) (lf 3277089)) (node (node (lf 85232590957989897410068490) (lf 963870381587300406) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 6789140486433576091660) (lf 117111747289221) (lf 117111747289221)) (lf 6510338081) (lf 3473749)) (node (node (lf 10773096719422698307588) (lf 1144031961552699450) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1679437) (lf 7969822183543728963604) (lf 1679437) (lf 1679437)) (lf 1925227) (lf 1053942377691824182))) (node (node (node (lf 1351813) (lf 1035951066443415580) (lf 1351813) (lf 1351813)) (node (lf 12282388627) (lf 8265123239698251857992) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 7010555471708161441828) (lf 119311307530389) (lf 119311307530389)) (lf 140204310388927)) (node (node (lf 1204243) (lf 4295442476) (lf 1204243) (lf 1204243)) (node (lf 96114251527134608588390430) (lf 9372063007504822370404) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136904298930377) (lf 8191291218610912624696) (lf 136904298930377) (lf 136904298930377)) (lf 3457325)) (node (node (lf 2214846487) (lf 9150503894947532996662) (lf 2214846487) (lf 2214846487)) (node (lf 118211393167559) (lf 7010555458514021908492) (lf 118211393167559) (lf 118211393167559)) (lf 15369789635) (lf 3514795)) (node (node (lf 100067236438178) (lf 1035937872303685696) (lf 100067236438178) (lf 100067236438178)) (node (lf 6376005711) (lf 7010483406417541988374) (lf 6376005711) (lf 6376005711)) (lf 61030076833839) (lf 1117009265149542484))) (node (node (node (lf 13422952580) (lf 1144014369366392872) (lf 13422952580) (lf 13422952580)) (node (lf 34638307581975) (lf 9371981927318366765128) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110882003) (lf 7231952430489609371686) (lf 122610110882003) (lf 122610110882003)) (lf 3227907)) (node (node (lf 14295408787) (lf 954873077803057196) (lf 14295408787) (lf 14295408787)) (node (lf 4362477601) (lf 7674512144379207122956) (lf 4362477601) (lf 4362477601)) (lf 122060489244874) (lf 3309887)) (node (node (lf 12819095703) (lf 9371972910223507357750) (lf 12819095703) (lf 12819095703)) (node (lf 119310502125765) (lf 7010438369321756573716) (lf 119310502125765) (lf 119310502125765)) (lf 15369543845) (lf 3260783)) (node (node (lf 90068884532267569981440010) (lf 1035944469373550656) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 7231979443291280621590) (lf 16040714439) (lf 16040714439)) (lf 1958097) (lf 3892674588))) (node (node (node (lf 112159850864778) (lf 918844280247222312) (lf 112159850864778) (lf 112159850864778)) (node (lf 7010591510958326464662) (lf 8486511196778003169364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 7674638261661448142890) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326223)) (node (node (lf 3825393685) (lf 1117018059967332396) (lf 3825393685) (lf 3825393685)) (node (lf 46734412161093) (lf 6125012663782550487052) (lf 46734412161093) (lf 46734412161093)) (lf 140202833862871) (lf 3244363)) (node (node (lf 2885984291) (lf 954873077803057210) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 7674566191972782178324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407143526567) (lf 3473785)) (node (node (lf 4228259887) (lf 1035951066443415616) (lf 4228259887) (lf 4228259887)) (node (lf 14027432137) (lf 6789149501329412243482) (lf 14027432137) (lf 14027432137)) (lf 1728691) (lf 1053942375476805660))))))
set_option maxRecDepth 524288 in
private def p23611 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcea0dcc051037106d602881b481db013c076437d80ce0df21c0c067070101de030807680f7018403d41df80ca077a1c1c06707051d463be876c8e8b1df43a847298efa1ca2366c77d0d991cfe3be87448e0f1e1c38346bb8f0e1aea34ac7870d2900563ba80148df71e0c6cc46e58f061bea371c6e50dc51b6e37286da8d831b9436046b38dca1aca34ec6e50d391a1e37286868e6b1cfc39a472b8e7e1caa390c73f0e411c2e39f870a8df31cfc37c469b8e7e1a6a3aec7670eb91d4e3b387528e131d9c38446f78ece1bda3a3c7670e8d197e3c5865e8eaf1e2c3ab474d8f161d32370c6e10ec91cf6370873c8e2f1b8438b46eb8dc21baa39dc73b0ec51ce63b087388d3f1d8434f46e78f0a1b9a350c7850d4117ce3b985f28edf1dc42f947698ede17ca32fc7690be5005632f801485770a940a382050575352e0288d4a9a7f186469f4d1980da346268dc06d1a3534460368d10872b01bc1ca408180d202021cbc06f072d0e6e037839a83c301b40f041e380da078a0f2c06d03c9335e0368cd683cf01b40f3407f80d201fa091c06b024504860358120824f01ac0934cfd85e633f2673c03f19cd33ae05b8cea99db01046764d7b844235ea6e9c1530d5137462a4802a8d7f1d9c35f4dcf815a01f6034807c9b63054c6d84dcd8e1e0fba6e5c1570a2937262e3864a8dbf1cec36f4dc78bee1922381c6e10e0537161ff83ae8d131e0c3444dc380c202840f7803100e937060a9809a9b7f060c0d346b58d6a077a66cc06d19b136f610d85dc9b7700fc02c4db987a6179233dc6511035021633d80849b6f00fc6774d0d807e343205ec0bd07a6026a533c45714cd36d600d8054900b0da402c47f38fe60adc4024db19b6203ca6d9c0f51b630064677405f8082017a33ac5770381196e042865b0ce936be3b5874e9b5b1c3c28d83f09b570ba46cd41b7836e02126a5c2031a9536a637786fd8f0a1bf26d3c06d041e026a1ccc06f0731369628d84f09b4718e427a439d80de0e726d0c2110135367e16b880a9b3b0f4c28a467f8cfe02126cdc5a10705338e28e8ce29b3319d40424d979aa206d23b5c7870ed617ca42ac2b510a9357616b822e9ab314741f841b79aba06da36ec7610db9197600a80851ab2197235cc73b0d71364e28e8d929b2b058423380f48dd31dd437446f58dc21bd26b3cd67010919de33b80849ab70a940428d5b0235364e1df8ce3810a0fc4671867483b70a940ed4d91883213ac26a4d8f80ca076a6c6c15b05111b4e3c386d29b1700f46774d898e2e1b8433946718d721cec3384d6b80d202bc6b546b18ece1ac26c3c0891abd1cbe3c3872e8ef71df43bd467d8cfa021238dc7870e35361605a8d5e9b07100c2f24d8182b60b426bfc657158935f60568d469af70f5404d4d638156358a6a9c15f1aa535e605981728d6b02146ac86b49aef00fc6854d75816e35ce1ba805c9ae306042b281b88d4f1dd43534d6f807a342a340c04f010a1a0407646d18f161b426b6ca150c9e285a335c7850cd51b0e361822c9aab17cc6aa87409ad7011403e4d698f0a1ad26aecd5d0d4d359e33a87830cd1359605081ef0459358e034803b00f919e633c80848de31dd437846ab8d561cec3794ceb807e33aa6b0c07504561b1633587850d89357e01e80548d031a046aec7750cf1351e0348d468d1b1d84346468b8f0a1a2a32dc65b0e1e0fb26adc68b1ab31e1433b412580d604926abc08904611aa606280f28d071a0c3b086a89aab1e2c3b44d4f80da353a67dc06f19f5198633086aa8eb31e1c3ac4d5384de03ca6a8c6ab010a198433e4d4f843207926a6c36f00b504a603581289a9706040d94129819a04a26a4c22b0d87021436187830ce9351e021807c9a8b08746a1c18303810dae020836a859701ac09442c9859602541644d418b9a191a367c3150889199633286ce9a7f12cc3184d3d831a063c3004d3b822e04ca69cc611066a116269bc18700551b263c586c89a6b105c21b4d3381d609923b6c76d0be534c634b871d8efa1c72396c72d0f161a4a697c6170c8d1a1606986008cc7198c34246678cce1cb42694d2d89aa0aac695c7350e7e1b62694c43509a6349e38c8d258f161cb2691c0b90461348626a85f30e621df43b647258f161c9268fc6011a3b0094013854c9a3708640f04d19842e078a68bc48b1a2b105421a4d138032009c1934d11830a0782687c47708de035a686c0b500a9342e1bb805a99c30bcc6704d0980de0f5c179839c9a0f15bc30046a3845a1a8c3c186c29a0b0f740b084770a1d05d6046809702e9015e05980569a070d0c680c56f0af2180267fc0930055061e0c381890c0111fe311847f07ae0d0a67ec3d7068133ee1ec839c99f302cc0a9817299ef0f8404d4cf5819610ba679c5f50bf61202678c1570a1d33be059805499db02cc1b780568e6f1e0c39b417b818a038a0bbc17b011205da675c37500b133a630b863099cf02d402c4ce586e20162376c6ed19c71e0c3874ce180de0f5c1ca4cdf80de0bb466f435d87a20d74175834286d702dc1b5805699bf0eb41e7839499bb06940d1802a99b72bbc0818b5499b3086c0f24cd7831607823a1c7870e8533561bd84d68f131e2c3c4412381aa048a669c421084600aa248c23505660aa21aac49107ce0d52668c1af051a073a1aac33506a9) (q (ReplayFast.packedGroup 6 0x6fa002c2a503d6001408d80030022363a002c68f0d1a1ae433781db000a01d2786c4cf023d363e0fd8d8e9e17109c784c2fb0c013c1e10181b89dbb02ac02c4dd387b616a417d839686bb13fc3be8dff095e3b647668edd0a52374c13b841d08fa11141ae857d0c013c163ae87329e0738e41d94f0181ea0a2277fc1c10042026a690c235022e348277ec4d50e5b1cb409a4ee780e63b9a77dc5cd1df318743224ef7883a3bd631386009de700f402d4ef186063bbe29b85509ddb109426f8e7709093bae18085509dd31c2c3a44e758a6e39d42d14ee7827234c421c4ee5833a089c0fb4ded808e020261ac06f00da37b25e9cbd318b2097c647425984b230d25e7c0dd179d350630e8d409dc706742ab4af780de01ac2714af19dc62bdc1d08af09dc70e8c1d28be89dc30ba432e4edf896e3b2a76ec41d09fe187c240476f8ede2d9e3908434962b1c843b74b1196ee2d9c0968ad495cf2c4458a82a515cd3b6e25d84449db312bc7324ed796e604b45664ae780d201ac5738b149dab07b40f48b3e987f2c840f58c3e9c0701bc034840307652dd60ce8ece96cb01bc03584fb09c52c460368b65162204b40978b7496232d94034806d15a204ac5884d338a6e07642d24c8b8966399257fc06f00d62bfa62bc6151a652f3e20a848f086d2ebe0ec837b19162f3c12f8c5696bb14dc0ec837b0b4d2bfe20f84e495cf2bfc12f8b5d175e04c45734b63811e380a2b6c56d0c012bfe034806b17de2d8c0988afe9da7076415785a50daf1d7436b4ed18e8e15425f8c19d1d152d96034806d00d62c045f8813116c93b3e29b85529d9301bc0368df4962b01a40358b05960a3b245bc812f16292fd636986ca960b2c145fa4ecd89fe14aa3c7c6550f1d1eb632a87ac9d9718643184b0b826204ac5854b698b8e1792582cb6902622c12764c12b025a2b5a763c12f16393b165cf8c07025e2d32761c2170316070244cc2111a85224644c889106022202760c19103261802703c2eb1c0d3afe2b2833a9d7b3a0c1ce4ebb80ce0f1437d4eb98a3213ca75bc0b91d6b055404d4eb387be0d1a758c20f1a213a7e0aa8e9e9d5f009c74c8cd301c53ab629b85549d570e8c1d08ad892b714d429c895a9d5302ec0568ade9d4f119417b86450afa0d0a751c6191d453a96267837c9b1f07ac03a86711b1d3a8e25b84ff09013a86346866f00ed3a7e10982c69d3b01b410c809a9d3701340154e998a8a3a5e312860083bb07ec0bf81e903b93a5604c808d0382006c02c4e9388ca3a461ee83469cef0f5c73b4e8f82b608641634e8d8c360a843184e8b8a6a154a744c415091210da743c74d0e813a163a185529d0710942704e81818e048273fcd31026d39f618a844c9cf70bf421a46cf883e1b3a73cc41f088939de17983429ceb1544197c73f0eb50c96192801d065d39ce20f84469ce30e347154e6f8e361d0c2a885ed086939b620f844a9cd7189c2424e698c4e0a0a224c41d0891399e20485309ccb10742234e63846e094a730c31d0ac1397e38e86d49cbb14f42d84e5b8e621c7421b4e598dce1c4272bc5410a7e00aa72ac41f09bd394e0ad81209ca3103c2964e4f8ba2026a726c0b902e51c3638686c103e9392e36886929c931c243994e47830a078a3bdc77b0eb539160b681349c8714dc2d34e41882e135a6c0c2191b0138fe30f864c9c7b014437986f10cc219e400681b49c7701a4056809a86bf0bac1af83409b5f36bc2b442c1854a0b0271cc399073a0bb41db4e378cd61bba71ac5430b61136e0ac80cd0241048e26d81229c67187c32340d381a60482718c0b519cb01046724e2f82b203ca716c55f06520cb41b684469c57109427b84de9c53031c713c1510241377617584771bb938960518033074e01e2711c121024a035426f4e21816a35ca1b9c37300b937462a58dd08b0715f42c186009c3f15343004e1d8c42191270dc4ff0a51386617b82f50c01356e03282051ab51ad60328205054a1ad270bc3d10685385620e84449c271d4439884d29c23173c3224e0f842608c2706c2131a45382e20b84d29c130f741a44e0786c20d0a702c3bf0df5380e00f80f29c03057c04d4dff8c3e13fc3244dfd82c203ca6fdc5d70c8937e66a98df7803201526fac5c70b6937ce04a81729be3058c1634def854a051c08d4cf782c633da6f6c5430b6d37ae258841d0d9d37a629083ea9bcf0b9419b4de58b92026a6bdc15f1af5378e178832a9bc309ec13b860099ef088467b4ddf8a7a16da6eec3dd0681376e1d380769bb302dc02a4dd78c5e0a8a6eac3d10681373605681729b57171c2a64da3830e069a6cdc6db0be53666227850e9ae335c41634d9785920b1c30f8d71844219126b0c6fb1b99357617283389ab3187c322478b8e1e0faa3c3c255058d199633285f285e30bc417786008f0b052437d4783858e0b24110877d8c3e13fc322477583fa0724050803103de1dd2143c0f50c4e0a0213fc27f0bf20a1a355c6ab06711dd60308d608ee701446cb41b780a206da23fc47f0901076e03281da8ee30efc6ac476d83fe35723b3c0671b351d960338daa8ec70f346d1476180a635c208dc063023506ce02881b280f3018403c41dd80ca077208ec0630239047e031811e8673014c19c407580c201d21bfc06706fd0cde0298336867b014c19e433b80a6) (ReplayFast.packedGroup 6 0x41d670c8348a0e70c1c79d90719f3e155a837c4150edd41b62548493144941ae251848f146d41a60468512a0cf12a451850658b72418e2748feea0c3109c66e505f884e3ef282ec3d90731416e2138600a0b30de4720505787b20e5a82ac2ff1a2d414e2dc8644a0a3105c1bd849b05fe0f9c21a83a90e131c2438f504f882e1352693c37b1a4d413620b8cd49d2f14ec74b504b893e128c5275047a08e276a824caa3082e2a0a823c4a713693a9e8238ea709563d0c53c5047a0964124823504b94ee2a0c24a8a28a09312342508a36a08f293c2458a96a08b124c47b5043811a143a820c60b0c12247a6bfcd09073235fc2424fb79f6e0ed281fc0990a1d40f61768396a077107425984449f7310647dc503985da0e6a394c7290e612ba60758ae8a06f21ec81ac659115140ce5518651155d40c6551902f8cb227e2816c5470c0140ae02180af00f940a62c984c8a04f1964421502593aa01cc46d50238c461802810c043076d407e20f804d0092112a80ec65713c13dae7b581cea03729f44788bf1112d406632b90178cb22a0a5b3c3031de22d9c3a45015882e2a4620a8a90a0272ac432c8a0aa023195432b89fca01f0c1c693500d957e194c5055005879e4012805c04d065539be1838e6ea0130c1c7f5cfeb0e3e10d2803c65713a940162018398a007023404c8230a0033c5c5674fff882a197a7edcfdb0e913ff6183855086630cc42b34ffb8ee217927fcc625050919ee7fc867b10213fe6329865910893fde05c8df304613fd67cf85529fe7100c2964ff1880614a27f7c6170c893fb61d58ee90aa93fae3a38eee9fd301140404fd99fb23ab2784c2f91e113f8e1cb8099011a3f8a7f3c5390b76168a7f2c07307553f8e1188f949fc315842cb83269fbf195432b88109fa73f4c7cbc6571f2d3f761e785289fb71c8421d4fd99dd20eaa7d3cfa71f1319547c44fd79086196440c4fd593a619645364fd3909a194c40c4fd193a6194c53a4fcf872e3e561e78f949f9b0f3c1cb4fcb8c4219227e4c3071a293f1e17983d7072d3f166668ccb069a331a7e1c1730a593f0611085e48f67196432887b29f7f177c3224fbd8c3e18027cdc08b011a3e6a7ddc6230b113ee627684d29f6f0e741e783b69f6b05a44094e299c5214aa7d9cfb10ca6193c4fc4fb193f6195c5574faf9a560aba7d6c8870cb221a27c2cf8b0ca63e127c5c9e50cae2a327c3cf871f1535fe04b80f29adb35b43298d7e9f533ea47d5c6550cae193c5024fa99f52194c32c8ab89f5328643288a029f4f285432c8ab69f4b056c1664fa38eba390a200c40101353e8625b861908f93e7e39087489f3b18742c44f9b83c600a41ce412982b204a2785cf0b07393e6621486009a4f105c7208d2708693e5e327881a9f2b0f6c2f24f938ca6195c4d84a859f26194c32c8a849f27276c32889e49f2314e46cd4f8f8ea21d6c2d34f8d8606345a7c5ca830cae276a7c4c65714011b6e36d82ae9f0f196432a89e29f0b193c4f14f838c9e28327c0c49b091226da798c6170c913a9e24d849d091228f2002c1ff000911a62348ea69c5b01347164d5b828e356a35ac1470d693ca60528f309dab02cc02e4c3f9daa30fa117c0a9045d3ae61df8eb8858308141604f0d80623ca275fc1491e193ade1e58ebe9bb7028c6ed477184263ada0edc20503b51db605387708ecf02943b64765878e1d9a3b1c3c30ec91d860a7876284d3081c3b0418d831a09a27a6c3bb1e993dfe0ae8f389e5f00bc7974f7d82a603d21aec61f06b938be0668e2e9bf302d46fc4805816a20127a3c5711e8d3dee10c8d10824705740914cd7842e335a7bcc399072e107c176844a9eef0f74232835e9eeb12ec2944f73897a18c27b8c4b108893dbe10881c49edb06740e88e8b1ed71d0c357426984d2070a7b4c18303853d9e2ff82849ecb02c403f451187c2058c32185109e0f06047834f638c3e1094282847c9ec314147414ec7860e3ab2586cb0d1d8e2ff27afc6110c12183c5614f5d8c4e18941a24f5b860e0c0c43f4f5995120c1c538417b807a05ea7abc7e50fd60c1c3f34f55830a069a7a9c41f09c13d460ae8e809e9f151c0154f4d85ce0e841be4f4b8aea3c3a68cc18b1a313d260598f1a9c3b0b3470e82c6871715241c585b09e8f17d42fd8d3d042207020d0c17d0366068435086a49cb3011c03e46e786a60e9c01980a3077a0b9472c8f130dde1bc437387130612127c1f54e5986a60e9c01980a3091e124c1848e5907d53d1603180c3028a19727a1c48f092612645414f41816a3c6a79fc05d00b6023400e83409dbb159476e4f3182623cc279ec4ff1df53cee20b84349e2f05f478b4f3989ba0b2a79bc06100ce2cba79ac42f0c012c36098812b16193cce03883b49e6307bc03a4f2f8262027c03b4f2d8bf6112a795c41d08953ca60f780789e4f05f40d9449183b21242792c1810ee53c5e0e48f1697f305cc2954bef8bf617d42414b19827e2fba584cb0917f204bc58c4b09826204ac58444598be217ac22c4f23871a16c2790c2e906f93c7e32182888d0714d42a840ed83721a0c0764f1d8c26348278dc37700b93c6602a801b037d3c5e0fe87729e2b11ac07a4f1385ca0d3c19b4f1182fa3b7610581b4807700ec76e4d4d80823532787c3df0685363e17683948d1f1884323466f9a7a))) (q (ReplayFast.packedGroup 6 0x5bc0b388449e8f3d1c44c85609bd30d446f4517185da415a8b7c3cd0b8545b61c684e4a2d713ec2705169818a03da8b3c21f038945960af80f89fbb13e47ee84dea2c710247ba516181ba10ea8afc5fb09c2139417d9056a2bb0f641ca515b91e6127c47e515989561294478515799a611128aac5c90b65391619a83588d2708d472282b30d261b441554d2b9a5613528a9c0a907d9454669e81c2a29f0ef422a8f12a29b02cc2984f7f80da085c04d4c1d87860ba419b419383ca07840c985b0983303347bf443385ca0d3c21983089777307460c84571775452e29e85b2a293171c2d941b1836215a28a3c5ad072d364608b8d90a00b17f42fa82849ff73a1c2b54f2986da112a786c2350566098a757cf2d0ac138e68028e3892c300bc794422f840208ba160c1470581252e0508f0c928b00a475749278aca1aac76e472f89fe14b222cd1471ff612f44a2892708b214b425f8937096e252c20a84870e5e1c9c2748960a28b012c68980e29ff7249c22c853092c334e42c8896092a3059c698493d8c2e19141108f30924f10243ff4915897614aa3ffc40f00b9176e30e85db0c8d1e7e02583268e5f116438d872f0a5a13a427d89511e76134c17e82ff06f20ebc49e472b8a0614b222cc16508b2251439584fb09fe25444a587ff091e34c448a472ba292149e3228649044205541634459a2921e7c22c86450c92384411081550136249c05d8529097a451222cc35d1296452427484fb12a2106489f89650b22166c2ca8961126e18444ad83350a4e191c2dc85670e9e1d543b5872b092e1162293c5270a021e7c3218ffaa293185c8a3d13f12c9393e2e78e4ea28b195c4b24fc184263f028a1c5011c2134c620b80dd086e34c469d514189f614b289fc657124d32566068b8901fa2f22625c5b319ae16223bacc9518962d343ba8c66a27b01a403783b4a27701ac03784e4a1f743c487d5131a262278a873d0e7193a0b6c6144005814200123dac64f0f6944e62fe85f505051ed632b87b48b0b16143005137882e10e289ac163059944368868a18a0b7150488e4f5f8c4e416a54ecf5f153944ce14f829710ad44c64e1848b13d941163278657095a27127ccc5cb225a17920f8c1d903e1125624a848d094226da7cac4f71d05320682288fc988b0e648018f94987f0cd45504c3d88060eda61bc3130842112a5a1c5c50b652cee3118f98966730fc63d8b3303de30da253c06f094d2c965928c81168607b46224b25964a07a40f78b3a964b2c940f58c3c916b0adc15a88b4a25f021c0488230841f083c0f24ef5884a3bd2896c20f042a16ca895c20f03c144a6020805aa24f056407a5125991e2d140f78c46a247089c0ea4d57812a355a707d0fd1c1d376e0198ddaa243056c16544a785da00aa24ec49d130a12844ca449d893a129a88fc39b0a7e0bb42b0511d803600a47f0511b912e06bc53f5119815e43d288bc2f907294456142828102be03d2830d10921f64182859c0892165444e10e81c0a22308842ee510f87ba0d0a562cac5120944364d882b312cd442e29e8e5d0b6e061487c5109846e3bd2143c28704fd441e14d829110bd441682b84e4952341745488a7a9f2b3e541cc50df8c4a43c43005067a1be419a881c2b5121143b64bd81d9142d219e42f8867056621f242ad0ed10aa215a253c4a712fd440614290ff81a2180287ec08b01120b32562cac503b226c287dc6271f3143e62db85cb03c143de11c823b005543c611e90f0a1eb43cc2f2446d88da118c30050f3811602342ee50f1847e00aa877c3d3082143b615b82b910c143ae10f81c0a1ab12942558a28a0cf25e415c8928a097412c8338a8293af275c86a5047883213b469c490d856a0adc486449ba08e270c4f1849b1405411e82384a1093a26ea874ccb3192a0b5c61250e785a60b5460d506d893e41b2871d0e321cb0a3c14c885ca1c724a4149887aa1c325b415c891ca1bf0adc15a8916819303240658600a1bb08fc14050db82aa0b3235ac1810d692a763038a9ca1ab43544f149d7894a275a86cc42b072d435e201853093af12644eb50d3a1a6128c2478a3ca1ab123c4f64385876638e41c28cfa892b26d424a89d6a1a729e424b8a3088fb120c6fe847ca1a326dc0758918a19f249c07589eaa19b14dc77550cb8a6e168a864c7790c59431e1838fd0a18b0ac46ff43ef9b120fba861c8d92183194c48250bf94c642f632989c2a11f423c79d50bb833a22ca85cc4151fd542de84081f6a16b0db41d750b3811a1452858c415201142be1818ee2a0bb105c20c8a789e0b10141fa809a952712645494cd59e0a33526bfd05d1afd42b631186011e9f15147a74dc5862a3712855c30f0895414e2749052a15303ac5de50a789623992852c4e921470de42694fff9ffe1d02850c3071fb63b1a84fc4271d3142766c483eaa137196446c50998e5e1d6426a908509d216e432650978152080436150959f3e3b1a394c4190e51424e18390928e531ca426a50938606286a848c74b0d663342847cf9f1d5942363338740a0df1854837508b85fa3faa844c0850e7213ba843c6f90e91421629b85a4a10707d4840c6c10e953db60d78f6ca0ff06bc2b447298e52116a83ec3d90a1d10061ed8f0907390fce1f98400a0f73c142d1507988723e7c7775073833a41ca83bcd250e81) (q (ReplayFast.packedGroup 6 0xeec3878d4d15b23aac1a683ea831707e40fd81fd04022b44567818b15c92d6e1a686a195b201045ad419f9ae62b3c0fe80b300a63d246728ae115b20b946db8cef00ba2b34016837502fa072456f83bd0152453c7a286ef0de62b2435086610366095412f8ad7033e3a3c5684d738a322b94059821f0aee36d40e045198b7235cc5638db30a322b4a6d9ce3115b20f2c6d98f4915c23c4c37986610166343402e8055159a006c70682110b260702706cacf041615940be81b904be383456b4519816601540598ce515b236cc1e5801d007e2b347168acf1e920174570834b06ea3c4c56f86ef0de202a46b4871307da0fc41cf8bad0a322b8c0ab83d920ae3dfc2cf81dd15a138b60e4833d0aca1bcc3308f109ae702cc7168d7315bd38b60a98e2d1c9a2b4a493cda11b4e2b3c493826915a138b657283cb1b6602cc6728ad905ca38b419b86f10e26054c05483f10a2e05e26d9c44f1e922b8422a8db299db113c78b8ced1b672b1c0a98db299db113c22a845715c22b8c67683770a4a33c473684c29e2f113c04b83e115c6114422b8ae1158e0ddc07a801900ad38b61a8834d15c233b456c422d83d207241164df987b20be26ecc2e905ce2b6c56c836300bd30660328f2486770724566800f19d62b7a007c565079602a46bb8db715c22b2c81183510e261bc419c833b05d2003c2288add0cb62b8a5adc34b00b51dce1d6903c8d7307f43b98f1703022b347bd8ad08d5717041cf859f072d196e09f813d15923064563400f85d22b741728ad9001e0b8c10080a9077a014c33f867d0cb61c5c37086b9073e0fc435585c10ac615945678b5b15c6461c26c8e2d159a07747618ad096b702a41f885190eda2b846768aca8d570e7c1748add05c6167c82b851b15c515ce0af80f901e6119c00c8ae106a2376456f42698f5e0d2c7188ad906d20dd456d8b5b0aca0b943558e3115b202d4032820b00a2159413483cb05ca09546d88acb05262b546fc8ad700ba0d2c1ba83391e1a2b7a19ec56505ca0f2c19e419f82fe07a40cf456d8ae615b26dcc3611e95303e04d8e4f1b723842588d04b095a4352581c5210a32303a4d6d0112025258e84d88fc92bf2c0c5884913a31626b415989629223257c50682b3135123164628923057225ca462c2b7056a244245ed18b056e0ad448948b5916a22dc45f82b911b522d645a88bd05662312886d0672219470e49082b912e1456e0448054a2b345648ad51c188f618028dfc41916e544767558baa975b44745d683a515bd44761d383a115b9440e55b849f15150cb6014818f223a0cb27accf591575408e1de852106a20fc272dc01d06852dc6026832c94af26f432b8a569673105c72d84d2921f0ad415b890e96032c040b781690f9d2c0643981670fad267e32c865110f922ae43986531155266615b9102929325244cc82b313c9253e4cf894f056627ba528cb01138a19645284b018ca619444dd47af816a01723ccc41d20451e363c687988f5b105424684368f57105c3d4c0dd086d1e8e32b87ac8f1b1e343d787ab0f521e8c3d2c1d900de01a4036806b00e62ce4580837b022e1e92586cb0d16e141ee25d8e669ee30c7489e4ee186323dc276bc4bb088d2e163e18aff0f7e127c0478087003e005c3d8817902de038c5c080dd0f212dce1bd907b09a52db60f681eb17092d8676b8b60961f2c3c5f6812f16e504561e18ee08227044c08a865c96132c245b651bd8122023c16351bb8f62194c3e351b980de01b42db51b788860caa8dac6f106713c3637a8f0c9e5b0c747968e60a05b187481651b3804e10ac8d8c4e52302137a6efc06d00de377a6acc5051ab1420632c895683ef07dc8408554a35f12d427b8528a35b12d470d4ee9952e19644f64d559dd2155a2a8cd550aa106d60fe81b49e3b14d478e51ab8cae1252285c50b1c2110ce3298aa0806f00dc21951a98c4a0a2283fc61320fd469e2e985b28cdf058c28742758b1219bc13a8600a34b119467e466f843a19ba8d1c2c501e90be617c84d907394686064802aa33f0a04142815f22023bdc07a4f5189ca3d4426f519d9d82078a8cdc0430101466618e8444a1f743ec01551978c3e14343244263835e08d4131519591aa283c0ec897482e314740b8508d882e14dc183855106f642328c9ced9095e012c222518d857208d41544b438a862d0a581d18d160604bc5f946a383de028435140cb818e032c2704f71883a3dc28c8c403075d463e2e28e34a31b04c4581518b942625d415c89249e1b0504053867e97ef086c0f14b7d8c2606bc7864b7b87a20d1a58bc529017614aa583cb07025e04ac58b4b07960e04c45fb4b6d96da2b6a5b8cae116e204b45c04b6b96d604b45bd4b6d96fa04b45b6492795b22b3c56d83cb02fa0b941a7892696072c4c0958b0284e707140e082731a79462676081e0a30f0f646c7418b831619d28c2cec11a3540f61e7903ca2fb048400c917ca30708d4155518182ba04828bfc16101f12d6e1e083cb16b545f60138328a2f703f40808ad49a9301940fd81e91a9145e61b5853084af2f1412b8bc08dd71bac3394373816e0dca41fc83f02de20528bbc7fd0fae06bc41f42178316085c0df517581160152893c0cd224d38f61eb82f30691004e71e8339001e004c3b9517382de05a44064845908a28140b4881a908b) (ReplayFast.packedGroup 6 0x52c1068acf00a206e4042801f02760ee404d80b715bd09f61df83c915b6160c2d78f0e8373007c09d809d0a32026c1ea8ade810703345648147041a2b3c0a580bf003e009409d8ae50372027428c809b15be0f441e983cf15b62b8c56e85650c72133c041875f0e0245bc3b1816b8b3e078c56840838a322b7c1e98ae3079e2b7426780830d1a1ce408e84f10a2e05ac0ba8aca83732b940668ac9028e0834567805100c6052c13e82bb010a19e439c86f10372113c1698adb067a1a8475b42d3889e03345648147004e007c09d847708d62b8c57086390ec23ae426684cf15be2b7470b83f319c106e60668ac900c6052c0a3820d159e014415d867f0e0619f439d8661004e06e457182d30aca2b6c71e83451b262b741b08adf099e3d3456c42d38c720834567814b004a04ec8b7859f03c62b44783825501f106e615d80271c122b6c8bf820d159e159402880cd1592018c0a581470cfa198412a8f07037206dc568817d06762b347588ad28577033c06683cd07960f1c5718adb15ba343c71e427d827609f4311862501f109f62b18ae5019a2b240a382b1041a2b3c028806301a2033c0a580bf004e006401286010a8614ec0f18ad103020a9413e81db03be168456e82bb010a3064346811f034e13345668cfb033a2b8c326863913510aee06780cd004e007c09d83b9079a0f041e5839715c62b7c56d83f31a1e375213ec063029602fc35b8d690d1a19dc08f83cb078e133456d8d0915b908360668ac900c60344067814b02763af412a827d04f209c43008ad715aa051c74d8adb00a608342bf854315ca34641e58ad11e3219f436f82bb05a60b545698e4d15953c6600c809d00a93a6e75e80cf01a209f430080250b0207022c3c5810b0e18022c2d1270705052e0a5858515c9083601281c082973a6c0fc8025037e083456b8e9b04f209b4563814b15a93af601281be8b0b3a6c0fc80250ce915fe2bf85849d372b3c0fe8ad30276007c0fc8f7b159e082456b81f902760b341058ae504062b440fc80250bae078a6f3c6450bea16c26d3c3db0b523af26ccc13b01e90cfe6cc802900360cfc6d0c36906850cfe046833f00b1366601483690689364e1b28dd49a932b3c2bb8ec280732b6c1a58d490ac61594567837711322b8456680390ed9352656d82e5077a0d2c19c86f10e261db267bcad915b60b941de805300de0d2c28c813b07b2178457280ed159602d47bd8da11b4e084c5678ad115ae15940a091b51d351b0e1ef813b042a3dec00b88048d03113c26684ee85f3146402880ed15960ddc6a68ad905f20d3457187951b250be60768acb19c62b741ec806f02760be456980b51b421784567856515c90be62b182f91aee2b340e48acf00ba016c045819e85f303b45658d990d02062c2b180ed1596338c56e83bd0a32014c67b86c315a20be457285651d862b3a17cc08b07b216b487982f90c7a467267bc3d900de0ef428c80530276026c6f38acf0aca2b9467b821b15ae2b4416b8d489bcf04ec7bf821f15a22b9403281e9212d1b0e03281e90d85370605b805c9b6b03b456580a51b3236d4340cd77159914660538d72827704ec6d84159869a379a09dcdc115be1a0456381591592018c09d8519159e01440a98acb014e057c56b820902c22b8c1a58d929d3b040c6b94dc186ea36c6044805c9ae703b456545199b62054c5658d7304e22b54044805d021214626d8c681158d35ce04480951e3133b60ae86488d0303b456580890206017428cc37715c111461ef834881f7057c07d4207817237020d9c3bb05ce0dfa01cc03905ca029c1de80530e261c5c378914f1e260ce4563844f08a2158c5718ec302c22b44032817f040e005433f80bf1d3a03ea0cfc01b0381052e0768101159503b60d98adb0a322b940a5851915ca3d2457080ed077a177c56f40ed8166339456c8d73159e1464572818b19da3c4c0cf86f3158e19846d8825501d906ce1b48ed481db03b40be81b30392052e2f08ad281db36dc5664011854a047a006c14b009e097c00586790d021a9c00881b88017002c00680ec9d3b04fc0a08ac704f22b5a342c0cf21fd16be1b28ade88eb139428a412382460f740b18e9d22f62b7467e84dd1f3611d416585af0d0945ee1ee81631d3a027410c804f00ce0eec33f870302062b847bb846515b23aac1a082e706fe00a4893c59f03c543560818ae0a13700fc56681c90f5e2b4a825c36900b940f61b4857b1d2a0d0a800c01700de021c56e805906ea2b7c1b48ce315b53dee05a809a9e8b45ec5634f25828207fc37d4f1782422b2274dc065040a19e2749c2f11d35338e5ad8ce29b3304ec09f813d158e2b2423380cd01e9338e05380530776019c6cc8ad30316338c3898679028604fc09e8ae3158e2b2406690231c5b36545704d999b322b8c7188eab15b202d405383bb1e82015457080191bd21c4c3788c1d229e113c5638e0d82c203d26ccce311d56029c1dd851d07d61c4c3788c1d08a23d045704ce38776029c029806703163664571814319c536663788c1d089e366409f813d158e449c5644d998316014c03383bb014e19dc37e86fb0e1e1bc46cc80a707762b846f48eab1b670dc48944d998776019c1bb8d77159a36d456d8db30a2e353402e8ad9011202341a68f4d183a13346cc4db59d26158c2bd90009b67)))) (q (q (ReplayFast.packedGroup 6 0x440458df68023033456480d1019e009c041801315b600440a48ae308ee34041a44011803e04ec041809b02962b2c754811915ca081c56983c1023e02740088ad7041a2b3c0668ac900c6060435c414b80262b6c08c8ae5004e052c1e683c115c62b7c23b8d9282970334564813d03020464572811f003e04ec041809b013a0834567805100c6052c012867d0e7605ac60c81b88303004c56d8083004e158c6d0416b819a2b2409e80630296007c09d8083013602741068acf00a219fc38b801315b605ac56e80cf004e18cc0c085631c7a0d0c687834b06ca2b8c3b68ade8303083456780cd1592018c0a5801f0276020c04d809d023e00441308ad6802705ac56e811915ca047c00f813b0106026c04e801115ae08345678051019a2b2403180d10296009c2b283cb01da2b2c09e867d002606dc39d83f304aa167c2e1863305a105ae08c8ae5023e007c09d8083013602741068acf00a203345648063029600941e3816b0c66060456d856501da2b2c09e867d18321cec0dccad1224e170a0c0c16b01060344067802703020d2430e8d06830305ac319811915ca0f1c00f813b0106026c04e820d159e01440668ac900c6033c0a5844f1a1e2b8c0a484cf010a1ce427a416b8276004456b816b01de0b420b5c16b15b6046457283c706f2047c00f813b0106026c04e801115ae083456780cd159203440a580270692158c134847515c505ae08c8ae5041a2b3c2b281b88233047c00f813b0106026c04e801115ae08345678051019a2b2403180d1019e052c013825d04f6167c13e8add054a05ac16986010b560b3c568825501de06046a586a50d4e35a437e867903be04640e5416b827600440b58ad6854b04ec06780d100222b5c13d827d15ba09742b1858303722b6a13ec5a902d6180213dc25d0106004456b80d1019e15b488841b9823e007c09d8083013602740088ad7041a2b3c0668ac902960f0c1348ae30372004e03181b7002609542b9426980c60524130c1b704aa0b4212ec11f003e04ec041809b013a004456b820d159e01440668ac900c60344067814b004e0094319863f0c861804571814904ba2b741e284cf010a19f433f87390cc21c0c27a844f0396078c56887871a95072e2cf8543070611441748ada823f020c06880cf004e047c56d83691a05047e00f813b01060834567811f15ca0cec7bd8ad2823f009c06680cf01a2020c00f813b01360834567856d05a602740088ad700a22b24031814b02d618040e5864315c60524042867f0e721c0c08f8add04bb16a41f941cb82760b3c2f0826f15a6072c56a416b8c7e09ec167411f82920ba426783830b3e444431985df09e2146c56f408380222b5c1068acf00a20334564814b003e02341dc825d0106047c0b58adb04c22b946bd83e107b62b7c5718add02922d6c75d8dac84c32b4419d826915a505ae1068acf04ba020c56883b9011a01440668ac900c6052c1ee83d707be2b8c56e8ae50292133c33f87031bb21d9208fc20d159e09740418ad1019a2b24068816b15b60f741eb83df15c6139c56e8ae50292133c2d0811f114105ae1308adf041a2b3c12e808315a20ee40088ad700a203345648063029604ec0b58ae507c20f6c5718add0292133c042867d0e7219846a5825505a218cc6d2416b83020ee40668ac90296006476e85650d5a306437a814902d62b8c17483d915b9098612e808315a20ee4046801115ae083456780cd1592052c00f83d11af60f4c56d8ae515c615940a48c1884bb146456f80ed159602947108ad2810703345648083037304f46b94083877208345678051019a2b24031814b0cfa19fc39d870301062b940dc83d715b6159412e859f0b81097601281e282d70ee4046816b067106e60668ac900c6052c1dc820d159e014433f87030106009408f81e282d70d2c02c411f95ba2b941dc80630296014433f87030cfa1cec2cf8e5d023e133c57183dd15b615942e0411f8772009c00c838307020ba4173839f15b62b641b0832881070ee401283df07c20f6c56d8ae315ba133c1748584802308345678051019a2b24031814b017e00940a38083037209f4346801107720f7c1f083db0cfe2b6c5718add0e06133c75f82e9054a05ac1c1401181060344067856d003e04ec04d827d0d1a020c0dc80cd1592051c1068acf01a2033c05f8027004a0b4c23d811f15ba0cf40f18cfb15a21334008411f804e020c23d82bb15b606e40668ac900c6052c0a3820d159e014406780d1003e04ec04d82d30cfe1c0c13e86dd0d1a02fc01282e905aa078c2ee8ad10c6618f41528d5b0582180408f82bd04c2097429984d10ea21a5c16c813885ab014409d859f0706133428986010b560b52289c63d08f2145223dc0830372033456480630296051c1068acf00a2009c06780d1003e04ec04d82d30cfe1c0c13e868d017e0094571851315ba133c75f82a515a2078c2d5859f0c020e0c1748adb08f61142289cac9067a0fce270839c867b01442cf85ad05ab1ad456842d385a62b8c1e483c515b62b742288da723810b4e09d82bb15b60ef456f82d307862b72169c407081e415c6e985c70c0211e428942bb88ee114213ec083037203345648147041a2b3c028806301a2033c0a58027010a09f457182bb077a0eec56d8add08ee160c71e42bb81060334564814700c6) (q (ReplayFast.packedGroup 6 0x11a42be85970a991d8e21285051ec2187c3b0c4db0901161e2c382848ebf14147b0861f0c921cee0ad82088e732e6c60f80fd17b511466038b4d025a1142330c6611402059c4204703884a14147b0861f0c923ef4380c15b01a51bce3708eec8dd73e5427b8e270a591b8623384db1d051b7e46289108daf3e5427b8e288d87171c6ac413b8bf217fc8ce40fb819e03ea05dc0bb027515de30685768d73029c8114389871246ca35bc28d16f91ad61e09152800b051c002433f87863c820d9c3a1036505661de815884f309e419f46058c561812285c61f0a151abe20e91928d57008c4a2423f847e4402302c60515391a8e8d590d288c30a7487243d787ae33f42308d0283bf13740ef46a1809234da340c5f71ecd19f625e85288cf308740e245af8a6a12342d7466182d205bc40b465d8a0a3d8c7e38e5486ab421c1aa465b856618fa321c0dd1701098e30982628a0f141c70845af8b5e34520e9c1af03a506560dd81948c7f08d462b40e9897a111a073c0e901ce197231ec53520fd04ee1ea813a8c73177c29445c382223e522e0c3071f9216be768871e8b570c1c20a80dd1dcd168e20f901f1b45161627d8fee8b07072435145778a7216ec2b445739c46138a2b6c6210502468c1424565898a10242634497a0da41ac514849714ed120e02591b688ff107c25784f71f2a38ac17684db08fd02e605c817888fb120c062847c801f0a0c142821d001d146610e81c68a27045c0b382b31a76392c8c144f58bee10fc126863089e7231c32c88e489e30dec66a85a289cf08dc83044d1846a1daa1f6c3bd07d911ee01983090dd601da0a7c14f0bf645b223ac4891f911146874877484bf30cc623825f17890fce233917e87bf15dc8b343c595e22f9a1c1c383078a224a1e9c299052624621e7ce1906810f2e00d802501c50f1e0458df2878b22441c182ff11110ee60258de287073d6c4484381815a01fa023c0471bc50d2630e8648841335c43244205840a0824608433f82be0874163433d85660ae44e2433b879e0e5219cc3c51d4904560338114863f0c1c83c42f98b4a1b5c15442e7818e0b2a16cce1906890b563bd862c85a710b42158cdc859f171c71942c1921a247a15ec61d0c2e167215dc38d1be90a962e3838d1bcd027e019809f025a3a8408e427d804a00640d3427ba16e154a135c5c70c8d09a62e58de484c33a14357425d8bf606941918560845f0c7c225422d8c563eca103cf43040e12942558a76842b08540f581ed18820e9c6214215842a07bc63e83a718fd085661c83a71875081e7a18207152d08361fe83b6840f3d0c24f8a7883bf057483e41cb8bee17fc14141b9812a07020dbc41d233106360ec918c83171324223416b893218b20a7c38d0b6d02c6058807c829717f42fa828082930efc0a786fa8277088475a4123899e299a076c0a71c0903461c38e3480b3060c74940398a3a13ca008c5751d65003e69e81c0801b016474a8e5a8017002c572800d15b60da47a5801d00b500360058ae500722b4c0c58d7515be14640768acb00222b1c09f804f077a040c5708377225235dc56c8acd069a003433c86f1029605ac56781c905f10036032879515a207246a4400b80722b4c0768acb00222b1c00590d515b635d456f8149159e0cec007400b9aea2b7c1e085b900722b4c0c5851901da2b2c0088ac7027e0da409d818d159e06dc032806700c62b4456e8ac919fa39dc22785630016003456b812304aa03420dbc3691aea2b7c1e0803915a6004456381b715c63a746da8ae0836f35d456f851907820044563804f00722b4c0c580ed159604fc33f873d06d214746b0839f036e2b7467e868119c106de6ba8adf22523aaa0c6c3690af640f474a818d067e0bdc1a38f5f038504ee0768acb00223d1201cc0ed1596400405a813b15ca00e402e413b9aea2b7c0768acb02761b0c0ef8adb19c62b7201cce3115b235d456f80ed15960da456d803919c62b8c67b8adc802300446ba8ade802300440768acb036e050c571847715b6338c32d8adc836f00440768acb027606dc5698e31016a40040e581df03722b94571846707b211dc5708cf7124e339c56641cb81da2b2c56e8ce303962b6a0dcc4e9036e2b4c7188ad901da2b2c80081b907c6004409d81df15ca081c1b4846b100a0bcc570852f207a0d4c443909b159d081e0db8ad31c622b6405a80ed159600e402e41df87b608547bd4011802236620e5c1b715a602d482541b781da004409d81b715b6072c56a8acb002204ec07a846b02122b820e5c36900ba3cfc079805b011a11cc135801d1a0506de0db8db315b106e60768acb002214742908e2d15c506de172834d077a062c28c8053002204ec07a844f066e1bc433c80631e2d060601f805a82d70ef41a68d5c82930ddc0768acb19c62b741de8f4100ba353402d814b15a6022c0468ad90036007437986f104020d340e0873b0e26454c2b186aa801f2b6c10080ed15960ef428c8149159e003c2b28acd1e221ab435386e10d8e17043b3822d0b3e2b5c6a78ad082930ddc0a486c70de2052e1de805d1a9a016c0458ad900360d3417281c10ac60ce20a4c0ed159608bc3b382db15ae2b541368dd6823f14f42b0411985d636e2068cef91b0100460088ac7003203b456581031a162b82041c6432165004e00c805a8023) (ReplayFast.packedGroup 6 0x260e4c18c3b1315292618386170b8e09d41358fef0562058c30181d704320b1c4738a490e821d24368872105523a342f88487086929267fe8533188216c2473c98313121dbe34187490e423cec39ac4871d1915462c889871482105c529855114aa0dec29c87351fde13a426987330eba169c0ec88e68e6b16e43b784f08aa3294c4de8a410b8e3fbc30181d71d8615443088a390efa1b6632c8a488aa3171c7f784e90c2e09ac0b182b1130e105c2a88b6d093a0aa429986d90b621cd48514b6d89d208cc74682a1090e0a14072846714721ca43b7c1171045180e6fa8bdd22911546158898712660b1c11a8219093a14cc8a4448d891a26cc32b8a2284eb35042e6861d0a8609d48c7449d8ea2384c36a83790552075c6fa449b8a6a08d43098550891b123424aca470cae26e2246c48d14ae31245188417060e180c4e189c11fd6126c24a849d18f91da629b837b082e0c1c5b68fc90ede1c7c1538fa28c07105c1838c7f06f614dc8468eef18fa13a43a087470b72191469287570c0641342d382a70ed131fe32b8a6098fb0dec73a4c49989228c65188657136931262e38c490c3a150c8c78d4104eb338461182749893295c18385c71892270c4df85af136e19543be89ba98930c1c2e386590cae293c52e877d0d061d2439086a31e7512364c3897f1306263418384171892262c1bd8c7d1312173477d848d09d234a263ec3070b5e260461cc61f187131264bf84170b8e123479d87191a4a19544c2877d130216bc4c48efb214a463a621c65712d1310611b8c230c0130ee183837b211a419473a4c3986f60c1c84690531ce912762dc877c891b25fc24e848d0efa2602611c5f7222e13646fd4c198c2214d46cd4c118cae202a603c0811bda011408f45a989f617ec2fa84df0b522f9a602c5590c01300e6e8860097f3185c25e8beb89f62d9405d8be789f619125eec54922b92f66263861f1d0638bc776452b89f614aa240c505090119c62e98ef883b726ec27d89c480eb00c40f6817f00ea19c40ed4685853a0a3c49c425f818a03d212bc68501e907e612f81f904ae2f1a184c2e506112b6e25280dd15b52f5e06184cd02392f162ff844a97732f64651845519552dfe18385ae96c3185451e421b8b6216dc10d91888277086409d47ad81ba1eb258dc2c5232d2c3e32a888695fb2bf45b0412f961e04bc0968b7e961f002c0958b1a95fb2c3c098812b15f92ece36081f085a31914168412382462f5a5cec49513da122c4f14ae595ca060226cc4d907b2445a5bec08f0599048e6508c9f195232946538c030742048a572c183007e164c5724b6d86f6403a03cc3bb07460fac6c4807896b712ec2264b2399a6112a57acf5f21f5216e889829ba1d61a3a148c29112ba216c14d892285230a44456828d14150a4614a829110e92bc65788af50fea0a5440c4af5851a0a6c4004af18f961f6c14887ce878b2bc41e28af5074e2faa58cc6470a290196032806719192c5e1e083f095cb45d40e04ae3818a361c07a447d9d9618642c8903b1cca10741508e0708f92b8629881570a51202625b8528900b110467a40bb8c9214ac05d85288fc3025c1ca47df881e17923c2c26d0d1d05163c2813d028a2ee23c2cb1917651dee66b8d4f05011d9e1ed914681af10b406b400d86d240f42bd8029001a022c0e0468d82b238dc71243cd80c61e1212dc77b0ece202212ccc3b164607ac62141f984b6096208dc80519e5033e01e91a081432db40054005973a1f7c0028e63014235dc65e40a1820e33e461140058fbe2e743f080cf04a62b8c5a5800502be45941638d97078e0fcc61181071979001626d8c05025e0304658814702361a340508c85000a343464940a189b630140318eb119ae344410d8c9318ca07e41e38cc1014201446118085020e0f3465e83f3197d046e26d8c051962051c6f7811b190a1d9c688821b0c96191c23c917e8fc31f7c26d8c05173a1f840958ae08fc31f7c07980f71bfa057c0a991970a5a32c4611877b10891f7e6b18ae5173a2d2c58b8c4904a6398c11d82391c4e30140978b5b192644ac64281ed0fba1f7c3f082b31d3e32c25adcb9d16962b9458b82530476389c602812f1cc631240f787dd0fbe1f846bc82b302aa32c258bcdb715cb2e745ee80fd18452b8e02280ab00f92b86079815318452b7e19f8da918392b76113819d04f52b6e1838fdb1ff92b661d98e59075d2b5e25d8ad59cce362c2264ad3811a025c0b94ad18a6a3baa2edc2c30bb52b3e1e78588959b35d41db4acb822e34ec28f904e959305a424f8d30958f1dac54ecbf50d6d03560938125025203540138097068612120aec15d0249299e32c89a29353196451f498f8b2e26ea362c94b0d8a35924a2c999131d249e0aa91969223055410448c585661fca450cfc10599224e27f8774912317f42fd80ef01ad21060eb8b42900b443c5f74803895a26d23f9c117082e34ac8c1421d83960874340477b8fe61d9e3b3877b10351e1e32790668ef70ae43fa4775962e2fe23b6c6450c92386c05d8ecc8ed70acc8c14767856a0acc401473b8a0a3d8430f864905f61cea3b0c619084a3e5427b84b70ec11d960698d1f02411c0e01d91290afb0dcc1db44698ac2047c8af42fb8c4e10942828d591ec2192438182c50ec6137c1ed84db05f616a40908e6b004a))) (q (q (ReplayFast.packedGroup 6 0x59c854476d883e45aa3b5c1d91c851d860b1903f058d16a628285a8874b0e943aec75d07460e845a3475d996a0e9c5a443a5969632ec1d28cb68ea3140c32446f3a242465c165428f91d222e4470853505660a3a35bc61701763fba341c2b30ed62fd431f465f84ae0a222c2c5fb0bfe2b3a25bc0af00fd126e29a848980e62b7217cc19d17e2089c84842a78a1e02348018c0e854b1d643a742338c2e13fc25b876c833f152482f413385f208cc09989b5033e1d843b7419f826626d417c8233054a067c3b742a5936a12543b7413384661bcc09982a504660be4153819f0b0a197c2c8849b0912105432c89c110d226fc29b8feb05fa231c0ec819d17e21d043a587570d82169c0fa83791e65197e11982a505f204cc153819f0ea216164dd8a4d0b22292c44385eb11c9067e30b850709f62fac324893d1df613cc8b58475085610b42018ff30d6e3df40aa8e3b0c5e0edc340819f065513ce0ad8121085a1d9223ac4fb22d6436427142a782660a9411982f9092a0aec2c882a708ea126e32c89b688eb13cc32c89b310d226fc23a8f9f17e10a9e51b8a1b2126292c20a868309361d2449887211d1a121c7e44133854a0be411989bd0db2208c4de861709f6161424a876117d63bec2dc8a551472121c52984150a7218440b380dd086e1c7c38c87230eba197c34e8133054e16923b8c415091240223a8c659136626dc4e08f8121610be611982f90a0213ec77d8ff10b52131a15dc5c7071a0aec79181930bea1ca610c826a85f30be451846f38a0a3bec2d446e39eca01fc05785e48d9733f42c442f985f21402332c5c71b9219142fb85f50c421384747914885f30a9411984fb1df616a417c8a568b53187c379876285f313ec77d849505f218842638bea85f3135417c89b3138626dc5bf89be85f3195c51e893914c2105415982f889ab231c32b88ea892b171c27d8be70b5237242fb862122923a3c8b5428f846a0a3c30a8664851f08d41478c5685f314dc0ec82f8891b39bc86442a5930e1ca4119848d12fa25a44bf89370c2e141c27d840317d624f479882a51fe62024243898b02aa260471d841521160eda246c96912fe24dc30b858517d6171c24384b7131642c44c042e19b2241dc5f84233892a08cc4bf8a2b136a220440e8591145a185c46f81670532089c5f885eb0e9628bc371826b05620b8213dc53504f508ce1198495130626a424684d513762b2440544d58b220e2c20b84d1022e134c32c88e517e217ac3a08a4d1a4a171c83184d489a7196444344d18cb220821dcc535046a184c0d78d2120ca36ba1c5c659149509ee11a86131b361daa119c8e70466125470185910c2e450c20184d304f626e4471881f1486221429a85eb033a2b7452280710b8e0e2c46e826b076e3fbc2f2816306560ee43b88125009a2bf213dc59109a23a34243827b118e26fc434880b17e23e7c3d5427b882e1b2c3a8827b12a220923a8c9510fa109ee29a840304f51b2e4a887e289a3105c2c884030d6e13a426889bf12323c7440544d190a2134449a88c510491ade30b8f3112223fca268c4170a6a287411a861309a21d4436586d50d6e1dac08b87d0943b14d43fb8859022e2fc456e874100e2349482c83b290a31f8c47488511172222608b8ac689a729044de882314a6222408b8ac709a624ca473c233092a261c4b48591131214d420188c110c606741138bf115ba1d2c03886b3076e334417e88e7121126a64d489b8930725a449bc659130909ee0ce822717e209ec3a480710e4239ec1db492f830a452246ec5f90bfa08e41358d1b229121fe29c8b14892b28c424a850083c7078c5fb82190c8d140628089c30cb2293a280c6570caa26ea24ac72904660af452b875b090e140424a475b88063fc42988385015a373c56c8733803a33ea280c41708061cd408b85011382231c24e89190c42450c78180710f56037473f4501822e105c201865711d629840ec850109d20e1426a80710e663bf435f82df03e5140677d8a5d0bd6223215ec4030b8e0e2c3be85e50eb614041a0859d057a209e2a18c4a8eb7171c2968dc90c8a188474f474586f2464239acc11104d1ca6621898c8aa3397c8c144f18aa23b3a24ec2350a6e076476982af0b721b543be87510c2a26da246c6d913790be611a82a905f21b542dc87510efa2d82119c48d046625f450e89b3093a2884278887f11ba17ae5f8819d044e15465d9874a89e3164450f44d382ce1cd4698449d8c2e171c1358fef0663180c10c819318464612119c48d0aa2289c5158233145e134c4bf89b5093a106451285e908260dec27885371fde16e486586590eb628a43a283311f4113c627f876e893b1274269c591145912761bd8881093a13a426987310e7e2fc446f449d8a6e3fbc2dc893709e108ce4bf89b5144e185c2e3827504d63fbc51681630c06086476182c70466106449742338a6a171c7f784e90c2e09ac158849d046617ac74682a1090e0a140728467144a1ca449bc117103912762e3849d0c2224be512877d0edf19645144551891a154452489830ede24bc2c88a42925f29244c1876f137229144978413082a28d449b8659147e12dc7464937937224dc27f89a8926f26e430b8f310412057c75189a8925f0c1c24d892f0e6a40223b7c30718761dbc2c88a5a8edf105c24d876f126d) (ReplayFast.packedGroup 6 0x180417884410f3d24c618d8eda925b107476c86af01be42b242cc8591191244e25d840920f6234c2948ad31b95244618a84c88a8b151482f490981222df2474c62b090e111c35145c38b860aba473c5ff215608be11c84d1045e43da472c4870a62081a471c4fb0a4e450218dc31b061a13446698ed688431114226842109a123862558a929047112c0d2882291bf12d405d48d3897639e4367841f1fba208418683969183009c1cb486390c6279245ec111026922e618a83b682bf057c324488b917a244a442c31b061a43da441c94113aa0acc4c94881a1da236a14ad10710fa0a544954875822e349a431c8cb12da06344f0485992d606344e84049809200aa428c6570c9e24aa24ec23509391eee03987ba8e131c241d548258caa2aca411c1a319a5208632d8e72903f13ec38086488fef234c504818d12e51f464698a0903b225ca3ddc0dd00150c961928cac8db70314706455d8aba1b6a3b7c6570caa2342064c0c901c51d963e78861022e21c23b0cb0d1fbd0b0e16185d10d1d1d7e29f854109a1052e2fa85fd0bf6003c06280f5012a057c0a547518cae40947cb4735812e0f847e144fd89fa14b2396c40f07f63802393cec321d616ca0a5c5410382052a36dc43d0c011b6666e853f09cd046e29f811a880f101c1fb809a8dab03d414146cd9a3a0322365c621058a1d4235bc6571f051aae14f829d10e91a16014801d034d1a0e7a983d90cb519f6736917d1ea5196e20f8f508c7f022483444e3883e18021fcc3f9081a026a216c42b085a0e5c71384e28c07007435545f38c9e195c43e44d181c213422d3ce510135011e1d78047076516062fd85810909135e691853089ab1abc25783291c29134e0638126817713fc05d44d181be00aa23ec0c5050908fe11f9114884f109c85643b981720b8485f438b895e385219ec64f05790be61c985b085c3193c05c82bd8cae2712153c2a712320a9c19e8968854f25141598999127509ee3658e3483b708d4099c1d9057903a676081e6817304cc0ed8617017203a420f85f30b463a3415082370966398c2c880df01ea003a074c1db026602e4074863f1d1a12cc2c8827b054e25a44db89b9137e21a44dd88c705c2202a153c38b126d09ee30b85c71d9209ac7f782c505860a9a05cc63f03b6185c099827b083e17cc3af85a301f216448a880b9137e21a448c90d1118e06bc0ce8bc0817304cc0ed861704f61d7c2c8863f01d217cc2d180b905f20aec1c5c4d30cb2239452585eb14990be60ed861701d204cc13d85f305f21d7c07c8507083e05dc268876509a613948af83d31ef2180412185a685f308242e3826b058e022c10990ef0bc902e607c8969130a242443188c113020674113816f01d62edc05c8bc284f7076c074863f13060be4301827b09a226e41c5891885f3076c099850b051f12cc23e427b9306180c268827b0cb2292c51f83b9126103a609981db097a3a3431f81db0266164417c8bf906ba0a3c074827b101626e44df83b912310a3e26a850317f212f4201875b0a62171c72685e481d3076c31f8133097a164417c8ce917f20d7426b827b049a076c09984bd19d20a2c2c8835d01d2113420982fd051e19f40ce82271dc613c43a08a3b0d92196a13dc7d1110a045c13d467d8fee24d442c892d12b6122217cc9691212218c46082f9131118fe4de86d903b604cc25e8ce90542076c09984bd137a1adc41146039df61d846a045f38a123cc40ad8f528b4f19643b7438b822e0e2c1dc827a89e7143c104438b871626fa1dcc117158e0ee420c89b684f721a442c88831116106413d44d78c2e171c1358fef02c60b1c10c860289a3134440544d59fde177c33e449d83b23e3a16ac11708321a0a15ec37b0832045c7d784d6855b0f741e741db83b6140213ac72d09ad076e39a8a5702660d740ed89c311d6263451e8167103e09d43428621104a0ab420f916b09f617ca156ca610c42450c52384190d06288c20182ac84eb04cc39a898d103e0d7451e88eb04ea125420f916b09f6127477d89390c4213ca13ac1330e6a263440f89c302ce0d7451e88eb148e106413a8a61093a1a0c49c8a230c42100c8a182ad9e0601c42d384e91df909d6099835d147a291c20c898d13860af441282750c42297413d893883b7295c39a813306ba145c31984d505aa0a5c410829d0c4226dc4b4882509321824156841f03b645ac2f9cefb09e713cc32442ad9382076431091431372045c20c8683055a26cc39384031e0601c42d384e908b6040477e45a78c4219247f982c51b990b56099835d14ae135428b86330cae26dc4b484990c1217cc24a81db1382395429b81d906f20b542d345f382660d7439a8a570cae26dc304849912d213544dc8117083217cc31f89c10f76076431090c9055b1b4c84c82b105591a0e66a8b5c8be704cc1ae89b7137210644b485c7057a209413a85f50c4226fc2d989190a6a075c11a86db0be518fe26a849d8d0608d428b8633138214dc24e81d91da6106415785b913721b540ed86cd0c960ac431f48258b8e125415e833184d60cc432248218d0a24623ddc7bb1231207e08881170eda291a404c7410eae42123ddc65712711ade099880906ba261c3dd8a391266290435b82350566106408b84e91a5902ee05d86449013107c739916b09f638a23b7ca371262)) (q (ReplayFast.packedGroup 6 0x205687c85b08c97175c32547f392ae210c3f98aa28903120454345ab9206212c55e8a9f151616ac539480b9512127c55a47f7893212ac53447ad8c463d3c2c447a99afe009c1cd479d888645122dfc5bf1161109e59d842700551e665d6911d17510cae013832a829714ec0a541b18346157c0d847818b8a209a2e1c5c310b91dde2a085608edb45541ca43df842e0f7c8a5476598ee31d41a68c788e672d0c8a5859c8def3d54037c5b30b6a01bc6e846d38096032235dc64f11191ac64258a8b135e1fcc5564663804e0074071465d8af20f3a30ace911d663fba2e1c0eb113d16fe44a837b114516f61818fdb1de115de0ec88f28903211c4d3895d0fe62a9223fce89082a185411a887e88b710247338ae11c9910163108bea87b746441ce8cfb15a63fca1a4c47f07150cce365862109f62f9c2b983db072e11d40138120855f18845f342a988060e147f8410d883e043417684e4852f3a647a790de8523181c30489e884cf39cc4888e6c84cb273418389da845312ac25289da83e735f403e84050a6107c610f864683d32f1412941d3884a187c24041d1938e3cec4e5413b8bf22fdc09d8646836f0c7441141b1834a2c8a0cdc82d10660cd440e419986f63f92086c41f220a3d4a031c10d00c6129480e819900c612ac32b810d0c5628041ae8d6c8333018c24c85bf021b018c0868499095a12ac32b879d123e2464490881f10a1043632b819900c6129425589db0c56275c14b84871f0a1df430f84ff1e7a142c8b38beb1fe204320ccc6570332018c25584ad0932263c0cd835d1dc20cf20cdc597136d066632b8063095a0b840cc907b22c6055c6bc419980c612b4170849909560a5c243862b1f52279c30f850b083a37ac4e6865d13e20e641bd88d112e203a40ec82a3190504ae1838c7c821b0a8c1cc82a880c7018c89f865700c60a5c305862d0ef21c6c369881712ee04344f087ad0f5627ac4fb8f891f2a04443279183218a285a086c12b00c625dc11a88d7102e21e414b860b0c5a1ddc36487790da618ac1518199021a433c13382650c9e06bc1588a171a82283a0ccc0631f1104ae03188d7102e21e414b860b0c5a1de438d874314123b8c0ce86550aa60bf450085ed02560e2c3d489e08257018c46b88791412067414b860b0c5a1de43a185530bda2fc45078977046a1ddc39286c9219e27ac132845b0c9e0ac42748349142d018e32b80630fea215c14f88b70caa24840958923120e0764428858b124a181c29c862d0ef21dfc35d871b0eb21bdc2d285b90efa247c3d6891d0332088c2f2859707c6391448c419983b207c40f9819700e61d7c48d412b833a3b3c42887470efe18b430390411e7a2492087c53b0f31018e32b82910b16043c14b860b0c5a1de438d82910e66256c3bf87530aee04ac369806310c603743d5864f086e27ec440897b0be2170a087c29112b6162c03184ff0c3e1df410489270bbe1cba031c2970c1618b43bc871b0f02198c148873312b61dfc3a985770256018c46388cb01ba1eac3d6843b021e233c46682ff02ca13dc7f988c8825718ac151829705221ccc4ad87650c1618b43bf87530aee1ddc36487790da61db4086858b00c50436257838b06ba06dc6f6885900e62d32031c2910e661d9430582970c5a1dfc3a9895b0aee1e0433187770d921ac43bc86d300c646544ba89e9046a03ac157810b02560432031c60b0a7206c40d7907f0ad616f402987f706660cd40e981d112de08a40cc819b03d208d403182ae8fef25a4868823504cd1db645f82350fee23340758267035e162c46a47658c56182c14b862d0efe1d4c4ad85770ef21c6c3698793109e1d9443687ab0f5a21c443785f309f602ec2c58bd88ecb218411a818d03b20abc43e81110eda1d922bbc80b0f9e15dc2c588148aef14e40d7907f0aee15ac2dc881b066a1df4406495b852e182c316893d0efe1d4c35886550b1627fc29c907f03a616e411189459aea179249ec65510e524ce18990f68fef3bcc76c47d18036016a399c59705210aa643689df126606bc63142918c1618ac39982910c5a1de4369893d0cae204c4b987d10fee08d415482af141a0ac4088811713e645ac27d8dc6928306bc609493da0221cce32b860b052e18b43bc87430eb23b3c77782fd0caa251449e8941187a100c8c883792196390c2dc85e51aae02bc3278e4d00fa22047f991410e6524f630582970c5a1de43a18ecf0caa251477782fd15ae24f46b18c3c927b0b8449e90cd033a23224a2c8d1033a21ca4a0c941033a232c24688c8928321b4246886a927b21ac8668868926f03747ed46cd8d9a038a499c9c706f6276242cc85913a916fe32b89ea836314e42df81b08ebf39847b8875f1e59237e0eb81f48ffb1ff43fa483d907a059c7da89fc845f17fc117481f8c3e237a08dc53b023516062fa85808177187c05d40a981522c5a01cc3bf00710cb60c1832c814f029c4994171814e05c2402c5f9103d0bbe0ad812484ef0bbc40241138172296207dc27701f5039e02780e680c7018c08943d785e60f5a2c1c1fd0b0504560298114926b029479240ed828603b201cc14300710cb600d832c92670ef46f44171828605c241ec81302de20f23fec16f0ff91d4632787509007129440146838cb60e5c04b8e810d05207e2ff881f22d519f604b867c8f3f) (ReplayFast.packedGroup 6 0x266c5ae8a8e8b9f126454a42d5952e268c5518ab710860b5453641b18546094c0d881770b9e1314103876910f3018c8718643973e190c4d947698b8e0e3c13e8685118201bc1fbc3ff0b3901be2f28d6b1d620edc026806e871f171c0d1853d22960fdc1c788788b9f0a8c3b489c100c6438c0c5827d024e270c2ce8dc5125e173c1ce49c380c605dc7f4852712be409a0c5c1a3034a2c8c6698319031527063b485c7118206dc2ce892f8b120ffc6b585e49183248c19d85f5125d1da661b868484eb165c263875a836306c4151825313861a120d8c2a304a627040d889cb0b3a273403188c11fd209d43b4884a939b1d6c1b683da93970a8c12989c38b2e06020d8c2a304a606c42ce8db720f527061518253138214f42a581a7009a011461e833a93830a8c129892f07ef0cec1fb91491f3234424ded14d120506c615181b104a526e6541830714d9264e1bd8c208a2726bc22c884b0a262ab24c4c99d20de245a4b9c41f04ce2bfc81684d08f5727c440889db13fa3fd43d54813907a27cc40989731a6227724c0c9f11672276a4aecf050765218e4318653066a27b2475cc3f14c5071e11c81c711cd230646089e2808f100402347a19416269c55d8a8712ba260455e90150c2608d47c841c7838e1e822a8c3db187a171c81587df00f90e561ca85608903282c4c98480856722ec46187f111b223ac47988f711f20acc68b81170aa1242e4c4890a83e712ec73e8315097607cc10649b7942a212c4d78aad12a22a2a394c9850e5225c24dac77d1bfe13fc2e882c702aa3fca321c207098a405c48f8643204d14ae5f584fb0a5617dc3ba815109c126ce40c80dd13c51466103851893530cd446649a5a18e3e124cccfd1060242fa3b6c76d102911a6234856100d6395a099c133135525c62e3897104d5264e4d382b312b9146628c81f10e923e1c3908d151dd126064c0895c931f29bc55e89a7108e257455288ff03b62a62099c84915362aa453881331201260655e89a7092223fa0bac17513011a4e53789a7108e25745588aa511fe01cc349465b8d063c2432d498d8c420a0c70686488f4b1f143c887a70f361ef43d287c08b57149c2d5897a8f432d8c8de87910f4e2b9c3d048d3960e2dac00548c1928e29ec53c8a89150e265c460905d046a3062460c947151623cc24889968a333f541838f8683e3155475685351581071e0e3851903e1205e0bb88d9103224a44e989ed117201cc57445ab903a05dc813891f00e62bec8188659022e268a2b2c495085a14ac2b29140885b13ec569842d08ea137c4608e2684eb1eec0b388170b5629ec4798a65132e41741bd811700e609d23b4c8171002212441588471072201c41d8613091e1da240bc0dd001625ec03988168a4f236440c892913a627b44bc89f903b62852292c5250a4d1eee46c881913a61eec4f1467d9cda13ec469867c931717dc8b54989950e127c55849759bfa25d233ec67d1ca9261e7df852c930b33646a7864693072ac455b8a83209240224c0ccf10a4d25fe0aa864892fb39b4739836d099119360f08d1b012a02642ec8b190c9925ee46c88c311761fc428988f892ef18046e991b088e302240904429885211c44bacd530c911f86092815b19d9175e68d8219058e00a43f0438f871e175c2d849719be219124b7c4410c0125ae0508b82872b0bc479a421b8bfe17e410d82ed100a0e548c380970411192e1ca91870c95256e202875a92b31b2c727494f80fa02bc48d490d8c9e195c48642298cae08a24a4c4092359099631586550cae3e1c4d689e704ca16bc4ff45bd81b216f2499c62b0c9e195c7d98d6d06f627522decfa71f0e16f44d6492784d216ca414c2ff060620a2492c5fb0cde44e426d8e0d09c119be7d2913509c10be6037806d1ba20be4015433b8b8e0cec49185e50bea44ac8a443f78b8e100c1fb8879229217d4135866f0c8921e66888d1b012a143c6e4433b92460cec43c48d781be038401582f111ad243625289e4912711c43ba47e98d96224a0b7c16f0fd102c61878f0901620ed20e9caff121902c605883ae82bf141430f81d302be08223b1c763096216a2198c5c70c3e1b0c19849238b8e0cc2338c4fb0ce11fa60b387e8923f05bc0b38842921f0e2c7c248c99192243c8e1416982d222e40b78842923743cc3ef4911881212ec481490d9ba2138a45cc169103116261ff88b88b0b012c021820c87c3443424c82c087bb0f8428a43d18bf617dc2c2858907ba2b4c1e8852c92172a1c55289a7108e25445054907954203ac4b348bf805222fa205c40b0a611ce639c8907020a04045af490796f203fc5df490395c205cc298482381c2208a46bc0e122ad0c8e1918932903f207c22548d59f8a23546628351198523561a78353199119f681c91710cfa3de20f6cc89189a07b45a748cd8a6a159c74385528aef2a2c2bb89969193269450282b312b122fe2a488148583253c16082b9121a25ba45bca110ca62b0a431c33d21790af615e864f21791a4e08b869290c321844318a8690ff3f4c32988d900e6274a15bc94921c20ad415b890a90f317d440a41138226194c4de486385fe0c0c537486186020c0c53248598f3607643d34857823e129c10d416982d2059c501482399a624c240fc5fb2372334a40ec82b102f264449f8a6b0a26274a15ec2bd14c5))))) (q (q (q (ReplayFast.packedGroup 6 0x25f411ac5931de508be00b8efb1a82058c163808b12220172095c895114622b4458812b1135086e4ce89af134e268c4cb8771132107ce20b8415106d06c60d889e282eb05d44d141c782da22e20baca03154622a43218842824f299c4bc4017824e005c2ff81f30436018c11a8175071244ec117883e82eb005c2fc812703e6086c11a806310f205d412381c6846b086c03181f3024e005c2fc88052286100c701875b048e3c0c243852511ce01c47f987a1046a13a40ef89b70a3214dc56e41f3824e005c2fc81f30436018c1208507107e018c11d85ff23623de412190e3075909060f981270d2507ce0938017100a086c031898f0a4e076c0ef82f9044e0674278849a824f005c0938245047608e42fe85f90bfe15841908311094e43dc67f806b011e380c27284f2824f005c1228127002e08ec2fe85ff11ba07cc2b0824123620bb47f1424180c613ac29341f380c617f42b0832315fe1e92093c0170476201409381f3048209247f4821b00c61e940ed852719ba06dc61b84610b2e12dc35184c71d89086e46e801683e7005c40285fd03e6018c3d281db0a4e165c0db85610646142425b41f38bfa086c08f40d79bbe0c8c08f401781ae07cc1c78411085a08d400b82bb0fee20e200bc38f0822005c41280d703e610b422d8235941621ec11a89e288b740d443a83ac885b018c15d826488230e3c0f980d7104a005c06c839100c620e421684110712165c1a2887509823a9c2168063197219642808ab5066a2a5a216c063140624a450889ed12f2278c23f8a148823018c41c887500c6466c41c90270822089c7ea865900e6255c55a8b3d035e3dbc593441180c6258a1c8c2bb07210e3e0f980d7104a005c8b4817704ea0e3c80990e312c60eb415d825108221fdc0ce88b91811104687181771602170c5de43ad92c605dc8b4919b1faa205c813891f00e62c4a1c7c017104a035c0f9827522d2038406f80630b8e16c433281d30316190432b8655202221cc4688921033a07e213ac5971de507ce06b827503e621e434941f384ea035c00b80d903e60e3c03185971d4e40c47c38d350e321c8c692869d09d6280c40c8acb12f10be60318965142a0be4425438f8a7a10441c7811f22920eb47cc83cb03c107ce06b81f3002d09d606b801703e609443af859d04cf358c2c441f389a603648cd867d00c616aa06bc275002e035c27d81f309f6032c2b280e30b0a16720f9d1630b39035e13a801701ae198c2ce81f3139a10242e385850bca15441b6845a83e7209406b80170796198c06c919b0676099a06bc275002e038406b81f30b39035e4128275002e03648cd826712463b242e384110bee17d42ce88230b663b6c01480d6836306c441a41b7836e236213ac017085a09443af83cb08d209d427d852b0196131c07183fd062e4082234c75f0a7a047c40a8317075a131c2988ae11206171c72687de885b209400b80d92336125413384fb085a1594065852b122a0384128879d08d1099e03190e3103a149c0ed897b188a144c11388c51ede083c2eb81d904ce201a2ebcb310bae320a462cc91167a175e1bd883a892b005c29e8495082245242eb8dc9230e094408f4825849a005a2e7c62d0ef21d0c0ce8bf11d9e2092255c5cf11c2067424cc4ab093223d2444c4ab0932227243cc6f710f1126e4d588071322126c4bc48479562211c0b68a0a83e3067444481f0907720ec0398a6a91770cbc5ae488997e23d62205cd8b081601523fbc0630fee258a43cc0631f0e20e44d684eb046b08d446c4875851a42020edc1db10a5212628c887a907f3e1c4b189ad10721fdc11ac929142227b44bc82350c2614d47ff8bf08fef19644d187f7156d16c60e18217031e4522208c5c71bea16c42fa87288723171c29e914b1cba20041c884109073018c81b441181163e642cb84109003344482d81e089d7018c27547fd89e2299a3fbcab50bd62ac237bc5c70b3a0ffc2f290031aae143c6e482131c391a4e33e80630a4e1a4c32c87688cfb171c49185f5229216c42eb8dc907b245742878029012a0782325c537033a089c2788489132113ae275902714ce1964551864392ae222455a44eb914622a444f84eb0a31076e45188b10fb6227c42e886503b6225217cc2f9135d1466451889b0fb6217446288648a13416c88f81c3026512de41d882b1072201c4248801109641741bd86110fed04ce0ef82270362099c25b823505f2124454e8132896f24e449f894d12a6259417f848b10e90be655688891581099e4d58917134226444d781af06f601cc62d84b7165d077e42981b79176240446187f1111223e20d8ca7b128e2a2444d8889132d035e2eb864a802f005c0d882a304a6065c0db817701ae077c03190e320260be413384c5040e190a17cc06312fa14620efc27d02ee3da42e382bb0cca3fa428481210316407c26282070ffa2c34578418b84fa1bda06bc253036e05dc0d181a50316131410388792216171c33282f922fe077c06b41b789f606dc13e867d08063fcc4718e27131519f624a867d0ac906de29584fb05a6137c41f81b7125f165c263483f892a10b42b28f7907f645023fec177169a319c5cf8c25160204c43fe81af107d23f62af8e6c802f005c460c08700a91fde29c849c8ed30b5447e45cf91c219542e78ecf0e821d5c3fb849911ea) (q (ReplayFast.packedGroup 6 0x8dc31080130bf6061c20282cb04960be61ca85610b2e344a165c187063e113212ec01304ba08362cb805a830f061c8148187002e0b2c009820d0d0a09f417c8399085e173415743998d0a17ec0c9841f087a469c1ed42f98596083413e8685030e004c00b82f9085e19c419942f9859612ec0c0420d8b16061e17c82cb002617ec0c98017030e131c1b683990d0a09f42179149041a0cca1ccc0130596061c49743918bf608dc11f821d0381061e00b8621046e108c25d859d03460b0c0e0818685970e44264859305950e4616580170026398c1cc8017097635042e6826d07a10e3e6b1857c85970b2c17cc37709910b664778a7114e622544e985eb13210a463b786550cae404414885cf10e50b2e009838f05f20aee25d859c8027005c15d862100260b2c1618efb1a82173416283810a0e44ec2038f7b0bc90b2e16c8017080a08dc31086010576150c3ad80128577004c16580bd9ac616741b88acc81330aec37b4013802e08dc04c8e990c4218042a180bd05863bec6a08fe3058a0e048d8859300250e061c0850f0462024c607433b810201fc00c8470817b0b6400b80990d96176c3ba80bd0b9a164c3ef805c81330b2c04c80170c4208dc13e82c31a86061e125911481330b2c00b82370c42180419d8d1d0132457c4bb91b109ba191204cc017046e188430082cb05b2111c19d8187040e05dc3f083910a9a007404c4391802e18843f082d9088e061c1038177003602660408b0d01320b2c0c382d9088e0cec04082070326015405a8b251eae1f9c3f58feb0fdd0cee00b82cb058608dc31086010a96152419d913b04d6141c16282739ef609020c3c2d90596005c11b86210c0210141398187072109ce16c80170d96101416582370c42180473187750586248c05e8d1d01ea0ebc1398f1e875f17941d6c4090b3908361fe80170d96188411b83af227a08341619143013638ec0579141048210042f243998b26131a1c8c6850676153216cc2d9071f0ddc26343818112410a190c0170f0a398a16cc2d91e52132216cc4bb2252112a167c57f21d50b2e00b82370c42180474b854110b6005c11b86210c02156c1908017046e188430082cf088e081c0bb853f0a7a3a5c2a7819304aa0e0401a859705b2358c02e8d7500b60edc044808d016a179400c8fe3164a25dc16580f50a1e2c3464a81230fc607243b2403582ee2c045c08c0d182a00d460b4381802e08dc3108c0486430b3c1904361a226191a05ed12f1c9a02f429843218b2e080e76a8d750a6106861c08f650a6100d6101803503410c7e0208cef22f10c463d187a4859f005c11b86210c0215642ad8eaf125d064e0c9827b802e18844c2419399ae005c3108237059e17ec0c981851a22346c04a865e83270c4400b82cf063e09ec16182bb0cca171c26c819284f7005c16785fb19ae18843268025005210bc22680170c420c842e9882706c209ea190c0170c42167473e8922863f005c18882cf0c420c7c5f5841f07210c7e2fd80170c4208dc3268025072a39844914311802e0b3c188841f098a1b2c15784fb0b5a15ca188c017059e0c442fd8cd70c4219340128029085e005c310831f0ba6209c1b3827a863f005c310859d09761bdc491431180da005c31082f9030a0b4c32642f98bf6158421e836d098d0b3e31091852312176434742b3853a44ca158c889113e124c4544245908e282c54c88ff044e2eea120c5c70bca0fe42ce422f833a282a10dc8091d9d07ce4e9831f13c507c617f833516b1071e4e98a1506f627e20dbc1871c3d06c65418ab1156e2a5c4dc90b882eb22ec0f840db94e62a2c55e8aad220641ca00ac0db002905b610d8991132e26844d38c39135d058e039837b1fd9005e00b873b002e058c79e82411a823bec28682c704322d0c03182b109d2187c0938f87036e1fca0b1c241002e187c0f980630362058c4da817702ea05b40dbc06321c60a8c3f081c682db438c1518979100e09140b680dd03860f2c5bb416383e6018c87182a3002e187c3f0850b0732058c0bb822e82c707cc00b850b0732018c87182a30482187c3be8dff09fe1e0c8b380890566018c3f0872900fe058c17c81b703b2320c6008b31190e133c41d42b3932226ac4328917134226bc0d7837b18c507ce00b861f12e20b3c2e381f3042608648a583f70bc9090600b82410a0a3bec3b14241802e187c3f0835d04823bec6a0858b0a1a0a8c16382191686018c87189ad12c6049c0e382499152280c55b819d044e1ff2121c613035e3fec5f84241802e107430f91510fc20d741518177048237ac394824300c6438c0ba81c7048b25e44d58865122e201c0b689408487171c3994241802e0d740bb82a3083a187c3f081f300c61ea4871822f82ea071c4bc8991100e26844d7816d1325071e7eb8177038e2fcc08b902e83e7187c4914163915e217443288b11136228c2df88530c2614e420b849c813307cc4168419105d005e04c80170c3a1ca45a1858b02c63e1c2c98063135a3a9c1dc83031f4e3bbc29b8b670e8217c420a86d11312253447b849113d9058e6a08efb0c3a1ca45a180630b160ac427484fb090221240b1859315220ee41178241033a089c76784f10e9226744cb87211f1909064798303056508be4f18b9d16cd058e35884588133005c6a08efb02c60b1c04c822f0a1e) (ReplayFast.packedGroup 6 0x4524731826d1bfe3f2c22f8085080e0452032c017006a0b0c0e087770b2e44a2023c0350026005c31082371dee10740c782cf06c100d601a8251008e00d400b8621046e09340bd8284808f01940238035002601a46f5859c80d3005c31082370026107477b8245088a01a417880210a9901a60708621046e235c01483710651019600b801306ba011c3b1803501c2037c11b8ef70ebe08fa023c01700260b0c58d803501b2188411b819f1d92171c361877d0c8a13a403283cb036209048958df522920de4299804722b208a4485880b206e04ac5f8404780d2242c0a38047033a40da034c6570caa2602032c2371dee152c26840478236236201ac099002e004c3108237006a065c02382fb00ca1a14034806f036e104c058890b01b64564124849f1f0d036e4db8ecf0e923e1c390843713661964124811a816308a40a7406f802e004c13e8b1b05860cc476485c7080e01ba034c0170fd2004a032c013002e2c6c02382fb024a00d404c8193010e05cc76680650f4e1efc3c887c115921f0a032c0690f1e01945864047802e0b0c01a8d11032e004c58d80990c4208dc243804704fa1a1409080b101b606dc212845f0c8a16e40a7890b136e049c10d903103b2048c46c414f8cae204c32a8fa70a6e1eaa06dc4870026005c31083310b8e053c6fa91490c8a0de429984e901b6242c0a3c55302573e1c8188741082e199a08dc12311f1036e32b86550f55011e04c826b0026005c17d803500261df42e380170326380c0c340358026142c00b80990e7600d402387e9010a036c2ce83ff022b358c78140db802e004c01a8b1b0a160b0c7648272810b004c198827b188a02148ac82291216092406d85b90dc619643dd40db825605b406d819d0137076410d4085822a0212023c0350026005c39d850b05862c6c04c8621046e046c02384cb07fe026c78590b481370ffc7648241013602bc1b683b6808f1df425a84030b8e011a08dc487013200d4009873b066202c408a890b136e049c81b82d91306196446c817513f1045632a90111f4e195c468893d0a6e06743d540b1896a167201ac0350b2e02c4894811e8163005c009873b0a16188411b8f0b1ac63c0c1b583b4806b005c009873b0662447c04c82c3100209943f48065006a02164db817702d22e0460b8c2f0aee02c406e81d90fe101962cb8b10806b004c00b873b04ca1fa458d81251cc600d4137859702ee046c2b08ded0ec100d62cb80170026398c3108237051210a4884853f0c8e1cec198911f01320b0c400905b04ca153c58d81250cae00d43c68e4e806b005c0098e630c4208dc1448429221214cc32385b90c921fa468280ef00ca095401a8177051618cc043809d005600b408a8661028e181c316877f0ea615a40bf80b7010905fe62985e103923272042c1410109051e4e789df137e27d482889fe810b181c316877f0ea615a42b38051035a0afc36e8085077a0f0c66741159702305c6178bfd185230341028c2d02fe03040a3811484cb0264132826b8b2e132a132c01700262c6c310826504d5048e461812311e509ae27f8173130d099627f840f016614b20c9c2370db2064c27342599a9a0e3a122c4b10b39064e310889101de049416282888133004c00b841d046e3bdc853844b0ab21672009c01304a2005c16180130c4208dc04c86630796064c0e081e1168615c42c98601098e1a8c67a8beb0377162c2c985bd0171064e00980170c4208dc0c98d41058a06ea0c9c017046e188400980990796064c122825904d6452416285fb049a097c00742598026005c310803d0d99091613a80128377097c1268284824725443f840b193220dec4d04099802e0b0c0098621046e037c07081230ebe0934058856d131a335c16282790376026477d89730701026600b82370c420384058824d001e026420f84411ac63eda0ddc017046e18840588e03005606ec0c782bb09c645243ad41238026038400b82370246180c14881bb03a7230426841238026005c11b862103a6196c26980df05860a4476181c1004200a469e839b087e11043bb919b03e605dc15682c504f20e0470890751dfe3dec05b812305620b4c255824505aa0674581825882470994592812305960b76429829911b10b2e32a82dd11a10ab611b824d13190a4600b82370c42004c06f824d2229099614889ad0ed205dc32c812711b2206443d88b913f2067408b8bec847f0c4472b41f39b1641ec77941d381c2037c0e989228327078468d8193051106c629e86d3023d064e04a825e830f1e3432b87a4817b102c77940138362061c00985fb0326005c3108237058645244ad80bd1df635042e681f31bf20b142c981bb06420e0427183890b16069c8058045076902f60d880bd002e004c2fd82c30c4208dc11f80130bf6165c12ed1290ac106c600981b10bf6005c31082370b9a07cc103cae5064107ce2e68efb1f3a164c15641b18596097418f80130bf6064c8a48413040e09940d88659141628544d981f2863f061c12e844d06e21672169c4991901097616581870026097418f82d30f462e1218fc017002617ec11b862104ba138c2158fe105f301042b0425d802617ec00b8621046e097416182f9047f350c125823e8597061c165859d081226f2165c2cb002e188400985fb0d96095c0c38405046e0be40d18391002e))) (q (ReplayFast.packedGroup 6 0x193c32b85f310a23ea40ca85c50a862d0c2c98f23042e02020cac8db033a18ac2a78a13032614d40d7874104c2073c3a682230c7a16e41d74193942621f45f888da81032d0c8c785430b8a30d42018f990bca078469182310102006c01282390a5a0f5c3d690b282db0ff418a8f7509763b6c5ad85311bf235f41d8414f8dca1e2a0a3c54f0c56004c7d481470c56004c0b641478c56004c03481971fd21a1432788510ea20a543058147029e155c12582510e8e0b245a28ed90efe0f84316414790a2182c32782950be6195c3158f8516e20c1c24684a1138a164c0a38f69035e2caa034c069008e063e315818e8323075c2db418f80261ada0c3c5c70ef905fe27691be81af193c06b40698c9e035c0344175860e10e2034c62b002601a40b6c64f200d01a6023862b002601a40a7816d1ada3bbc3a586c10c56004c2f9864f0cae1d4444088db033a07d20b6c62b00263ea42f98047029e1ed432786570ea2236c0ce8ee30e921d2c38586c1075607d41bc81d7231e16dc2fd854b126216720b4c0731dc901a631580131f2e01a47c2414f8c563ea417e830105c212ec56a8fa8828f164c509413b812a086449341378a6a090a099c191027504562a3811480d701ac2d3412b811a1cd2093c6250b0d027e09e809e824b335c5a1411f9e1a0cda051c409235d003e077800e80f3028c03c40e7866a34e422e841b01cd046e4108e731cf20bb43414115847a0652086d0dd1c1a09fa02fc36b00bd042e2c78b1081d3311c62e81c9191d02062f1912d09ad019626d8d8d1d01011e2c58597008d017e71890f500bd011e023862b0026020432780648103193c04040dba0061792040c62b2252042c08f85610bea17ec074853f008e004c0408fa9187a100c1ed894f00321baa040c62b098e18ac009808101b5042e894811f0ac217d42fd80e9008e193c085407f80fe43cc371410b8c56004c32b8fd31f0a0cf43a889d511020bfc06e8b3523362e5206dc177108a195c4408c168103100c86b8903078e348c48d4065895a129451940478c9e162c06b80810c56004c023838b1f51011e03280d701023abc07080df0c56004c2b082370bea395c023808f12123c0206bc62b00260a7414f887c8103162c18c831301ae1d7c04080650c4e0c643af862b002608dc7d58ed90ab21e7a040c2fd0c56004c1a280db0d0618ac00982fd01b6107c3028ded021a23a4088862d09b618ac009808081b74114302862d0ef21c1c49986570ea20eac4ea40d7823e02c618c912881033f4c3bc86950c56004c32b833d0ea2284c4f78137026a0cd407e8af280cb18ac04080650ebe004c031811f05fa0c5c3278fd310a23e1419e82950c16128431687790e364582040cddf00c501a656d84a50bce1232032c06500d2195c327801300c61adc2f98fd310a21d447d4829513aa236c0ce808113ca0c1c77187410e921d2c3a6870b0d823f940fa837903ae16d48c785b90c7a284a040c4af03420a8c58f40698c9e004c14a86570c9e004c03185f310a21d44603858b07be284c0d782a3164d0196034808101620194009812510fe194c06d89a514150196058808100d2019411c85ff0026049443f86531f52036c5058931133102c603480b100260b2415190e3221a165c26386a3196502c603285fd06461582040c01300d2019411d88b30102035c05840db859244345908ded1899035e00980f7022a466c19d8ded1cda049a040c069002622cc04080b195422a344b3884d120e0a4c06e8bcf091e1c8c343810a810301a403282390bfe004c06b832303ce112c8cd9169010101a603282390bfa018c40a85f900d21e045a185c519fa0d940584069802601a40958d6305660a8c16480db023504ae031806900ca091c11c85fd102a0a8c2fc81e9110a33f43c0859c80d3019411d82390bfa17e42ff8063023e010442b406580ca04ac0344081909a29d44828907158a01cc576406980d2004c87182a3059203148868bdb120e0064040887f168904ae095806500d2031c00c80250026018c099823505460acc16480810386167406d80550166103405a8c1f11ca0ddc2284133823e06c48a2858f0c5104ae03280df00d104564268a75120a241c08a807315d5049e4d8884d155e241c08a811717610196032823500d1049608a865310f608bc46c4115957e42ec482406580d2004c3148065022a0212091c6531165046e3a88b44822b03842718dd10cb5036e36f82b701b6193c183888281b71b7c44582c10b5e0ada032c0650193004c7d440b1a2561792032c06900ca021601e80e280cb004c03280690c52038404286011ba20266489859c810b09dc21f8ad50b39019603480130c52021403280630a4e076c82d81df223e070c25b8597026502160708e5712de1582037c22718f501a6151825280cb14f41ca4047831e395c04881c0806b15c40644013806a005c009804719ae2d0c0328f3d046e15c42c98ef7162206ea032c035008e17341034047808e00d42c98180808f00d411a8047002e00d40098e631e7a3bec6a085cd04de164c26580650ade2fba032d10908de3eea023c017002600d411b8ef70a8e151402380e103a5011e009841d1cca35342254035802e00d402381831a8a0a6a023c017008e00d476180130c4208dc0328b1b0586142c77f81c1010e063c1e58d3d1dea) (q (ReplayFast.packedGroup 6 0x2c2c5b740bda22643ac697402b91a62c341a78b08801f17ec29f862721e2003c0154081843a020204dc3fd09763dd40b68ae1040a145204ccd572006145204ac89f11662254451817f116101967a3832d038101667488e3d068a0bd426f404d8c363dca025c2a50b49010e0a58560806b00d406b80e7002646ea01ac059012a18940ed823701ce004c06b854f051602f484f82dd006a065c0218123009601140268065084a13dc7ca84db024e1212032c09b040e3edc10583071d8e1d247e98fb30e160662025c625046e36fc6d180c51ff1010e1458543221203140928680806b035c073828b046e076c04a8059017a0b7484f80131cc6036406780350086012c03281231f6e081c0ce809b0132105c7d94065846e189436b84f71dea3e54370858100c900d61458095046e076c02c80bd1cc60f2c21380e3006a03bc80240cf8516076c04a8059017a398c1e58237213e18942a180ce817b08dc496409981e2026a02cc0e701ae004c04c80950c4a076c11b854f05160b7405e8123040e067404d811504fa445402c8dbf008a30f41058ec70e92074c7e9813b8e422f3a08ac0d701ce004c091809b05ba0674103828b0c4a08dc73180d90376198c0de80350032010c0258115124a18042098c3d01e1045604d820715223edc078c1e7041500d61458e630c4a00d205ec0e701ae0b7404c80950c4a08dc009854f05161dec05e819704fa1a142d1911500b236fc0228fb70246081c1058ecf1fa63ecc3a0864b0eae2d744bc40bd846e398c08a860309a1026604a86250361025614581db0132189c11b854f012a02f40a98685036e03143408d451cd103162fd823701e211b444940bd83b6026425786af017a3b6204ac23703b6026431380c50516153c073801302a609f404a801b03120a1414080f121fa383c13483ae812b36fc6e88285050204ec04a415381ce153c1458e63079606240c140c59db2037c20e86af1805026e14c89e28133076c04d81530a9e035c07380130516094409180990356198c1e585f70312031400c804b008630f40d34189a1d6070410883ae8133004c2a7809882a7026c2a7828b04a2054c0d583cb0bea1c9c0c1c03d018b039c009828b0386031413f90fd00a9054e0ed81f30137076c11b80e70026035c2a7828b04a6065c16e827d0d0a062c04d8189035617dc0d38403012a060c0cf409582a6077c04a88a0834f0b741038b750e921c2c1058fe323623e147d98fd3060e066204dc8b3115e22c443285bb0135062e073828b046e094c2a7827d03b6004c10c81ab0bea069c00d81830316172c2ef81df82a6436c89a852c82a70a1c13f815302c214b20d3c68504fa069c3938045009a30f41d68f991a2216cc3b685c903be0a1c13f815309f9086611b828b04a6153c0738189843206240c1919f0bee3b5c2ce4219834e013456b859c8247048c43d420b8532274a103c2991429076e07380c8837718940dd41b18b2606c2010c61b1ee62bfc69f8021046e024c048808f003e186c0d091150a1e19d47f740e78c36153c14580e71dbe18c425e85910355074605c89c481cf166c07341ab846e08640cac25304fa44546a28d430506025407a40e7840e186c14586310b22076c07381950532121c4dd89db13fe0c0c7458937102106560ed828b0532153c69f81ab0c3618c42438591137627fc4f38a051d160cd43a087490e4a1be4823835713e20bf411440e7840e0a2c07386590a9e065405c8a50832b186c31885910986121c10585a9032a155c0e88748832b1c0c0ca41d18e421be4243835b07ce1c0c0e8420b950a194433d8303126e064a073c28b0a9e34fc0d5865901ce29420d5c591046e0b0c0d5821b1cc506ae13e8d430ad9039e103828b0b22082c18080e70356273a073c28b040e076c2c8861b0c62121c69f80e704160c0474587410e4a08bc8b9851f020208c6308833508b908be2c88d3f0c2a05dc0d589c9066a0604605420b9a7e186c31884870b22155c3a486f906b60d5c1f381ab139e0cd44e441ab8c361c0c31840e78ca21ecc0c98a1313de1d043a485350c220cd4392874d0df226a41ab83590ad60c141f483e50a36082c0d580e683b70a2c30d8631090e16442a781db110e229c29a8e8b0e821d243a68721045e225c181843b01ba1f5a117c591114e08dc30d8d3f113a184419a856b0352445406f827d04a5076e145861b0c62121c2c881db0cb221b4434887706063a2c3a48721087603743e741db8b2219640ed4229843639b20edc28b0c3618c4328887d051634fc2a780b910de21dc0ed870310d5081e30d854f0516065c31885910b3608dc731821b0966198c1e5822905860704140828508ce081c6d58fee845308a4455819d05322342114c99f033a196432888da843708dc30d8631098606e60dc80df09ea34f488a4219879606e60dc911308fa44520dcc283050206e412f40a1801602840f78b92840f118c6f04205811a0e1c1fa8ad883cf42540ba41dfa1fa3804340866e83b70c041aa8ad083a710cc4f641cb94ea0c1c546412b87f604ac2f241c381c6398a0ddcff9018a44520d8d18f19fa1e020d6c0b7076d068611b801f011e242436a419fa1d622642f2419586060c044e3413b881e04ec3964147812a025c2ee4081859a072a00bc64f010218ac00b8294810318ac00b8063028e) (ReplayFast.packedGroup 6 0x318c1a080670742009c00e8057016a02ac78a8c1318b22c9c5e5814b0402013c09f8d6682ab0d2c05b8c6518c20d348948c5e82a70bb43b38397065231542cf855f03ba30ca080c04102960e7c1d18c6305da040419384431719052e4a58d771865040608089610abe30ca093c11918c1031e0968bff018e3ce2084c54f0171041612f8bca82030ca4241839f1e5e2e3207bc6171fde37c432340f59ed62fc2052c013116d02862ca80b880ab051c48d817280a318ac009833c807f13748ae403d814225aa016c2b904c500568c38cdf0a51003630b80128017358c01f803d04aa00540528db31aea015408080f706ee3c6c02d80890032002c07e800d16422d4c5a78aef04e2365478a8b2916ae2d4402881fd039204240a183c9069a1e546a8400d8016358c01f803d002a015408080f706ee016c00e80191e3602340448d751b66029412a8131001a041413880f5089e049c6288c4d189e0e9c0168dda824f07bc4b0866d0d4e04246388c6f0d1a31b2084c1fd03923c9a082c03f002a01540808d63007a03dc78d8089011a0ddc02d8019003a002c07e800d1aea36cc052818302962f845f18961074e00b2006c377001a3c541a1816d0296158c0b7400b9ac600fc01e801500aa040407b837700b6007400c8f1b011a02246ba8db3014a088c0058b8717422e940f783a71c4a00b45d1800d0686158c0bf8f1502d903de12a812702a609c40bc81fd03923c9c35286a70cd61b1c07b8b55020e002a080c24b007d01566ba8db3007e358c779837706d20154127815480ab3bcc1b483771aea36cc00a803d04aa358c02a81fd03923c9c35286ad0d4e19ac37a86c701ee2d545a88b53169e336c1de8f13089e2b8a07bc0a503de370c0b3822a80ab0da41bb8d751b66005401e803f1ac6015407b810502120e9c080410998e23334138810317c504166638c6d020609c45ef4101814a252c339802d0e2e029c66340f78202336a02acc6f199609c40818be0805b19cc38b80f6802b36cc08281091b0a02d4686805d00aa00541ba8ccd020e2e9200ac189007e00f4093827102f2054c0be8051005a358c1b4801500162e8c3738ba6802b0f8c0838b5500c20e9c00a866d1e5d06266638107174104260828d63167e325c64e8107172e3bcc6af80b719361b9c1b48c98820b0ddc6a683731ac61ebc779805d00b6326c59f8c97172e022400c83a701fa3cbc5ea866d01ea3c54378844f02b23262080c271165100f601f803d054500fe01e803f01e7003c15990e2807f358c0b28b45007e0dcc6a68cb1195a35bc39c837700ba016c0c08089016a00648928104807f358c659810717363bcc6af80b7021100f66b180f3020200f405b803f1966041c5cd8ef3021336cc1b48188807f35bc08080f31a9a32b401e80b71962358c01f80b5224a05940448b450e72041400c859b00b5041607a8f15089e1a34657403d81e6040402a803d1736041c78d8cb2820303cc0b2800f021204140808055007a1ce40788ba682030404007803f01e6059404480b5031603c45e3873917aa3bcc0e684bf160100fe01f8055016e02240c080f31ac635dc1b4818b1b6606220c5c00f020204240828be50d522e9a0c4ccb3168a32c465686e7195d060e5ef80fd174105fe0058b9702de2e1a0bccc73020e2e3a0b7c17d0b0607240da416d971e03f45e6415598a2313c5908c4d0dce314a0a9cc53020e2e1a0a5cb8701fa2f1a00ac6e9198e2354665830905ca0052079c62f025d03c607884b900ba016c044801901e504be150859b00ba016c7798089003203cc093c12701fa040c5d3412796be041c5f24115874a1e6407f83c4821f0a84731410b868615e4681846f079d03e60458089058d03de1a683ec81e303dc07c801922b5039e0aa81571e61038642a886681030a8c2c8824b01020a8c062cef3225218bc2264093895245da040c081049a358c02e8f3f00b644a40458089016a02dc059801b003207140f0812101ae024c24b84c3164a1d943ee87c9035e1fb2049c05d016e0a8c31789bc810344a4151862f01020934226820301720b241538177092e3eb46298c29107a06740b788c6812321a4329888e811f006419540818b2a0a8a037c67922ce34ba036c7d90f9a1f543e487d3175e1f2a00fd12f00da1e5c3d887c70f4e1e6c00f82b500dd007e42c87c4801f003c043808f01ce44bc00f80910026242411b828b0c4a0684087853b1d2e02042368093018a05e408590e681271ec414f87928123007c2c680e6803f08dc00780e7012602440478087003e0a2c77f8287121200d62ca8012801f003c2c5800f006a03c2007c0e70b2e0a2c07380e11de608dc12981a3034a003c57a40e7806a0454073859b1de5045611b80350516094c073859b03010386070858b006a0384078c59101cd025645788b10a720252071c64f0cae036c08a40e181e20944071859701e20a2c071812701c2052c8a2856081c3038402d40438632010a093c0e301e20a2c0a58561062e44a2092c0131f0904564f28a1313de206c4e2902503e2275206dcb7b068e3acc06d40f181c6165c11b828b0302094a026c04d0b32086c30d823704a6068c0d28b230aba18c2077c0132019038e01a828b01c6039e35588ad0532282a071c2370c3606ac0dc82370329035e4698b09069a033e0978bfb025e)))) (q (q (ReplayFast.packedGroup 6 0x3b46198d0d18b2089403d400380122e340598c13000602240968048802302dc63283a70022317a004c0b718ca001c63480b3182614741df8039013a00bc098800918be004484e80768023000c05b8c65011a0e7c1d18d8f18c5000e00380030bfe1384001808901a500261d3909d1bb5001e0598c13000602240558b27006e002462f80b718ca02ac59383a7016a316400180070166304c01980391bb619a433986890e2e1ad4635801101f61c040418bcb17ae2ffa008c0b518b2000c00380b3182617f42fc808918ba0b5c4068257021a2f2c07587f4801302cc60980ab164e0044633803f06de02d401c800918b2304c6cf8c5c807f000c0448037825a034c5ff4033828204fc62e80fb179500460598c13000e000c2fe85f90112040c12b8bca800f02cc609800718c2119423b816718cd001e0038c5f01562c9c01980b718ca0e9c22781590dde1bf4335804e800f02dc632800707820ef40938c6a800f001c004c0030112022c11b82c6800f01e462e8041000e35346334007816a31640ff80ab164e01842278003007202dc6328089010e041c0818b8d179611dc3548c6121e2014c171811e8007000c6338009007202dc632809d011202ac0598b271826148401b8c5f074e001c098812d171a2ffc06382e718c613341dd814f1e99001e0558b27016e319401b8c5f074e001c630800318ce02cc60980b518b2002401c8ddb0ce61c5c35a8c6b02060da40088477179500de0038c610012023417583630215001e0558b270166304c0018c67001202dc6328087006e317c0208007073e0e8c63182ed09b245c48c3803f099a2ffc096813d00ae047405f80c318062f2c23c8e0c80af1a4438b86b8800f02dc63283bd0166304c0558b270006319c00480390112029c38987110de21bf43358f2f171a013c0038337089e1154082404f81562c9c0598c131e5e2e3404e808900ee013c09684cd00930b9c5ff40378166304c0558b27007202dc63283a70066029c38986f10dd2453c1848037179610c40bd8b8c800700240248c6101562c9c6a68c5f06ee02dc63283a7016a316401c800318d61ad4388866b0295000e02980b718ca0ef41d3805718ba00e404e80030a22020c28b844f07d61bb40ac40578166304c05a8c5900c224d4334814a800700cc05b8c65074e0b9401c84cd00ae2ffc26e8c631e9a2b7c37f844f0dd2000c084830a80af02dc63283a70166304c01c809d025a027c23d80bf018210c40428b8c800702cc60980b718ca0ef401c809d011218fc8598517099a0fac388868b0dfa19ac027833f1e5e000c6318b8d09ba031c36d8bff028a0472027c09d01123cbc03b833f02a90126004808d08ca0d9c32e8e908013002405b8c6518d2147403c400998d2002463080ab164e01e4024806100a602dc63283bf007202740468143009e03b433b870f1ad20fac1cf83a3074e02d46318c5f18b201041b88152809f012405b8c65077e00e405a8c5903f6315402787130e221bc437e866b00ae318c17483a3183a0ce41be845717fe13340948bca80af02dc632808b0b5a015c4a58e471865015e1cf83a70ece0bb462f404998d602bc0308053016e31941df8039013a0804054870f0df605241e6814d18ba2ffc5e580cd1ca500260808c69016e31941df80090ce61c5c027400998d2002402b8c6305e6021c05a80b318b2304c10081fb18d631543b385ad073e34244a58f2f18662e3406581850091015e05b8c65077e019c38886fd00ae02be05a8c5880af02dc63281ff0402317463580571e9a133426782ef17fd019e01c80b718ca02741f583a307422c9c62f80af18b208040334009801204060558b26809f00e405b8c65013a0fc2004c0b718ca31a41df8039013a023403080091796013c0a686fb0cfe1c3c39e83eb073e0e9c1d18c5f18c6338426684ef089e114c1af8c668013002403cc0b31825019e08c8c6a80af046462f400980c202dc6328c69077e00e40458057089e019c37280ed0002002405a8c590202318c1d1807906fe07bc0f5859f1866391c62a410186d233f2033c039016e319404e870f07d60e9c1d18c5f18c60d8c67e405798d2050c03080b718ca0efc01c809d00ce1bec844870f099a0fac1cf83a300ad019e0b28039016e0da43db87b908d614ba01cc0b718ca02341a5803918ce0d4c1a88c5f18c202d405580b305d6046462c8b2718260d046358521089e08040b68c690202050c681806708e6013c5e5416d816e319401c8c6706a231841a98c5f069602cc6098ddd02cf040c5e54155971a031c6314101816e319401c8c6706a6317c020835118c20bac04390f10166304c290834b011a0d047038579023214bc0b38c5d1c7e2322033c0b718ca0efc030809d1ac242241cf83a3099a015e6708c62807305541a580b718ca023402b8119002215d462f844f08d6119473b8bcb18d202d405580b318c61d7479b804f18b22c9c609814b0cd21b9439b80ed036600e40fd859f0c6636f462a405782aa0d2c0468c6b00ae31a40338c5f06be11ac5e5804f029a04020b3c0890116021c87882d0820302dc63283c1013a02d405580b318b22c9c609820100c2359c080406780ae31a405b8c650782027405a80ab016631645938c13074e052c28e83ee80af02dc63283c102aa0d2c04e808d01123ddc8d2846518be) (q (ReplayFast.packedGroup 6 0xa4c7b6403581a6094a019d0831d8d00ae34d813480270c1c8388174801b16742e28732800f140c4bf872a800b06bc0234001802600041508005006a166c2c8862f010202e4037850b005605dc0068b01007e35d4019828f000d00ce6188c0d183630540fe803b22522c7461583a70d8900ae31784ff0c721df2006c177001a004c00082a10b3602042858035017218bc2c8861700763bcc02d9129003a057c01983430055003600980010c2e05dc150859b0102142c2c88035017218bc002800d007e35d401d805b00ba44a40258b690036007404e80f9000e057c01981e30686235458e8c0d17fa01d460b403f80260004150804c801b004c0008617054216442cd80810c5e0014006810701fa057c02680331aea00ec02d805d16d2006c00c809d01f2078c4ba812f17a22be45e480751769003600980010542164403780350b3602e4040862f000a0034779803f171207245c8403f8096001a006c01300020a842c8806f006a166c05c862f001a01345cc8093171500361268000800b092c000c01319d235dc00283e30026166c6748591009e00340268b6901e200ec7a4803f1a9a3bcc02d805d04a6006400e8089011a03e412c85ff0266034c1a18fcf01ae01548d881f900da0a4c00081c917a5013e00987d1017901362f08d2f042603da002c00500260dcc674400580a6013c28280130b3633a40268591000a003c1f9806f1e923bcc02d805d1ac61ebc00c801d011603e45b482590de60e6c0f280cf00da0a4c02ac1150ff1013e009803f0b3633a4026859100a6001400783f300de16547a48ef300b601746b181810f5e006400e808b011a03e41298b6904b246040f285ff03d20e5c06791b100da013c5f480ff1755014e009859b00a6003c002cef30009014e009859b1e6203e402e404f90523d5c418819b0ff604dc419404d80263534674404b9b663bcc224404986361082023c227033a03d2003c4a90946001a021cd3f049a322a020c00f07a500fe2cd80a0806f1754068403382ba0352018c0910142223435d888f0172002458740119bd60042017c03b00ba44a40d6400d83023bcc0874003800613ec77d400389f6199401784fb1fe600bc8a0800d17ce0f5423a802f09f61924001815b00d500be009802f055e171c0178405097e2d941198bf9055e18840048959100a0ccc0568c3d0c5e378c0479115003602f2017c4fb0026185c073820880131654009858b006616540298037009e011c01780430062002402640318062010429684f909fa00cc2c5803f1236179410f8efe8087165c3ff4037806600c4029913b0b1600bc020803f006e38ac021855b09ce3da2019c0310b2e00bc020803f009200dc7158033008501262ca80470b1602942cb80550092218c47540498b2a00bc023803f0062165c2c580a51fa6016402b807f02463f4402580491ad9012e4828ac5143201cc59b8227041e2d02024c539009216ec02585670aee1d3c38d905503a5015602a8057808e16542cb90be80ab011c2ca858b014a015419a81d280ab00fc023859500aa00bc53a88b30062165c2c580a51fa6016403f890500e62cb40d7800912cd015601f85951ada162c0238595014a012429c85bb0ace1d5437c874f0eb200c4029913b005e00fc7f3837923623d4408d802500322c8c24382fd06ad014e2c58597007e17ec029805f0ac1014e01885950b2e109420f84c7008233ac2984047805e011c2ad859700a6015401f803100c60ccc02b8af7008e3fa42c584e701c5015e017803f0062018c19980471fd2165c029858b00aa13dc0714055808e00c412888fc80a7157c023404b8c1a16ec025404f8c524542022cd6d1fa20dec7d94031806201046ba852c80631654009803f005e014c027803109d202642cb858b012a3a4405281d300aa05840a385e50a462ee402b8045083227e202bc227218101561ee8d9d0bc9014e029804f2166011c2cb8dba80a718ac009404f809e00fc2c584ff0b2e246c02e40318062013e2cb87ae809b084403240318b722512017c0350b2a00c42cb804121ae3fcc2c58403007e013c88c807d005e351c00e83d91e5a01341ce404f8b2e30f418e804121ae100c7f9803f070a013601b84c6806300fc01840418b2a0102025c5390096159a024c60d0c222a82022ca1513f228644e985390b762dca021cfcd0ee614fc2b040419fee25142c5801300aa00fe10681a5041a14f417c403980260af201bc4f70a5900ce0d2805a8063100c2af858b076e01144a7402f8766446456c40218c4618642ce401f801e24ac14c885e802312ec367809a80130024008824d01623aba008ce6300863bca004c00904a2157c00981a3034a2c8c40f8909003d0026150858d00420132003c8f113b63e1c44b8227000e250c00485950b2229f453f911b033a3dac80d4009851a225a003d019112e089c30d80071502003c2ca8591054208dc7468a7d14fe166c243819d17e228a43a0874b150a1c9435985c7039e3fbc0d484e9050a0394233823114ed001e7c38995112e16542c88a7d0bd629fa001c4fb17ce0884324400180020174001837518c9000e6b180010006339462f4003964e000402e837706d2319c3738c60800304040038c690166304c05b8c650a3a0efc01c809d00c200441f587110e1e1c54335869f000605c403b80010062) (ReplayFast.packedGroup 6 0x11402c806d004a067403c8027012600cc03880c908060edc1d982fd06f200347564027804e009403c806d00b206740008061007202445f880030106010e09d87488073463c1bc8021022e390439885930e7e010a019c06d00b20674013807903b207d435e873f17e23ab40488593007100960268035001e014c012806300ea01b403080030002020c20a819d00e60c1c03c8033012601fc048853513ae1702019c1d9006501fe8c7859306f21c2403f40638ca6014e026800100d6017c000806700e63e2c03482270cb2018c004800f009602340b481f70d7a17b429a800301061c7421a80910b26014a00ac2550f0e01e40368015031a463404888410125021e00280908007000c022c0450191010e01c8556800f001c8948f2b1de6001e2cb8043000d01fe013808f00aa10d203dc001010901de31d85a103e9013e29b8085012a02040b18fd2809b000402040458012003a002c335000900c62668514805b13940184021871a00c200ac01f04c5004e00f80e8801b0cbc3b54007801e000e02680c9002600142a7800d0006061c3be835d000e00c404985b900fe31f403d8077211e121c05d400d809a005400680931d5a1d243858021005a020402280851fca3f4a016c00d01260084018802d002a01340648013000a435c154804f1f0a128c847404f9afa3b62016c015009a032424384af211e3e12010c015009a00340498ead0e821d5c0648f951c5613dc1bc90cb0b7200847f98d8302a23932010c0c900260d247c28e2b06f213dc00a804d01263ab43a4870b01020ea41f18529090e013c850400d802a0324009854f001a39c4715839309aa03cc00e807d05920a8c01640158192004c00282fd0606243a006c0871f0a032476c838b083a004c2a780151c060c3c26880211d82003200ac0c9095e0e2c009854f002a22fc26a40878062013406480130a9e00742ab87410e9234943908f3b090e167401885c5231e150c5a18379042e382c7dd84e91fe23382026c001012d001e3be85d10c3e142c20180070099004e0648949010e3e1404c84b5014600c4009804f81ba3f4a009cf85082e004c2c98ff1012213a474587410e9234943908e0b009e44da009cf8500260202043c9490082099c1c5907b1db20214040816501b23f4c4888073010e04e44428697125a1cfc5f880908137164c29a8090813303244a48097810a02560ce8040812700046b6400f801e03ba016c00f0059004600780108097003c0254045801e0112048c00f0149023e0079130811b003c0e54085801e430a041c00f03a502060078fd080ff003c430407d801e443203dc00f0f7901e6007897880ef003c5324075801e274a037c00f125101b600788d880d7003c4824069801e2862033c00f14e901960078aa080c7003c55c4061801e206202fc00f10990166007887a80af107c018400f8c5600047d480090002003c35b402989be00c200bcf530061003e0148017001e1de43a186570b26193c000819280ab0bfc002405389160012028ccad192e0b6c6134029803a00a400b818e806b000401a404985fa0c0456b8004808f0074040403986060012018c0310b3600e2018c031008e27e201cc00100723eca01fc01f033a448a01cc049000200fc01c805300a20014023880f004e0c0c25191610e3e1d1c85788ce80a703140c08ef31b6607a2028c001007e194c4384049806200042ca8009206500e632989f28063000411640258ca6009a008c0c9002223642cb8a0b13a61ec425d8049004a006c40c887b033a01cc56b82fd006237442c980a50a6a3a2c7f6874b06f21b0446f85b68063274c50a811b038e3f62008c001002100b6002886106490016028802d000a014a016c005007201440508a5e800b00e42ca81130062007c05c801d005a074449d800511d900b60898031003e0074329891900aa3a2c3a086c9005a25a202ac031033a231a029c653137d01462c88038809f0bf43a2404d8806380c00181870e5e38ec71c895c80970004459819d157d00a600485950191009e0008a850012232c4ee802713be000443689e5003e2fc43a086c90052007448e802d12d900a6014859b13c500a63158124804f1644092402383020972007c655001e193c32b80011409003e00780270002195c3278022804f00a43da8027121a189c20e8ed90716007406f8deb061a1a8403440278cae00a4007864f0c5a181c0138a128053002432b800f1e7a25240c3835d0172200c31685e90c0e283c5038b6713bd008e01189ee804f164c00e40238c1205aa00ec0230542007400090bf00a200760138023054244a400e8001007601746e087af0302016c76a8ef30116022400d8019059a096409081e100d2035c40387f110561f6c4268819056a08541138b3e804f080c01182a10191008e0c08ef31cc50076025802705ee007411b802300522bd417a829701b5012e6d88dc100960004450404b9eba08dc0258341068a025c2bd856f0cbd012e02e808d068608dc68084730af646a2020c5f30245007e149801e806b00247d4401f81e6166c02080f3003e0a2c76f834b001e00ec02e8ed51b663bcc0c08f3f1b82022401a80d705321fd200fc04b0002007a025c651001e0a6449040478002194c01fcfb10b2223ec2ca8aa7114a2aac0ce8bf10e961acc01f8955001e075411389fa807f))) (q (q (ReplayFast.packedGroup 4 0x3600a800d004b000402f806b00ce01cc001800700ca01a400780c9012a01240028057004a024c29b8ead1fda07dc3a4837905be1a6c45e802c804b003c00180c90092000404a807300d20084048853503ee089c020402180e60082002c00f000603240248001012a01cc0278093000a0244010d18f16860de40eb870d1fc9003600a8001001e000c003807b0192020c7e9809501020124039800d009e024c0028091231e0de47dc8e491fc90016000800f0006001c29a800503ee41ec8b1822302ae04ac018400d80e6183c00180c90092015c006801706f200b408880210126463c0488535000a155483d874902ca00aa010cead0e821d2c3c486c100ed005e00180c9009235547f2400d800601cc06480490ca613a400b800d02220de47f28fed0e0a17bc36882ab00f10056000808500420004020800f000202540498ecf0e961acc00a803f00d10056049800f0002025400182671d9e1d0436886c90ca6007400a806e804300040018267000e032404180870806000c00385c5231e150c01b8f991b0600846ab8d230049009e00e807c804b00c42964009801e0024048400d80ae00a2004c0051199000e0008025001a021400180410106194c0648f85044e0024007804b1f2613c4049800100be0024025800f007202440218bf0801b) (ReplayFast.packedGroup 3 0x122404240038006026c0074003800600140008007003a009c1648009008e3cfc657401180da003c00680750006018403980c900b20674024801101263ab43a586c103ea076403c4011801e000c006807500b201240ce80050042024409b8011003a01ba006c00304ce00ba004c01f00810016000808500023f4c00a80010102003c001800500920322002c00d000a05940128001001e000c00380c90106025432986350c6e41ec00b800906f2463c0498ead0e821d5c6998078800b01cc00a8001001e000c0038083012a001402b801706f200b408881350d2e1a6439f86bf0aaa3ab40fa85330322024a012c0150049)) (q (ReplayFast.packedGroup 2 0xb2401781e100122c1459987e50fce002c02a8c2680130adc12d88b501ba00f2002c03b003a000416481811de6016c02e8ed522521ebc129801b0032022c044802f03d217f40df81e10242008c00280e104b6007c4af400580260e0c0f68051109d000e01a80110ca6000c000805f001a019c008800f0082) (ReplayFast.packedGroup 1 0xc2cd800500b6006402e80890242022c00d8047000e1ebc8948ed51de6060401d801d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23611 : (runProg 6 (evenMask 217) (s23611,get4 s23611 0) p23611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h84 h90 h94 h96 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s23611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4964 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z1139 7),(R Z5634 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2069,Z7333,Z2069,Z2069⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5128 u84 84),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1389,Z5770,Z1389,Z1389⟩,⟨Z2238,Z7639,Z2238,Z2238⟩,Z3425⟩,⟨⟨(R u12 Z552 12),(R Z5305 u86 86),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1724,Z6920,Z1724,Z1724⟩,Z2435,Z3666⟩,⟨⟨(R u1 Z823 1),(R Z5523 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z7078,Z1895,Z1895⟩,Z2655,Z3863⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4995 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1175 71),Z5659,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z7447,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z337 7),(R Z5168 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1424 90),Z5816,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2256,Z7714,Z2256,Z2256⟩,Z3489⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5436 u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1757,Z6950,Z1757,Z1757⟩,Z2472,Z3713⟩,⟨⟨(R Z888 u26 26),(R Z5564 u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1925,Z7137,Z1925,Z1925⟩,Z2735,Z4364⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5038 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u90 Z1316 90),Z5681,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2171,Z7514,Z2171,Z2171⟩,Z3256⟩,⟨⟨(R u1 Z392 1),(R (R Z5223 u86 86) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1579,Z5864,Z1579,Z1579⟩,⟨Z2289,Z7762,Z2289,Z2289⟩,Z3534⟩,⟨⟨(R u7 Z713 7),Z5463,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u67 67),Z6985,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u121 Z2542 121),Z3775⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5594 u96 96),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),Z7202,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2848 u56 56),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1359,Z5703,Z1359,Z1359⟩,⟨Z2217,Z7590,Z2217,Z2217⟩,Z3326⟩,⟨⟨(R u90 Z486 90),(R Z5249 u86 86),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1627 u30 30),Z6897,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R (R Z2344 u110 110) u125 125),Z3613⟩,⟨⟨(R u71 Z749 71),Z5499,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1847 116),Z7054,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R (R Z2611 u118 118) u122 122),Z3823⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5613 u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u71 Z2023 71),Z7258,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 (R u116 Z2911 116) 120),(R (R (R Z4924 u78 78) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4978 u78 78) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1146 7),(R Z5639 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2073 120),Z7401,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z320 71),(R Z5132 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1393,Z5781,Z1393,Z1393⟩,⟨Z2243,Z7652,Z2243,Z2243⟩,Z3441⟩,⟨⟨(R u12 Z565 12),(R Z5419 u93 93),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1734,Z6925,Z1734,Z1734⟩,Z2443,Z3675⟩,⟨⟨(R u65 Z847 65),(R Z5527 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z7091,Z1902,Z1902⟩,Z2665,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5006 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1194,Z5665,Z1194,Z1194⟩,⟨(R u121 Z2125 121),Z7457,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3069⟩,⟨⟨(R u7 Z344 7),(R Z5176 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5830,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u12 Z2260 12),Z7727,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3503⟩,⟨⟨(R Z651 u93 93),(R Z5441 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1761,Z6962,Z1761,Z1761⟩,(R (R Z2501 u110 110) u128 128),Z3719⟩,⟨⟨Z917,(R Z5576 u93 93),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z7146,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2757,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5049 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1322 90),Z5687,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2186 u122 122),Z7526,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z5236 u86 86) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1601 u93 93) u96 96),Z6885,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R Z2293 u76 76),Z7777,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3572⟩,⟨⟨(R u7 Z720 7),Z5472,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1817 u67 67),Z6995,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u121 Z2550 121),Z3782⟩,⟨⟨Z971,(R Z5599 u96 96),Z971,Z971⟩,⟨(R u7 Z1995 7),Z7211,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2854 120),(R (R (R Z4904 u78 78) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5115 u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,Z5718,Z1369,Z1369⟩,⟨Z2223,Z7594,Z2223,Z2223⟩,Z3372⟩,⟨⟨(R u12 Z500 12),(R Z5253 u86 86),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u1 Z1672 1),Z6902,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2401,Z3635⟩,⟨⟨(R u12 Z771 12),(R (R Z5509 u93 93) u96 96),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z7059,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R Z2635 u52 52),Z3833⟩,⟨⟨Z1077,(R Z5620 u96 96),Z1077,Z1077⟩,⟨Z2048,Z7267,Z2048,Z2048⟩,(R u57 Z2940 57),(R (R Z4930 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4984 u78 78) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1161 71),(R Z5645 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2078,Z7411,Z2078,Z2078⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z325 71),(R Z5138 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1401,Z5794,Z1401,Z1401⟩,⟨Z2247,Z7691,Z2247,Z2247⟩,Z3449⟩,⟨⟨Z599,(R Z5425 u93 93),Z599,Z599⟩,⟨Z1744,Z6934,Z1744,Z1744⟩,Z2451,Z3690⟩,⟨⟨(R u65 Z854 65),(R Z5540 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1911,Z7103,Z1911,Z1911⟩,(R u120 (R u116 Z2697 116) 120),(R Z4116 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5015 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5670,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2136,Z7479,Z2136,Z2136⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z5188 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,Z5841,Z1553,Z1553⟩,⟨Z2270,Z7736,Z2270,Z2270⟩,Z3512⟩,⟨⟨Z663,Z5447,Z663,Z663⟩,⟨Z1765,Z6972,Z1765,Z1765⟩,(R (R Z2506 u110 110) u128 128),Z3737⟩,⟨⟨Z935,(R Z5586 u93 93),Z935,Z935⟩,⟨(R Z1973 u118 118),Z7174,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R Z2766 u118 118) u125 125),(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5061 u84 84) u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5692,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2194,Z7534,Z2194,Z2194⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5240 u86 86) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1605 u93 93),Z6889,(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2313,Z3589⟩,⟨⟨(R u71 Z733 71),Z5484,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1823,Z7002,Z1823,Z1823⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3787⟩,⟨⟨(R (R Z994 u4 4) u52 52),(R Z5604 u96 96),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨(R u71 Z2010 71),Z7234,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u120 Z2860 120),(R (R Z4909 u78 78) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5119 u84 84) u96 96),Z247,Z247⟩,⟨Z1375,Z5745,Z1375,Z1375⟩,⟨Z2228,Z7600,Z2228,Z2228⟩,Z3378⟩,⟨⟨Z538,(R Z5270 u86 86),Z538,Z538⟩,⟨(R u65 Z1695 65),Z6909,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2425,Z3645⟩,⟨⟨Z782,(R (R Z5514 u93 93) u96 96),Z782,Z782⟩,⟨(R u116 (R u68 Z1860 68) 116),Z7064,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u116 Z2643 116),Z3840⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5625 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2055 u56 56),Z7295,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2947 57),(R (R Z4935 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4989 u78 78) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),(R Z5652 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z7437,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z332 71),(R Z5151 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u12 Z1411 12),Z5805,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u12 Z2252 12),Z7698,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3455⟩,⟨⟨Z615,(R Z5431 u96 96),Z615,Z615⟩,⟨Z1752,Z6939,Z1752,Z1752⟩,Z2459,Z3707⟩,⟨⟨Z865,(R Z5550 u93 93),Z865,Z865⟩,⟨Z1921,Z7124,Z1921,Z1921⟩,(R u116 Z2706 116),(R (R Z4204 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5027 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5674,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7504,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3231⟩,⟨⟨(R u71 Z368 71),(R Z5210 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1566,Z5852,Z1566,Z1566⟩,⟨Z2276,Z7750,Z2276,Z2276⟩,Z3524⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5452,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1788,Z6976,Z1788,Z1788⟩,(R u57 Z2518 57),Z3754⟩,⟨⟨Z943,(R Z5590 u96 96),Z943,Z943⟩,⟨Z1977,Z7189,Z1977,Z1977⟩,Z2825,Z4485⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z5090 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1347,Z5697,Z1347,Z1347⟩,⟨Z2210,Z7578,Z2210,Z2210⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z440,(R (R Z5245 u86 86) u96 96),Z440,Z440⟩,⟨(R u64 Z1616 64),Z6893,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2332,Z3595⟩,⟨⟨(R u71 Z742 71),Z5493,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1843 u4 4) u52 52),Z7009,(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,(R u116 Z2589 116),Z3803⟩,⟨⟨Z1032,(R Z5609 u96 96),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z7247,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2866,(R (R Z4917 u78 78) u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z5123 u84 84) u96 96),Z270,Z270⟩,⟨Z1384,Z5759,Z1384,Z1384⟩,⟨Z2234,Z7623,Z2234,Z2234⟩,Z3385⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z5290 u86 86),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u65 Z1703 65),Z6913,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2429,Z3658⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5519 u93 93) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1871,Z7073,Z1871,Z1871⟩,(R u116 Z2647 116),Z3859⟩,⟨⟨Z1129,(R Z5630 u96 96),Z1129,Z1129⟩,⟨(R u120 Z2062 120),Z7300,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2957 121),(R Z4955 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4965 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),(R Z5636 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2070 120),Z7349,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3018⟩,⟨⟨(R u7 Z306 7),(R Z5129 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1390,Z5772,Z1390,Z1390⟩,⟨Z2239,Z7646,Z2239,Z2239⟩,Z3427⟩,⟨⟨(R u12 Z553 12),(R Z5308 u86 86),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1726,Z6922,Z1726,Z1726⟩,Z2437,Z3670⟩,⟨⟨(R u65 Z840 65),(R Z5524 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z7083,Z1897,Z1897⟩,Z2656,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4996 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z5661,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z7448,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z338 7),(R Z5170 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5821,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u12 Z2257 12),Z7717,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3498⟩,⟨⟨(R Z647 u78 78),(R Z5437 u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1758,Z6954,Z1758,Z1758⟩,Z2485,Z3715⟩,⟨⟨(R u90 Z899 90),(R Z5570 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1928,Z7138,Z1928,Z1928⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4372 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5040 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1317 90),Z5682,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2177,Z7517,Z2177,Z2177⟩,Z3257⟩,⟨⟨(R u1 Z398 1),(R (R Z5233 u86 86) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1597,Z5868,Z1597,Z1597⟩,⟨(R Z2290 u76 76),Z7769,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3545⟩,⟨⟨(R u7 Z714 7),Z5466,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u67 67),Z6988,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u121 Z2544 121),Z3776⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5596 u96 96),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),Z7204,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2851,Z4668⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5103 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1363,Z5707,Z1363,Z1363⟩,⟨Z2219,Z7591,Z2219,Z2219⟩,Z3337⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z5250 u86 86),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1659,Z6898,Z1659,Z1659⟩,(R (R Z2345 u110 110) u125 125),Z3619⟩,⟨⟨(R u71 Z751 71),Z5502,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u68 Z1848 68),Z7055,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2613,Z3824⟩,⟨⟨(R Z1072 u86 86),(R Z5615 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2030,Z7260,Z2030,Z2030⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4925 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4979 u78 78) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1148 7),(R Z5641 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,Z7404,Z2074,Z2074⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z321 71),(R Z5133 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1394,Z5784,Z1394,Z1394⟩,⟨Z2244,Z7654,Z2244,Z2244⟩,Z3443⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R Z5421 u93 93),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,⟨Z1735,Z6927,Z1735,Z1735⟩,Z2444,Z3677⟩,⟨⟨(R u65 Z849 65),(R Z5528 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z7096,Z1903,Z1903⟩,(R u120 (R u116 Z2693 116) 120),Z3881⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5010 u78 78),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1203,Z5666,Z1203,Z1203⟩,⟨(R u121 Z2126 121),Z7464,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3071⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5177 u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5831,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2261 12),Z7729,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3505⟩,⟨⟨Z653,(R Z5442 u96 96),Z653,Z653⟩,⟨Z1762,Z6963,Z1762,Z1762⟩,(R (R Z2503 u110 110) u128 128),Z3722⟩,⟨⟨Z921,(R Z5579 u93 93),Z921,Z921⟩,⟨(R (R Z1949 u46 46) u54 54),Z7147,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2758,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5052 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5688,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7527,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z5237 u86 86) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1602 u93 93) u96 96),Z6886,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R Z2294 u76 76),Z7778,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3574⟩,⟨⟨(R u7 Z722 7),Z5477,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z6996,Z1818,Z1818⟩,(R u121 Z2551 121),Z3783⟩,⟨⟨Z975,(R Z5600 u96 96),Z975,Z975⟩,⟨(R u7 Z1996 7),Z7217,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 Z2855 120),(R (R Z4906 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5116 u84 84) u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1370,Z5730,Z1370,Z1370⟩,⟨Z2224,Z7596,Z2224,Z2224⟩,Z3373⟩,⟨⟨(R u12 Z503 12),(R Z5256 u86 86),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u65 Z1689 65),Z6903,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2402,Z3641⟩,⟨⟨Z773,(R (R Z5510 u93 93) u96 96),Z773,Z773⟩,⟨(R u68 Z1857 68),Z7060,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z2637 u52 52),Z3835⟩,⟨⟨Z1079,(R Z5621 u96 96),Z1079,Z1079⟩,⟨Z2052,Z7278,Z2052,Z2052⟩,(R u57 Z2941 57),(R (R Z4931 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4985 u78 78) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1163 71),(R Z5646 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z7413,Z2083,Z2083⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z326 71),(R Z5142 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u12 Z1402 12),Z5796,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2249 12),Z7692,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3451⟩,⟨⟨Z602,(R Z5426 u93 93),Z602,Z602⟩,⟨Z1746,Z6936,Z1746,Z1746⟩,Z2452,Z3691⟩,⟨⟨(R u65 Z856 65),(R Z5541 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z7107,Z1914,Z1914⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z4140 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5016 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,Z5671,Z1235,Z1235⟩,⟨Z2151,Z7491,Z2151,Z2151⟩,Z3211⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5192 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1554,Z5843,Z1554,Z1554⟩,⟨Z2271,Z7737,Z2271,Z2271⟩,Z3515⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5448,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1768,Z6973,Z1768,Z1768⟩,Z2507,Z3738⟩,⟨⟨Z938,(R Z5587 u96 96),Z938,Z938⟩,⟨(R (R Z1974 u110 110) u118 118),Z7175,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R Z2767 u118 118) u125 125),(R Z4467 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5071 u84 84) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5693,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2196,Z7535,Z2196,Z2196⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5241 u86 86) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1611,Z6890,Z1611,Z1611⟩,(R (R Z2316 u46 46) u61 61),Z3591⟩,⟨⟨(R u71 Z736 71),Z5486,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1829,Z7004,Z1829,Z1829⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3789⟩,⟨⟨(R (R Z995 u4 4) u52 52),(R Z5606 u96 96),(R (R Z995 u4 4) u52 52),(R (R Z995 u4 4) u52 52)⟩,⟨(R u71 Z2012 71),Z7238,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2862,(R (R Z4910 u78 78) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z5120 u84 84) u96 96),Z267,Z267⟩,⟨Z1376,Z5748,Z1376,Z1376⟩,⟨Z2230,Z7601,Z2230,Z2230⟩,Z3380⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5275 u86 86),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1698 65),Z6910,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2426,Z3649⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R (R Z5515 u93 93) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96),(R (R (R Z805 u76 76) u78 78) u96 96)⟩,⟨(R u68 Z1862 68),Z7068,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u116 Z2644 116),Z3841⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5626 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2057,Z7297,Z2057,Z2057⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4952 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4990 u78 78) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z5656,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z7440,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5155 u84 84),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1412,Z5809,Z1412,Z1412⟩,⟨Z2253,Z7700,Z2253,Z2253⟩,Z3456⟩,⟨⟨Z620,(R Z5432 u96 96),Z620,Z620⟩,⟨Z1753,Z6941,Z1753,Z1753⟩,(R u64 Z2462 64),Z3708⟩,⟨⟨Z876,(R Z5552 u93 93),Z876,Z876⟩,⟨Z1922,Z7128,Z1922,Z1922⟩,(R u120 (R u116 Z2709 116) 120),(R Z4248 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5034 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5676,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7507,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u71 Z369 71),(R Z5220 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1574,Z5855,Z1574,Z1574⟩,⟨Z2279,Z7754,Z2279,Z2279⟩,Z3528⟩,⟨⟨Z705,Z5453,Z705,Z705⟩,⟨Z1790,Z6978,Z1790,Z1790⟩,(R u121 Z2535 121),Z3756⟩,⟨⟨Z958,(R Z5591 u96 96),Z958,Z958⟩,⟨(R u7 Z1981 7),Z7191,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2836,Z4492⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z5096 u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1349,Z5698,Z1349,Z1349⟩,⟨Z2212,Z7582,Z2212,Z2212⟩,Z3318⟩,⟨⟨(R u12 Z444 12),(R (R Z5246 u86 86) u96 96),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1623,Z6894,Z1623,Z1623⟩,Z2334,Z3596⟩,⟨⟨(R u71 Z745 71),Z5495,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1844 u4 4) u52 52),Z7017,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,(R u116 Z2590 116),Z3805⟩,⟨⟨Z1044,(R Z5610 u96 96),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z7248,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2869,(R (R Z4919 u78 78) u84 84)⟩⟩,⟨⟨⟨Z271,(R (R Z5125 u84 84) u96 96),Z271,Z271⟩,⟨Z1386,Z5766,Z1386,Z1386⟩,⟨Z2235,Z7634,Z2235,Z2235⟩,Z3386⟩,⟨⟨(R Z545 u67 67),(R Z5291 u86 86),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u65 Z1704 65),Z6917,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2430,Z3661⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z5520 u93 93) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z1879,Z7074,Z1879,Z1879⟩,(R u116 Z2649 116),Z3860⟩,⟨⟨(R u7 Z1132 7),(R Z5631 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),Z7302,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2961 121),(R Z4956 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),(R Z5637 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2071,Z7357,Z2071,Z2071⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z317 7),(R Z5130 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,Z5773,Z1391,Z1391⟩,⟨Z2241,Z7647,Z2241,Z2241⟩,Z3437⟩,⟨⟨(R u12 Z558 12),(R Z5312 u86 86),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1728,Z6923,Z1728,Z1728⟩,Z2439,Z3671⟩,⟨⟨(R u65 Z843 65),(R Z5525 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1898,Z7084,Z1898,Z1898⟩,Z2657,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4997 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1184,Z5663,Z1184,Z1184⟩,⟨(R u121 Z2121 121),Z7449,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z342 7),(R Z5171 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,Z5826,Z1461,Z1461⟩,⟨(R u12 Z2258 12),Z7719,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3500⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5438 u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1759,Z6955,Z1759,Z1759⟩,Z2487,Z3716⟩,⟨⟨(R u90 Z910 90),(R Z5571 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1931,Z7140,Z1931,Z1931⟩,(R (R Z2741 u54 54) u61 61),(R Z4408 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5041 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5683,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7518,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z5234 u86 86) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1598,Z5871,Z1598,Z1598⟩,⟨(R Z2291 u76 76),Z7771,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3546⟩,⟨⟨(R u7 Z716 7),Z5469,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u67 67),Z6992,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u121 Z2547 121),Z3778⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5597 u96 96),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1992 7),Z7205,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2852 120),Z4716⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5113 u84 84) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1364,Z5715,Z1364,Z1364⟩,⟨Z2220,Z7592,Z2220,Z2220⟩,Z3339⟩,⟨⟨Z493,(R Z5251 u86 86),Z493,Z493⟩,⟨(R u1 Z1663 1),Z6900,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2346 u110 110) u125 125),Z3620⟩,⟨⟨Z758,Z5504,Z758,Z758⟩,⟨(R u116 Z1850 116),Z7056,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2632,Z3825⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z5616 u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2035,Z7261,Z2035,Z2035⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4926 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4982 u78 78) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),(R Z5642 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2075 120),Z7407,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z322 71),(R Z5136 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1399,Z5788,Z1399,Z1399⟩,⟨Z2245,Z7674,Z2245,Z2245⟩,Z3446⟩,⟨⟨(R u12 (R Z571 u4 4) 12),(R Z5422 u93 93),(R u12 (R Z571 u4 4) 12),(R u12 (R Z571 u4 4) 12)⟩,⟨Z1740,Z6928,Z1740,Z1740⟩,Z2446,Z3679⟩,⟨⟨(R u65 Z851 65),(R Z5530 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z7097,Z1905,Z1905⟩,(R u116 Z2694 116),(R (R Z4072 u78 78) u96 96)⟩⟩,⟨⟨⟨Z35,(R Z5012 u78 78),Z35,Z35⟩,⟨(R Z1205 u56 56),Z5667,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2128 121),Z7470,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u71 Z362 71),(R Z5181 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5833,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2262 12),Z7733,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3506⟩,⟨⟨Z654,Z5443,Z654,Z654⟩,⟨Z1763,Z6964,Z1763,Z1763⟩,(R (R Z2504 u110 110) u128 128),Z3733⟩,⟨⟨Z924,(R Z5580 u93 93),Z924,Z924⟩,⟨Z1951,Z7158,Z1951,Z1951⟩,Z2761,(R Z4444 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5056 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5689,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7531,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z5238 u86 86) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u96 96),Z6887,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2295,Z7787,Z2295,Z2295⟩,Z3575⟩,⟨⟨(R u7 Z723 7),Z5479,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z6997,Z1819,Z1819⟩,Z2556,Z3784⟩,⟨⟨Z981,(R Z5601 u96 96),Z981,Z981⟩,⟨(R u7 Z1997 7),Z7218,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2856 120),(R (R (R Z4907 u78 78) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5117 u84 84) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,Z5736,Z1372,Z1372⟩,⟨Z2225,Z7597,Z2225,Z2225⟩,Z3375⟩,⟨⟨Z519,(R Z5257 u86 86),Z519,Z519⟩,⟨(R u65 Z1692 65),Z6905,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2413,Z3642⟩,⟨⟨Z774,(R (R Z5511 u93 93) u96 96),Z774,Z774⟩,⟨(R u116 Z1858 116),Z7061,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u116 Z2640 116),Z3837⟩,⟨⟨Z1082,(R Z5623 u96 96),Z1082,Z1082⟩,⟨(R Z2053 u56 56),Z7293,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2945 57),(R (R Z4932 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4986 u78 78) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1165 71),(R Z5648 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z7419,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z330 71),(R Z5146 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1403,Z5798,Z1403,Z1403⟩,⟨Z2250,Z7693,Z2250,Z2250⟩,Z3452⟩,⟨⟨Z605,(R Z5427 u93 93),Z605,Z605⟩,⟨Z1749,Z6937,Z1749,Z1749⟩,Z2453,Z3692⟩,⟨⟨Z859,(R Z5544 u93 93),Z859,Z859⟩,⟨Z1919,Z7110,Z1919,Z1919⟩,(R u120 (R u116 Z2703 116) 120),(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5019 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),Z5672,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7492,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u64 Z3218 64)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5208 u86 86) u93 93),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1557,Z5845,Z1557,Z1557⟩,⟨Z2273,Z7742,Z2273,Z2273⟩,Z3519⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5449,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1773,Z6974,Z1773,Z1773⟩,(R u57 Z2509 57),Z3739⟩,⟨⟨Z940,(R Z5588 u96 96),Z940,Z940⟩,⟨(R (R Z1975 u110 110) u118 118),Z7184,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2769 u118 118) u125 125),(R Z4468 u96 96)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z5088 u84 84) u93 93),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1341,Z5694,Z1341,Z1341⟩,⟨Z2198,Z7568,Z2198,Z2198⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u65 Z431 65),(R (R Z5242 u86 86) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1612,Z6891,Z1612,Z1612⟩,(R (R Z2318 u46 46) u61 61),Z3593⟩,⟨⟨(R u71 Z739 71),Z5487,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1839 u52 52),Z7005,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R Z2585 u54 54) u58 58),Z3791⟩,⟨⟨(R (R Z996 u4 4) u52 52),(R Z5607 u96 96),(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,⟨(R u71 Z2013 71),Z7239,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2863,(R (R Z4913 u78 78) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z5121 u84 84) u96 96),Z268,Z268⟩,⟨Z1378,Z5752,Z1378,Z1378⟩,⟨Z2232,Z7608,Z2232,Z2232⟩,Z3382⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5278 u86 86),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u65 Z1700 65),Z6911,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2427,Z3651⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5516 u93 93) u96 96),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z7070,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u116 Z2645 116),Z3854⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5627 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2058,Z7298,Z2058,Z2058⟩,(R u121 Z2955 121),(R (R Z4953 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4992 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),Z5657,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z7441,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z334,(R Z5158 u84 84),Z334,Z334⟩,⟨(R u12 Z1413 12),Z5810,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2254,Z7701,Z2254,Z2254⟩,Z3458⟩,⟨⟨Z621,(R Z5433 u96 96),Z621,Z621⟩,⟨Z1755,Z6942,Z1755,Z1755⟩,Z2463,Z3710⟩,⟨⟨Z877,(R Z5557 u93 93),Z877,Z877⟩,⟨Z1923,Z7132,Z1923,Z1923⟩,(R u116 (R Z2716 u84 84) 116),(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5036 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1276 121),Z5678,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2164,Z7508,Z2164,Z2164⟩,Z3254⟩,⟨⟨(R u71 Z370 71),(R Z5221 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1577,Z5858,Z1577,Z1577⟩,⟨Z2280,Z7759,Z2280,Z2280⟩,Z3530⟩,⟨⟨(R u7 Z707 7),Z5460,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z6982,Z1791,Z1791⟩,(R u121 Z2538 121),Z3757⟩,⟨⟨Z961,(R Z5592 u96 96),Z961,Z961⟩,⟨(R u7 Z1984 7),Z7192,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2837,Z4548⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z5100 u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1352,Z5700,Z1352,Z1352⟩,⟨Z2214,Z7588,Z2214,Z2214⟩,Z3319⟩,⟨⟨(R u12 Z453 12),(R Z5247 u86 86),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u64 Z1624 64),Z6895,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2336,Z3610⟩,⟨⟨(R u71 Z746 71),Z5497,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1845,Z7037,Z1845,Z1845⟩,Z2596,Z3806⟩,⟨⟨Z1046,(R Z5611 u96 96),Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z7252,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2877,(R (R Z4922 u78 78) u86 86)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5126 u84 84) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1387,Z5768,Z1387,Z1387⟩,⟨Z2236,Z7635,Z2236,Z2236⟩,Z3388⟩,⟨⟨(R u12 Z547 12),(R Z5296 u86 86),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1712,Z6918,Z1712,Z1712⟩,Z2431,Z3663⟩,⟨⟨(R u1 Z814 1),(R Z5521 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z7075,Z1893,Z1893⟩,Z2651,Z3861⟩,⟨⟨(R u7 Z1135 7),(R Z5632 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,Z7303,Z2067,Z2067⟩,(R u121 Z2962 121),(R Z4959 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4977 u78 78) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),(R Z5638 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2072 120),Z7358,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z318 71),(R Z5131 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,Z5777,Z1392,Z1392⟩,⟨Z2242,Z7649,Z2242,Z2242⟩,Z3439⟩,⟨⟨(R u12 Z559 12),(R (R Z5418 u93 93) u96 96),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1729,Z6924,Z1729,Z1729⟩,Z2441,Z3672⟩,⟨⟨(R u65 Z845 65),(R Z5526 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,Z7086,Z1900,Z1900⟩,Z2659,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5000 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,Z5664,Z1193,Z1193⟩,⟨(R u121 Z2123 121),Z7453,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z343 7),(R Z5173 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1464,Z5827,Z1464,Z1464⟩,⟨Z2259,Z7723,Z2259,Z2259⟩,Z3501⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5439 u96 96),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1760,Z6961,Z1760,Z1760⟩,Z2489,Z3718⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5575 u93 93),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1937,Z7141,Z1937,Z1937⟩,(R (R Z2744 u54 54) u61 61),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5045 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5685,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7522,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z5235 u86 86) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1600 u93 93) u96 96),Z6884,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2292 u76 76),Z7772,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3547⟩,⟨⟨(R u7 Z719 7),Z5471,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1816 u67 67),Z6993,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u121 Z2548 121),Z3780⟩,⟨⟨(R Z969 u67 67),(R Z5598 u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1993 7),Z7206,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2853 120),Z4732⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5114 u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1365,Z5717,Z1365,Z1365⟩,⟨Z2222,Z7593,Z2222,Z2222⟩,Z3341⟩,⟨⟨(R u12 Z497 12),(R Z5252 u86 86),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u1 Z1666 1),Z6901,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2347 u125 125),Z3633⟩,⟨⟨(R u12 Z770 12),Z5508,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u116 Z1852 116),Z7058,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R Z2634 u52 52),Z3830⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z5618 u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2041,Z7266,Z2041,Z2041⟩,(R u57 Z2939 57),(R (R Z4927 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4983 u78 78) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1158 71),(R Z5643 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2076 120),Z7408,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z324 71),(R Z5137 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u12 Z1400 12),Z5789,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u12 Z2246 12),Z7688,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3447⟩,⟨⟨(R u12 (R Z572 u4 4) 12),(R Z5424 u93 93),(R u12 (R Z572 u4 4) 12),(R u12 (R Z572 u4 4) 12)⟩,⟨Z1743,Z6932,Z1743,Z1743⟩,Z2449,Z3689⟩,⟨⟨(R u65 Z853 65),(R Z5531 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1909,Z7098,Z1909,Z1909⟩,(R u116 Z2695 116),(R Z4096 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5013 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1207 u56 56),Z5668,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2131,Z7475,Z2131,Z2131⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z363 71),(R Z5185 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5837,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2269,Z7734,Z2269,Z2269⟩,Z3509⟩,⟨⟨Z657,Z5446,Z657,Z657⟩,⟨Z1764,Z6965,Z1764,Z1764⟩,(R Z2505 u128 128),Z3735⟩,⟨⟨Z926,(R Z5582 u93 93),Z926,Z926⟩,⟨(R (R Z1971 u110 110) u118 118),Z7173,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2764,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5060 u84 84) u86 86) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 Z1328 90),Z5691,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2189,Z7532,Z2189,Z2189⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5239 u86 86) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1604 u96 96),Z6888,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2310,Z7833,Z2310,Z2310⟩,Z3579⟩,⟨⟨(R u7 Z725 7),Z5480,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1820,Z7001,Z1820,Z1820⟩,Z2560,Z3786⟩,⟨⟨(R Z992 u52 52),(R Z5603 u96 96),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R u71 Z2007 71),Z7232,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 Z2859 120),(R (R (R Z4908 u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5118 u84 84) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,Z5741,Z1373,Z1373⟩,⟨Z2226,Z7598,Z2226,Z2226⟩,Z3376⟩,⟨⟨Z535,(R Z5266 u86 86),Z535,Z535⟩,⟨(R u65 Z1694 65),Z6908,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2423,Z3644⟩,⟨⟨(R u12 Z777 12),(R (R Z5512 u93 93) u96 96),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u68 Z1859 68),Z7063,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u116 Z2642 116),Z3839⟩,⟨⟨Z1088,(R Z5624 u96 96),Z1088,Z1088⟩,⟨(R Z2054 u56 56),Z7294,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z2946 57),(R (R Z4933 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4987 u78 78) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1167 71),(R Z5649 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z7430,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z331 71),(R Z5150 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u12 Z1404 12),Z5800,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2251 12),Z7697,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3454⟩,⟨⟨Z609,(R Z5429 u93 93),Z609,Z609⟩,⟨Z1750,Z6938,Z1750,Z1750⟩,Z2454,Z3696⟩,⟨⟨Z864,(R Z5549 u93 93),Z864,Z864⟩,⟨Z1920,Z7119,Z1920,Z1920⟩,(R u120 (R u116 Z2704 116) 120),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5021 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5673,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7503,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5209 u86 86) u96 96),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1560,Z5848,Z1560,Z1560⟩,⟨Z2274,Z7743,Z2274,Z2274⟩,Z3522⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5450,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1787,Z6975,Z1787,Z1787⟩,(R u57 Z2512 57),Z3750⟩,⟨⟨Z942,(R Z5589 u96 96),Z942,Z942⟩,⟨(R (R Z1976 u110 110) u118 118),Z7188,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2770 u118 118) u125 125),Z4477⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z5089 u84 84) u96 96),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1346,Z5696,Z1346,Z1346⟩,⟨Z2207,Z7572,Z2207,Z2207⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z436,(R (R Z5243 u86 86) u96 96),Z436,Z436⟩,⟨Z1614,Z6892,Z1614,Z1614⟩,(R (R Z2320 u46 46) u61 61),Z3594⟩,⟨⟨(R u71 Z740 71),Z5492,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1842 u4 4) u52 52),Z7006,(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3801⟩,⟨⟨Z1023,(R Z5608 u96 96),Z1023,Z1023⟩,⟨(R u71 Z2016 71),Z7244,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2865,(R (R Z4914 u78 78) u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z5122 u84 84) u96 96),Z269,Z269⟩,⟨Z1379,Z5754,Z1379,Z1379⟩,⟨Z2233,Z7614,Z2233,Z2233⟩,Z3384⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5283 u86 86),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1701 65),Z6912,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2428,Z3656⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R (R Z5517 u93 93) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96),(R (R (R Z807 u76 76) u78 78) u96 96)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7072,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u116 Z2646 116),Z3858⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5628 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u120 Z2059 120),Z7299,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2956 121),(R Z4954 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4994 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1174 71),Z5658,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z7444,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z336 7),(R Z5163 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u12 Z1414 12),Z5812,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u12 Z2255 12),Z7708,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3472⟩,⟨⟨Z625,(R Z5434 u96 96),Z625,Z625⟩,⟨Z1756,Z6949,Z1756,Z1756⟩,(R u64 Z2464 64),Z3712⟩,⟨⟨(R Z885 u26 26),(R Z5558 u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1924,Z7133,Z1924,Z1924⟩,Z2719,Z4356⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5037 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1277 121),Z5680,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2166,Z7513,Z2166,Z2166⟩,Z3255⟩,⟨⟨Z387,(R (R (R Z5222 u86 86) u93 93) u96 96),Z387,Z387⟩,⟨Z1578,Z5862,Z1578,Z1578⟩,⟨Z2285,Z7760,Z2285,Z2285⟩,Z3531⟩,⟨⟨(R u7 Z710 7),Z5462,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1796,Z6983,Z1796,Z1796⟩,(R u121 Z2541 121),Z3763⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5593 u96 96),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),Z7193,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2838,Z4584⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z5101 u84 84),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1358,Z5701,Z1358,Z1358⟩,⟨Z2216,Z7589,Z2216,Z2216⟩,Z3321⟩,⟨⟨(R u90 Z476 90),(R Z5248 u86 86),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u64 Z1626 64),Z6896,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R (R Z2342 u110 110) u125 125),Z3611⟩,⟨⟨(R u71 Z748 71),Z5498,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1846,Z7044,Z1846,Z1846⟩,(R u116 Z2602 116),Z3822⟩,⟨⟨Z1049,(R Z5612 u96 96),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z7257,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 (R u116 Z2910 116) 120),(R (R (R Z4923 u78 78) u86 86) u93 93)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R Z5127 u84 84),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1388,Z5769,Z1388,Z1388⟩,⟨Z2237,Z7638,Z2237,Z2237⟩,Z3390⟩,⟨⟨(R u12 Z549 12),(R Z5301 u86 86),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1723,Z6919,Z1723,Z1723⟩,Z2433,Z3665⟩,⟨⟨(R u1 Z817 1),(R Z5522 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z7077,Z1894,Z1894⟩,Z2652,Z3862⟩,⟨⟨(R u7 Z1137 7),(R Z5633 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2068 120),Z7322,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2963 121),(R Z4962 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23611 ok23611)
