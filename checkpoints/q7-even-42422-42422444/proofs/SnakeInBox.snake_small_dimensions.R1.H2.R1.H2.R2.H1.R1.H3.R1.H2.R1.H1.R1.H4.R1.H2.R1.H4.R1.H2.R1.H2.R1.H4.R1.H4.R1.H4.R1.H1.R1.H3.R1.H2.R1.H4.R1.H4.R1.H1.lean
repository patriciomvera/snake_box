import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s34791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 7674737328758622568468) (lf 57349)) (node (lf 11208532131) (lf 475164) (lf 8191327247407931654200) (lf 11208532131)) (node (lf 13490495625) (lf 109955995090996) (lf 13490495625) (lf 13490495625)) (node (lf 15503777959) (lf 5682272789415183171592) (lf 15503777959) (lf 15503777959))) (node (node (lf 900799099506311300) (lf 112159514787868) (lf 7674728322658879438870) (lf 900799099506311300)) (node (lf 7449468971) (lf 1053958868151468060) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 954863182332723254) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 7674674271766769500168) (lf 811059) (lf 811059))) (node (node (lf 14026940553) (lf 128651921014828) (lf 7453250305681208459296) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 14630469690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511405016791359471638) (lf 9371864833728054919240) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227913) (lf 6272613637970259607564) (lf 3227913) (lf 3227913))) (node (node (lf 5973155861) (lf 981896878281670732) (lf 7969849215037097885734) (lf 5973155861)) (node (lf 117111747289283) (lf 119852807651372) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195679) (lf 1026940568519524438) (lf 123710025195679) (lf 123710025195679)) (node (lf 3473717) (lf 6789095454835348815892) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597573) (lf 3359083) (lf 7453178242589612261398) (lf 1597573)) (node (lf 10773348923200854310916) (lf 123151745122332) (lf 8781623064364780814404) (lf 10773348923200854310916)) (node (lf 120410282221763) (lf 1144024264971190324) (lf 120410282221763) (lf 120410282221763)) (node (lf 1876169) (lf 6125012661583527231496) (lf 1876169) (lf 1876169))) (node (node (lf 24740957888517) (lf 136348502523932) (lf 6789122479731647971354) (lf 24740957888517)) (node (lf 1369121227842879504) (lf 1144037459110920220) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573321) (lf 8412724203990356328502) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800663) (lf 7969885227341442498568) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 5771788299) (lf 7674737335355692335136) (lf 10403111059)) (node (lf 11732412989545260630046) (lf 116561923440716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 5973385289) (lf 8265123239698251857992) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 7231871351402665394188) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 1053958870366240852) (lf 7010591503803715354666) (lf 981871590588432522)) (node (lf 8412670172895966150788) (lf 128649974464556) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338081) (lf 8412724223781565628506) (lf 6510338081) (lf 6510338081)) (node (lf 3350935) (lf 7674566191972782178324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 6493992586751244533782) (lf 1409392645)) (node (lf 1035923583015338118) (lf 139646432870428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12248998395249496195084) (lf 136347495612468) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857655943338) (lf 7453205256490795139080) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187979) (lf 13422911560) (lf 7010528444612839030810) (lf 1187979)) (node (lf 1387139475112869908) (lf 15301640236) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107603027) (lf 1026930672914726970) (lf 6107603027) (lf 6107603027)) (node (lf 16711884985) (lf 6789068428839538032652) (lf 16711884985) (lf 16711884985))) (node (node (lf 116558232961156) (lf 1035927978913873974) (lf 6789194542823244169252) (lf 116558232961156)) (node (lf 12819308705) (lf 15033172054) (lf 12819308705) (lf 12819308705)) (node (lf 1794139) (lf 9371981927318366765128) (lf 1794139) (lf 1794139)) (node (lf 3211553) (lf 7674674273965792755724) (lf 3211553) (lf 3211553))) (node (node (lf 6375612447) (lf 139647305891926) (lf 7453313364872084783152) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 1008922871206674476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772459235) (lf 9372063007504822370404) (lf 15772459235) (lf 15772459235)) (node (lf 3244363) (lf 7231871355800711905300) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7231862348606289805445) (lf 119856096296967) (lf 7453277321781414592534) (lf 7231862348606289805445)) (node (lf 128654337392778) (lf 981894675969933340) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465223) (lf 954863182198292534) (lf 5436465223) (lf 5436465223)) (node (lf 17114718383) (lf 7231871349203642138632) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 15704612970) (lf 8191264180520473935898) (lf 1140957193)) (node (lf 135802505339063) (lf 16643981364) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530389) (lf 1117015860944044090) (lf 119311307530389) (lf 119311307530389)) (node (lf 991329) (lf 7453160222693544607756) (lf 991329) (lf 991329))) (node (node (lf 819742003734659206) (lf 139646432919563) (lf 7969885242734605287460) (lf 819742003734659206)) (node (lf 13624713411) (lf 139653010145376) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 1026937269984608340) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 6124994653782087483412) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 1117018060974129252) (lf 7453367412465659838520) (lf 14966841503)) (node (lf 12101460469257547055112) (lf 1053968763756265516) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369543845) (lf 5534689829625983565832) (lf 15369543845) (lf 15369543845)) (node (lf 3391829) (lf 7305739396888977145876) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 8191264177221939052564) (lf 548871)) (node (lf 11476983971) (lf 14630469660) (lf 7453367415764194721854) (lf 11476983971)) (node (lf 14564270217) (lf 119852807700532) (lf 14564270217) (lf 14564270217)) (node (lf 135805726941383) (lf 6272568599774962565128) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1138699) (lf 9060401180) (lf 7969885235038023893014) (lf 1138699)) (node (lf 11879702699) (lf 123151745466396) (lf 11879702699) (lf 11879702699)) (node (lf 44535523156041) (lf 8634031089679745056822) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023635) (lf 7231979435594699227144) (lf 2023635) (lf 2023635))) (node (node (lf 7674638256168252833928) (lf 136348770959404) (lf 7231952427191074488352) (lf 7674638256168252833928)) (node (lf 8120639543) (lf 16643981370) (lf 8120639543) (lf 8120639543)) (node (lf 66526426882133) (lf 8412670170690432434248) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 7305631306099873546252) (lf 3195149) (lf 3195149))) (node (node (lf 5973155849) (lf 1117004865827602439) (lf 7674728331454972461094) (lf 5973155849)) (node (lf 125907840344261) (lf 139646432870444) (lf 125907840344261) (lf 125907840344261)) (node (lf 140202699612319) (lf 1053965465221333078) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408183) (lf 7453178241490100633620) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3260783) (lf 6051252714582900473878) (lf 1204363)) (node (lf 125355399856260) (lf 100059182432284) (lf 8191327255104513048646) (lf 125355399856260)) (node (lf 129207314768067) (lf 116554004594740) (lf 129207314768067) (lf 129207314768067)) (node (lf 1925227) (lf 7305604282303086018568) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 139647305891868) (lf 7453205266386399789082) (lf 81000833945388945089052676)) (node (lf 167129056116752) (lf 1117021358502264860) (lf 167129056116752) (lf 167129056116752)) (node (lf 14027432137) (lf 8486529194683838267446) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 7969903241739952013320) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 136348502523956) (lf 7674755349754201849888) (lf 14161240211)) (node (lf 12819292335) (lf 126457528238156) (lf 12819292335) (lf 12819292335)) (node (lf 8120967257) (lf 9150566955237920948296) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 7010528436916257636364) (lf 3408153) (lf 3408153))) (node (node (lf 18143888236565) (lf 1144030862645379156) (lf 8191183124523274141738) (lf 18143888236565)) (node (lf 47833655337027) (lf 954873077803057196) (lf 47833655337027) (lf 47833655337027)) (node (lf 123710025179297) (lf 9150639022727563657306) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342661) (lf 6125057704176870785044) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 6789149499130388987926) (lf 4630683653)) (node (lf 1400875) (lf 954863182198259740) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1117012562409111604) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324327) (lf 6125057697579801018376) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 1106006) (lf 7231952423892539605018) (lf 1695889)) (node (lf 34638441930791) (lf 17046683692) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 1144024264971190330) (lf 14295916691) (lf 14295916691)) (node (lf 8523604031) (lf 7453151215494289850380) (lf 8523604031) (lf 8523604031))) (node (node (lf 14228299908) (lf 1144014370239397942) (lf 7305739405685070168100) (lf 14228299908)) (node (lf 1450145) (lf 16643981398) (lf 1450145) (lf 1450145)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 7231979437793722482700) (lf 3326241) (lf 3326241))) (node (node (lf 4228112407) (lf 1053962168901124186) (lf 8781478938181588418608) (lf 4228112407)) (node (lf 1646665) (lf 1144030862041055276) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 5460866824533992112136) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 6494019607249497178132) (lf 3391821) (lf 3391821)))) (node (node (node (lf 319495) (lf 1138716) (lf 7305739397988488773654) (lf 319495)) (node (lf 26941055082509) (lf 1053952271081603100) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1144014369366425654) (lf 6375989323) (lf 6375989323)) (node (lf 140203773452495) (lf 7969741112153366380552) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731785) (lf 17046757502) (lf 6493992592248802672672) (lf 2214731785)) (node (lf 105015642841255) (lf 112162400469046) (lf 105015642841255) (lf 105015642841255)) (node (lf 118761551708308) (lf 1117018059967332410) (lf 118761551708308) (lf 118761551708308)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139))) (node (node (lf 5972877333) (lf 954873081494143048) (lf 8191120071929467584550) (lf 5972877333)) (node (lf 14161600707) (lf 139653278580836) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701911) (lf 9150566961834990714964) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391789) (lf 7010438369321756573716) (lf 3391789) (lf 3391789))) (node (node (lf 53328528777233) (lf 1144039658134208523) (lf 8781532985775163473976) (lf 53328528777233)) (node (lf 13490512069) (lf 1144050653250650156) (lf 13490512069) (lf 13490512069)) (node (lf 56631493189671) (lf 6124985639985762959368) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 8191183112428646236180) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 8191327227616722354196) (lf 286739)) (node (lf 15235113123) (lf 15704342556) (lf 7674755366246876266558) (lf 15235113123)) (node (lf 58829979623499) (lf 139646432919604) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 7231799291609604079624) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 614411) (lf 119852807454731) (lf 8191264178321450680342) (lf 614411)) (node (lf 11745452199) (lf 1008926169741606940) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 1008906378532274230) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 7969849198544423469064) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 9060171828) (lf 8191183119025716002848) (lf 5570207763)) (node (lf 34638576050203) (lf 13422477384) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288983) (lf 9371900862525073948744) (lf 6510288983) (lf 6510288983)) (node (lf 3326221) (lf 6272631652368769122316) (lf 3326221) (lf 3326221))) (node (node (lf 32437539397651) (lf 1144026464867303500) (lf 8191246172719034187814) (lf 32437539397651)) (node (lf 125908377247941) (lf 100061329932332) (lf 125908377247941) (lf 125908377247941)) (node (lf 9371954918371161129118) (lf 1117018059967332438) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440955) (lf 6051252713483388846100) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3482023) (lf 6789122477532624715798) (lf 1597587)) (node (lf 1368103) (lf 116553870114844) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 1035944469373550644) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1630361895557480490) (lf 8191047997842755108872) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 79174300680324) (lf 425995) (lf 6272631660065350516762) (lf 79174300680324)) (node (lf 3691421747) (lf 12214255660) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 9150639002936354357302) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 8781623031379431981064) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704425491) (lf 100064618299446) (lf 8191291205416773091360) (lf 5704425491)) (node (lf 17114325151) (lf 14227783764) (lf 17114325151) (lf 17114325151)) (node (lf 136903762026697) (lf 8634085142770878251080) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277083) (lf 7674611223571009454092) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305635348) (lf 123151745466379) (lf 7453376411968333201450) (lf 1279039888305635348)) (node (lf 56630687899719) (lf 1035937872303685676) (lf 56630687899719) (lf 56630687899719)) (node (lf 123709958062240) (lf 9150612004428334268512) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260743) (lf 7305649324896429572116) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 6789167513528898502678) (lf 11074084997)) (node (lf 58827831877675) (lf 1053942375476805660) (lf 58827831877675) (lf 58827831877675)) (node (lf 114362968260804) (lf 1117015860944044084) (lf 114362968260804) (lf 114362968260804)) (node (lf 110621361574202983892762670) (lf 7231862342004387381256) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302663) (lf 15033491552) (lf 7969822186842263846938) (lf 1302663)) (node (lf 34638307581975) (lf 13690830900) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 1008922871206674490) (lf 1744981) (lf 1744981)) (node (lf 140204310257855) (lf 8781316788803793485836) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3691241495) (lf 119852807700491) (lf 8191183121224739258404) (lf 3691241495)) (node (lf 4765294659) (lf 126458467762266) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066907) (lf 9150593979034708475980) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309861) (lf 7969876222341210996748) (lf 3309861) (lf 3309861))) (node (node (lf 10805829783) (lf 1144034161448697946) (lf 7674755358550294872112) (lf 10805829783)) (node (lf 48933703852103) (lf 136347495612460) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876069) (lf 6051162634893771505672) (lf 1876069) (lf 1876069)) (node (lf 3539277) (lf 7674611227969055965204) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1368199) (lf 3489890315) (lf 8191183113528157863958) (lf 1368199)) (node (lf 1351106279510409228) (lf 1008918473160097820) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 8043681236124437119030) (lf 7449862223) (lf 7449862223)) (node (lf 1958065) (lf 8191120055436793167880) (lf 1958065) (lf 1958065))) (node (node (lf 5436088337) (lf 3892674571) (lf 7453223284083444187168) (lf 5436088337)) (node (lf 135802505322663) (lf 123157516910646) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775721031) (lf 7822338331533634011208) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293443) (lf 6789095450437302304780) (lf 3293443) (lf 3293443))) (node (node (lf 3825393673) (lf 1008916276754251848) (lf 7231952430489609371686) (lf 3825393673)) (node (lf 1613893) (lf 136355146301546) (lf 1613893) (lf 1613893)) (node (lf 69825364451415) (lf 8634085149367948017748) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 7674521155976508391444) (lf 3178801) (lf 3178801))) (node (node (lf 123156108132496) (lf 1144042956669141003) (lf 8191246182614638837816) (lf 123156108132496)) (node (lf 114912455614601) (lf 954863182198259764) (lf 114912455614601) (lf 114912455614601)) (node (lf 13208400242012121219110) (lf 7010429355525432049672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473751) (lf 8191210134026410508308) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 6272586621870053474326) (lf 1106053)) (node (lf 55528357404707) (lf 100059182366748) (lf 8781541999571487998020) (lf 55528357404707)) (node (lf 99740291233317385788735498) (lf 1008916274136809524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040039) (lf 7969669054559328321544) (lf 2040039) (lf 2040039))) (node (node (lf 1663115) (lf 125353386082332) (lf 8781623039076013375510) (lf 1663115)) (node (lf 16040452263) (lf 1026943867054456860) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 1144014369366655030) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 7969876220142187741192) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 112159514787892) (lf 8191210140623480274976) (lf 10134659219)) (node (lf 1414162721943142426) (lf 126457259802696) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332287332425) (lf 1035937872303800392) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260687) (lf 7969732107153134878732) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 981901276328181844) (lf 6789194546121779052586) (lf 85232590831888008332066826)) (node (lf 8412670172896167502018) (lf 109955995090988) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690018385) (lf 1144040757645852758) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211583) (lf 7010483405318030360596) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 3473779) (lf 7674566193072293806102) (lf 872488965)) (node (lf 10847144912192639614982) (lf 125351036878876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 119852807929908) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 6789122469836043321352) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 253969) (lf 475147) (lf 6789149501329412243482) (lf 253969)) (node (lf 12282388627) (lf 14227767340) (lf 12282388627) (lf 12282388627)) (node (lf 15101206673) (lf 954873077803057210) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 5704425477) (lf 954863185621057590) (lf 6789167521225479897124) (lf 5704425477)) (node (lf 1564857) (lf 126458065109076) (lf 1564857) (lf 1564857)) (node (lf 136354476007636) (lf 8634103157169387765832) (lf 136354476007636) (lf 136354476007636)) (node (lf 3440925) (lf 7969786150348663422988) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 136348502523990) (lf 7969903260431649685546) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 1117004865827602476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 9371981940512506298464) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 8191093040436098662420) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221601413) (lf 1105931) (lf 7969759134248457289750) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 136347495383068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 1144040757645852724) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943791) (lf 7969732104954111623176) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 15301640203) (lf 7453376403172240179226) (lf 1695903)) (node (lf 101717107957927) (lf 15033172020) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544182333624451366932) (lf 125351037157434) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140204243140798) (lf 6272568601973985820684) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 819742003734659206) (lf 136348502523962) (lf 7453367401470543560740) (lf 819742003734659206)) (node (lf 5570617411) (lf 125359358771296) (lf 5570617411) (lf 5570617411)) (node (lf 122060489244826) (lf 9371999943915899535436) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260711) (lf 8781559983183671934988) (lf 3260711) (lf 3260711))) (node (node (lf 12819095707) (lf 1117015860944044043) (lf 7969849224932702535736) (lf 12819095707)) (node (lf 44535120437257) (lf 1053965465221333036) (lf 44535120437257) (lf 44535120437257)) (node (lf 1603336999258325028) (lf 7231754255613330292744) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260753) (lf 7453277320681902964756) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4899086345) (lf 9328607260) (lf 8191210135125922136086) (lf 4899086345)) (node (lf 4228259887) (lf 981901273039798300) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 8633977046484216512566) (lf 16040730831) (lf 16040730831)) (node (lf 974947) (lf 7010591485112017682440) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 119852807585799) (lf 6789149504627947126816) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 139650191573046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 8412634141893413404744) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 7453178237092054122508) (lf 3547567) (lf 3547567))) (node (node (lf 3825475605) (lf 954875280248963148) (lf 7969822193439333613606) (lf 3825475605)) (node (lf 55531042086981) (lf 109955995041836) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424664121374) (lf 9150621005030519259220) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309873) (lf 6051225691885624573972) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 1144050654123114616) (lf 8191264197013148352568) (lf 2886000675)) (node (lf 14027399365) (lf 1035927976698888244) (lf 14027399365) (lf 14027399365)) (node (lf 16577847527) (lf 7674512142180183867400) (lf 16577847527) (lf 16577847527)) (node (lf 3391835) (lf 7969876226739257507860) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 7969885233938512265236) (lf 155653)) (node (lf 11476967587) (lf 13422362652) (lf 8781623057767711047736) (lf 11476967587)) (node (lf 14564335817) (lf 112155286782004) (lf 14564335817) (lf 14564335817)) (node (lf 131407143526599) (lf 5903633718300100444168) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 109960357789828) (lf 116557292929052) (lf 7969876227838769135638) (lf 109960357789828)) (node (lf 4228243495) (lf 1117009263874179100) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 8043735279319965663286) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 7969822176946659196936) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 128652189450284) (lf 8191120068630932701216) (lf 11879587985)) (node (lf 1515577) (lf 15033172026) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 954873077937373256) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 6789122472035066576908) (lf 3293449) (lf 3293449))) (node (node (lf 3825475593) (lf 1008918476045942860) (lf 8191210143922015158310) (lf 3825475593)) (node (lf 125907840311491) (lf 123151745187884) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202833862863) (lf 1117012562409111638) (lf 140202833862863) (lf 140202833862863)) (node (lf 3506485) (lf 7010456383720266088468) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204359) (lf 3391851) (lf 7674539171474529533974) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 128649974349852) (lf 7674755370644922777670) (lf 88255274414894044026257412)) (node (lf 129206375243971) (lf 1026932871938015284) (lf 129206375243971) (lf 129206375243971)) (node (lf 16711983305) (lf 6272586614173472079880) (lf 16711983305) (lf 16711983305))) (node (node (lf 42334217674757) (lf 136347495137291) (lf 7010483408616565243930) (lf 42334217674757)) (node (lf 1369121227842879504) (lf 1117018059967332380) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448521) (lf 8634085132875273601078) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 8191246156226359771144) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 119852807651339) (lf 7969885240535582031904) (lf 12013723795)) (node (lf 11732696719070832476190) (lf 13690912844) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 8120901717) (lf 8412697192288196706376) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 7453232280287582666764) (lf 3277079) (lf 3277079))) (node (node (lf 119857371897994) (lf 1117009264881107028) (lf 7305739408983605051434) (lf 119857371897994)) (node (lf 8412670172896167501956) (lf 136347495383084) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332287299617) (lf 9150593986731289870426) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 6789140491931134230550) (lf 2483134469)) (node (lf 1035927981061849222) (lf 100059450884124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495239061920104460) (lf 139646433148980) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207784521898) (lf 7674566185375712411656) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187975) (lf 13691347020) (lf 7453250302382673575962) (lf 1187975)) (node (lf 1387137825643986964) (lf 15435874348) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6107619411) (lf 1035937872303685690) (lf 6107619411) (lf 6107619411)) (node (lf 136905708208312) (lf 7010429357724455305228) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14228299922) (lf 1053942377423388726) (lf 7231916400593078714404) (lf 14228299922)) (node (lf 12819243169) (lf 15301640278) (lf 12819243169) (lf 12819243169)) (node (lf 52232909840411) (lf 9150639012831959007304) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 7969822179145682452492) (lf 3244321) (lf 3244321))) (node (node (lf 2080595991) (lf 1008926169741606923) (lf 7674674293757002055728) (lf 2080595991)) (node (lf 1035937878814244998) (lf 1026937269984591916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369789635) (lf 9371999958209550696550) (lf 15369789635) (lf 15369789635)) (node (lf 3260747) (lf 7453232284685629177876) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1105927) (lf 123154631229447) (lf 7969786155846221561878) (lf 1105927)) (node (lf 26941055131685) (lf 1008916274136809500) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1008906378532044854) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 7305658325498614562824) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214731789) (lf 16644104312) (lf 8781559990880253329434) (lf 2214731789)) (node (lf 101717107859607) (lf 17046683700) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 1144037459110920250) (lf 117112149942421) (lf 117112149942421)) (node (lf 211114689232992) (lf 7674521151578461880332) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 2214780949) (lf 139647305891898) (lf 6789167522324991524902) (lf 2214780949)) (node (lf 14161584323) (lf 126459138850916) (lf 14161584323) (lf 14161584323)) (node (lf 53332690034775) (lf 1053958868151484500) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 6272568606372032331796) (lf 3260715) (lf 3260715))) (node (node (lf 1318945) (lf 1117018059967332363) (lf 7674728341350577111096) (lf 1318945)) (node (lf 12101460473106039095304) (lf 1144040757645852716) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 125909249589412) (lf 5682263782215928414216) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424597) (lf 7453313349478921994260) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8781559987581718446100) (lf 155659)) (node (lf 12013854883) (lf 15033171996) (lf 7969876249829001691198) (lf 12013854883)) (node (lf 7969930299079227113608) (lf 123151745237044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 135805726941351) (lf 6493929528659879837704) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 106507) (lf 5771591691) (lf 8191246163922941165590) (lf 106507)) (node (lf 11879702695) (lf 128649974693916) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 9150539923744552026166) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023603) (lf 7305766411889671651336) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 139647305891884) (lf 7305739403486046912544) (lf 1204243)) (node (lf 8120639541) (lf 17046683706) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 8486457146985404858440) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 7453205258689818394636) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028833030750228) (lf 1117004866834595916) (lf 7453376409769309945894) (lf 10330573028833030750228)) (node (lf 112713432342661) (lf 100059450884140) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144037465621479630) (lf 1117015860944044118) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522871) (lf 7674539170375017906196) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3285391) (lf 6125039690877872898070) (lf 1335435)) (node (lf 125355399856260) (lf 3892740124) (lf 8781623065464292442182) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 981901273039798324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030076604459) (lf 7453178234893030866952) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 360459) (lf 7674566195271317061658) (lf 81000834017446539126980612)) (node (lf 1450159) (lf 1144042956669141020) (lf 1450159) (lf 1450159)) (node (lf 114912724066449) (lf 9150611981338590085174) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114800375) (lf 8191264170624869285896) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 136347495333899) (lf 7969903254934091546656) (lf 7748434236364146507923)) (node (lf 12819292319) (lf 128656551526476) (lf 12819292319) (lf 12819292319)) (node (lf 8120901705) (lf 9371927884122838220872) (lf 8120901705) (lf 8120901705)) (node (lf 3490073) (lf 7231889365801174908940) (lf 3490073) (lf 3490073))) (node (node (lf 18143888236557) (lf 1144030862913814612) (lf 7453340383171314171946) (lf 18143888236557)) (node (lf 56629748359235) (lf 109956934729772) (lf 56629748359235) (lf 56629748359235)) (node (lf 123710025113761) (lf 9372063002007264231514) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162439) (lf 6272631656766815633428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 7453232285785140805654) (lf 4630814725)) (node (lf 25841543503907) (lf 981884780365135900) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912724082829) (lf 1144034160575987764) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 6272631650169745866760) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302667) (lf 1138774) (lf 7305739400187512029210) (lf 1302667)) (node (lf 34638441930775) (lf 12214255668) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569923) (lf 1026932871938015290) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 7674512144379207122956) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 109960223064122) (lf 7453313358275015016484) (lf 1237015)) (node (lf 12416589985) (lf 17046683734) (lf 12416589985) (lf 12416589985)) (node (lf 1558297154224209946) (lf 9371900864724097204300) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 7453340366678639755276) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 1117012563415990362) (lf 7453340386469849055280) (lf 6375596055)) (node (lf 44535120453701) (lf 119852807929900) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772442819) (lf 5534653800828964536328) (lf 15772442819) (lf 15772442819)) (node (lf 3440973) (lf 6789167512429386874900) (lf 3440973) (lf 3440973)))) (node (node (node (lf 581639) (lf 9060057116) (lf 7453313350578433622038) (lf 581639)) (node (lf 1351106279510458404) (lf 1117002666804314140) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 7527172402059630149686) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452463) (lf 6494019600652427411464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473609) (lf 17046683659) (lf 6789140497428692369440) (lf 3288473609)) (node (lf 105015642841239) (lf 116560447045686) (lf 105015642841239) (lf 105015642841239)) (node (lf 972894631594852500) (lf 1117019159478976570) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3227907) (lf 6125012663782550487052) (lf 3227907) (lf 3227907))) (node (node (lf 2214780937) (lf 109960223178824) (lf 6789194543922755797030) (lf 2214780937)) (node (lf 15235342531) (lf 128658296356966) (lf 15235342531) (lf 15235342531)) (node (lf 53332690001951) (lf 9371927890719907987540) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440941) (lf 7231799298206673846292) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164884652048) (lf 1117019160485757030) (lf 7453376419664914595896) (lf 10625756950164884652048)) (node (lf 110514274869385) (lf 100059450884148) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029808136231) (lf 6272559592575707807752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 8781478922788425629716) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 5903651740395191353366) (lf 548883)) (node (lf 8338730055520019054755) (lf 16643981340) (lf 8191264200311683235902) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 918844280247222324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892581) (lf 7305586267904576503816) (lf 1892581) (lf 1892581))) (node (node (lf 1155211) (lf 119856096296988) (lf 8781559988681230073878) (lf 1155211)) (node (lf 12819226795) (lf 1026940568519524380) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 1026920777310191670) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 135255098540210) (lf 7305793433487435923464) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1812127763) (lf 3892740107) (lf 8781478929385495396384) (lf 1812127763)) (node (lf 1414164371814629418) (lf 119860189937736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426882121) (lf 981894675970048072) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 6789140486433576091660) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 116557292945492) (lf 7674755353052736733222) (lf 50031738724379)) (node (lf 117111747289221) (lf 981884780365135916) (lf 117111747289221) (lf 117111747289221)) (node (lf 1144037465621381278) (lf 1144039658134208598) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3473723) (lf 6272613642368306118676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3359091) (lf 7231844335302459260950) (lf 1597603)) (node (lf 56628540137507) (lf 5771788316) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634058124478159274122) (lf 1053958868151468084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355938164155175485482) (lf 6051252706886319079432) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 918813498284261508) (lf 1138740) (lf 6493992588950267789338) (lf 918813498284261508)) (node (lf 3959857203) (lf 475180) (lf 3959857203) (lf 3959857203)) (node (lf 15101206729) (lf 9371999931821271629878) (lf 15101206729) (lf 15101206729)) (node (lf 17114783927) (lf 5534689831825006821388) (lf 17114783927) (lf 17114783927))) (node (node (lf 3557007381) (lf 100059450884107) (lf 8781650066171335786528) (lf 3557007381)) (node (lf 140200551833775) (lf 119860995244116) (lf 140200551833775) (lf 140200551833775)) (node (lf 136904298930377) (lf 9150593976835685220424) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293467) (lf 7969759128750899150860) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635340) (lf 123154631229526) (lf 7969885246033140170794) (lf 1279039888305635340)) (node (lf 56630151012419) (lf 1053952271081603116) (lf 56630151012419) (lf 56630151012419)) (node (lf 123709957996704) (lf 9371972933313251541088) (lf 123709957996704) (lf 123709957996704)) (node (lf 3293511) (lf 7453223277486374420500) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 7010528442413815775254) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 109955995090972) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1144037459110920244) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040943847) (lf 7305649318299359805448) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 15033171979) (lf 8191183115727181119514) (lf 1433735)) (node (lf 65424633159703) (lf 14227767348) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972254741) (lf 1117009263874179130) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773386943) (lf 5682272791614206427148) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5838725143) (lf 125351036928011) (lf 8781478931584518651940) (lf 5838725143)) (node (lf 5033730115) (lf 128657491050586) (lf 5033730115) (lf 5033730115)) (node (lf 122610245001371) (lf 9150611993433217990732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 7453376395475658784780) (lf 3162407) (lf 3162407))) (node (node (lf 12819112095) (lf 1026943867054456843) (lf 7969903263730184568880) (lf 12819112095)) (node (lf 44535120453641) (lf 139646433148972) (lf 44535120453641) (lf 44535120453641)) (node (lf 195719848542276) (lf 6272523563778688778248) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178833) (lf 7969759133148945661972) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 9328558108) (lf 8781478923887937257494) (lf 1630343)) (node (lf 1433647) (lf 1117004865827602460) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 8265042165009354391606) (lf 14027448523) (lf 14027448523)) (node (lf 16040730801) (lf 6789194527430081380360) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436219409) (lf 116557561364524) (lf 7674584212968361459744) (lf 5436219409)) (node (lf 135802505322647) (lf 125356540198966) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 918844280918343752) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 5972877321) (lf 1008916277022687304) (lf 7305739406784581795878) (lf 5972877321)) (node (lf 46734412161093) (lf 139653681234026) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825364451407) (lf 9150593983432754987092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211569) (lf 7969669061156398088212) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 1144042957541720170) (lf 8781541992974418231352) (lf 1335331)) (node (lf 14564270279) (lf 100061329932340) (lf 14564270279) (lf 14564270279)) (node (lf 16040911075) (lf 7231790284410349322248) (lf 16040911075) (lf 16040911075)) (node (lf 3490135) (lf 7305793440084505690132) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 6789095455934860443670) (lf 1138821)) (node (lf 55528894275619) (lf 109955994976284) (lf 7969903274725300846660) (lf 55528894275619)) (node (lf 113813212455107) (lf 1026930672914726964) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892553) (lf 8191029983444245594120) (lf 1892553) (lf 1892553))) (node (node (lf 1155085) (lf 125353654517788) (lf 6051252716781923729434) (lf 1155085)) (node (lf 16040583343) (lf 1035951066443415580) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 8265123229802647207990) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147479) (lf 8191237149027105013768) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 116557292929076) (lf 7305793446681575456800) (lf 10403094675)) (node (lf 1564735) (lf 128656283091016) (lf 1564735) (lf 1564735)) (node (lf 66526963769429) (lf 1053952271081717832) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293455) (lf 8781388846397831544844) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897477251082) (lf 1008922874092453972) (lf 7305703380186586021930) (lf 85232590957989897477251082)) (node (lf 7822338331541218279556) (lf 112155286781996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690018337) (lf 1117021358502264918) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 7231844334202947633172) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3506547) (lf 7969714098252183502870) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 126450682724380) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 123151745466420) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 7010483398720960593928) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 1138746) (lf 7453232287984164061210) (lf 647185)) (node (lf 100067571941522) (lf 704556) (lf 100067571941522) (lf 100067571941522)) (node (lf 8265082710607389065360) (lf 109956934729786) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8120901689) (lf 6124985642184786214924) (lf 8120901689) (lf 8120901689))) (node (node (lf 5704687637) (lf 100061329932299) (lf 7231889378995314442276) (lf 5704687637)) (node (lf 1564849) (lf 136353669906516) (lf 1564849) (lf 1564849)) (node (lf 136354006204616) (lf 9150611991234194735176) (lf 136354006204616) (lf 136354006204616)) (node (lf 3490077) (lf 7231952416195958210572) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 136348770959446) (lf 8191264189316566958122) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 1144026463994478636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 9150639026026098540640) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 6272640663966070390804) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074183301) (lf 9060122635) (lf 8191120063133374562326) (lf 11074183301)) (node (lf 95668988559498) (lf 139646432919580) (lf 95668988559498) (lf 95668988559498)) (node (lf 114362968211596) (lf 1117021358502264884) (lf 114362968211596) (lf 114362968211596)) (node (lf 17114718439) (lf 8191093033839028895752) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695919) (lf 15301959780) (lf 7969885237237047148570) (lf 1695919)) (node (lf 101717107957911) (lf 15301640244) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531270608053633044) (lf 128649974693946) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140203706269886) (lf 6493929530858903093260) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 86871553228934) (lf 136347495383051) (lf 7674728330355460833316) (lf 86871553228934)) (node (lf 6644359235) (lf 126458870415456) (lf 6644359235) (lf 6644359235)) (node (lf 122060489179290) (lf 9372062994310682837068) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309863) (lf 5682272796012252938260) (lf 3309863) (lf 3309863))) (node (node (lf 14966579355) (lf 1144037459110920203) (lf 8191210153817619808312) (lf 14966579355)) (node (lf 48933166948361) (lf 1117015860944044076) (lf 48933166948361) (lf 48933166948361)) (node (lf 195719848296484) (lf 7453115184498247565320) (lf 195719848296484) (lf 195719848296484)) (node (lf 3293521) (lf 7674638249566820237332) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064092) (lf 8781505945485701529622) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 1008922871206674460) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 9150485880549023481910) (lf 13893198023) (lf 13893198023)) (node (lf 974931) (lf 7231952413996934955016) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 119856096297004) (lf 7453232291282698944544) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 13422362682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 8486421118188385828936) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 7674539165976971395084) (lf 3383707) (lf 3383707))) (node (node (lf 5972959253) (lf 954875280517398604) (lf 8191183122324250886182) (lf 5972959253)) (node (lf 97926090784102505085681668) (lf 112155286732844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105785658228184424395685918) (lf 9150639019429028773972) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375413) (lf 6125012668180596998164) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 360476) (lf 7969930289725995352120) (lf 3422871587)) (node (lf 114912455598217) (lf 1053942375476805684) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 7969660047360073564168) (lf 16040911047) (lf 16040911047)) (node (lf 3440987) (lf 8191237155624174780436) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 8191246162823429537812) (lf 286725)) (node (lf 12013838499) (lf 14227767324) (lf 8781650079365475319864) (lf 12013838499)) (node (lf 119311039013001) (lf 116553870164020) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407143526567) (lf 6051207670890045292552) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 109960827576454) (lf 116553869918219) (lf 8781532967083465801750) (lf 109960827576454)) (node (lf 7449468967) (lf 1144030862041055260) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 8265096208204882935862) (lf 16040845519) (lf 16040845519)) (node (lf 1666396739890462770) (lf 8191183105831576469512) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14027071633) (lf 136348502523948) (lf 7453277327278972731424) (lf 14027071633)) (node (lf 3825655861) (lf 15301640250) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348821) (lf 8043735289215570313288) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326217) (lf 7010483400919983849484) (lf 3326217) (lf 3326217))) (node (node (lf 5972959241) (lf 1035940073541779532) (lf 8781505954281794551846) (lf 5972959241)) (node (lf 125908377182403) (lf 125351036878892) (lf 125908377182403) (lf 125908377182403)) (node (lf 140202833862815) (lf 1026943867054456918) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522869) (lf 7231817312605183361044) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335431) (lf 3441003) (lf 7969687076654419230742) (lf 1335431)) (node (lf 11074289796) (lf 136347495268380) (lf 8191264204709729747014) (lf 11074289796)) (node (lf 129207314784459) (lf 1117004865827602484) (lf 129207314784459) (lf 129207314784459)) (node (lf 2040009) (lf 6789095448238279049224) (lf 2040009) (lf 2040009))) (node (node (lf 42334217805837) (lf 136348770959388) (lf 7231844337501482516506) (lf 42334217805837)) (node (lf 1369121227842879504) (lf 1053968763756265500) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206735) (lf 9150593966940080570422) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 8781541966586139164680) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 123154631229492) (lf 8191246169420499304480) (lf 14161207443)) (node (lf 11732696719070564040734) (lf 123158993305676) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 66526963769417) (lf 8486484168583169130568) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 8191102043237306908684) (lf 3293463) (lf 3293463))) (node (node (lf 119857170497674) (lf 1117009263874179083) (lf 7453313361573549899818) (lf 119857170497674)) (node (lf 1630279) (lf 139646432919596) (lf 1630279) (lf 1630279)) (node (lf 6510223393) (lf 9150612001129799385178) (lf 6510223393) (lf 6510223393)) (node (lf 3195205) (lf 8191075026037589147668) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 7969732112650693017622) (lf 4630618117)) (node (lf 1035927981531652230) (lf 900819985864507420) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495237412451287052) (lf 1008926169741606964) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 7969714090555602108424) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 14228185172) (lf 8191120065332397817882) (lf 1302673)) (node (lf 1387139475112755220) (lf 15704342572) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698586323) (lf 1053952271081603130) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 7231790286609372577804) (lf 2089087) (lf 2089087))) (node (node (lf 116558232961156) (lf 1053942377691824182) (lf 7453277329477995986980) (lf 116558232961156)) (node (lf 1515697) (lf 15435874390) (lf 1515697) (lf 1515697)) (node (lf 50033349713947) (lf 9371999941716876279880) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 8191183108030599725068) (lf 3277089) (lf 3277089))) (node (node (lf 4228112411) (lf 1008926172627337306) (lf 7969822198936891752496) (lf 4228112411)) (node (lf 1035941177416278150) (lf 1035944469373550636) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15369789603) (lf 9372063008604333998182) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 7674593213570546450452) (lf 3293515) (lf 3293515)))) (node (node (node (lf 73735) (lf 229383) (lf 8191147084731138834454) (lf 73735)) (node (lf 26941055131661) (lf 1026930672914726940) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 1053942375476838454) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485263) (lf 7453232278088559411208) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473613) (lf 16643981323) (lf 6125057710773940551712) (lf 3288473613)) (node (lf 135802102669479) (lf 12214288438) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 1035953265466703930) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 7969669056758351577100) (lf 3162371) (lf 3162371))) (node (node (lf 1543675913) (lf 918844284475113544) (lf 7010528451209908797478) (lf 1543675913)) (node (lf 15235326147) (lf 128658162139236) (lf 15235326147) (lf 15235326147)) (node (lf 69825498701915) (lf 1117009263874195540) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 6493929535256949604372) (lf 3309867) (lf 3309867))) (node (node (lf 2214846493) (lf 1117018061242564708) (lf 7969876246530466807864) (lf 2214846493)) (node (lf 114912455614661) (lf 1117021358502264876) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 5903624711100845686792) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7674674278363839266836) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 7969930269934786052116) (lf 286731)) (node (lf 15235080355) (lf 15301640220) (lf 7453376422963449479230) (lf 15235080355)) (node (lf 1663051) (lf 125351036928052) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 6789077433839769534472) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 9328836636) (lf 8781541974282720559126) (lf 221195)) (node (lf 12819243183) (lf 136347495612444) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 9371900852629469298742) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 7453340364479616499720) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 100064618266676) (lf 7453313356075991760928) (lf 1543675923)) (node (lf 16711622839) (lf 112163608428616) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348809) (lf 8634031099575349706824) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 7674566187574735667212) (lf 3260685) (lf 3260685))) (node (node (lf 10330573028833030750216) (lf 1117004865827602443) (lf 7674737338654227218470) (lf 10330573028833030750216)) (node (lf 125908377215173) (lf 900819985864507436) (lf 125908377215173) (lf 125908377215173)) (node (lf 1008928926708908190) (lf 1144037459110920278) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 7969687075554907602964) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3309935) (lf 6272613643467817746454) (lf 1597579)) (node (lf 125355399856260) (lf 109955995041820) (lf 8781650087062056714310) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 1008922871206674484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098570) (lf 7674539163777948139528) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017453136398098442) (lf 1138732) (lf 7969714100451206758426) (lf 81000834017453136398098442)) (node (lf 1450129) (lf 1144050653250650140) (lf 1450129) (lf 1450129)) (node (lf 15101206733) (lf 8634112154473037873206) (lf 15101206733) (lf 15101206733)) (node (lf 16712130791) (lf 7969930263337716285448) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 139647037456436) (lf 8191264183819008819232) (lf 1220629)) (node (lf 17114325175) (lf 136353133035596) (lf 17114325175) (lf 17114325175)) (node (lf 123709622493385) (lf 8412724213885960978504) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162395) (lf 7305676342096147333132) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 119856096297046) (lf 7453367404769078444074) (lf 15944730714125)) (node (lf 47834058006599) (lf 981894675969933356) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709622460577) (lf 8486529217773582450784) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211591) (lf 6493992585651732906004) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 7969741119849947774998) (lf 9463472261)) (node (lf 32438747504683) (lf 1008906378532012060) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 1026943867054456884) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538449985582) (lf 6493992579054663139336) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433739) (lf 14630838362) (lf 7453313352777456877594) (lf 1433739)) (node (lf 31339772698647) (lf 475188) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698569875) (lf 1117004865827602490) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388959) (lf 7969660049559096819724) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3691175955) (lf 116553870163979) (lf 7674674287159932289060) (lf 3691175955)) (node (lf 104465954111648) (lf 123159932829786) (lf 104465954111648) (lf 104465954111648)) (node (lf 1558295504352788506) (lf 1117004865827684428) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 7453367388276404027404) (lf 3195173) (lf 3195173))) (node (node (lf 6375858207) (lf 1117012562409111563) (lf 7453367408067613327408) (lf 6375858207)) (node (lf 48933166964805) (lf 123151745466412) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772442787) (lf 5682227753418909384712) (lf 15772442787) (lf 15772442787)) (node (lf 3457357) (lf 7231889370199221420052) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122439) (lf 9328492572) (lf 7674674279463350894614) (lf 1122439)) (node (lf 1351106279510458380) (lf 1144024264971190300) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 7822320307239519846454) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 6789167505832317108232) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5435957257) (lf 17046790270) (lf 7231862355198526914592) (lf 5435957257)) (node (lf 100617327796375) (lf 12214517814) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112082825364) (lf 1117021358502264890) (lf 117112082825364) (lf 117112082825364)) (node (lf 3252619) (lf 6272586616372495335436) (lf 3252619) (lf 3252619))) (node (node (lf 3825475607) (lf 109960491614280) (lf 7453277330577507614758) (lf 3825475607)) (node (lf 14161633475) (lf 136354877866086) (lf 14161633475) (lf 14161633475)) (node (lf 69825498701855) (lf 8412724220483030745172) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457325) (lf 7305586274501646270484) (lf 3457325) (lf 3457325))) (node (node (lf 15100813471) (lf 1144040758250029158) (lf 7674737348549831868472) (lf 15100813471)) (node (lf 119311039013063) (lf 900819985864507444) (lf 119311039013063) (lf 119311039013063)) (node (lf 65427854647335) (lf 6493920521460625080328) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 7453340371076686266388) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3506533) (lf 6051225692985136201750) (lf 548899)) (node (lf 1351717) (lf 17046683676) (lf 7674737355146901635140) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 109956934729780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999717) (lf 7453160220494521352200) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269899) (lf 123154362794012) (lf 7969930271034297679894) (lf 1269899)) (node (lf 16040452267) (lf 1053962166686400540) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 1053942375477067830) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 109960223064116) (lf 7453340377673756033056) (lf 3422740499)) (node (lf 1414164371814629402) (lf 123158724870216) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5973401673) (lf 1008916274136924232) (lf 5973401673) (lf 5973401673)) (node (lf 3211535) (lf 7231862344203410636812) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 116557561380948) (lf 7969903258232626429990) (lf 50031738740763)) (node (lf 125907840311429) (lf 1116992771199516716) (lf 125907840311429) (lf 125907840311429)) (node (lf 1144036915530023070) (lf 1053968763756265558) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3506491) (lf 6493974571253223391252) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7305631311597431685142) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 119852807651356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 1117009263874179124) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 6125039683181291503624) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112159850864778) (lf 12214919222) (lf 7453223280784909303834) (lf 112159850864778)) (node (lf 3959873587) (lf 13422362668) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 9372062982216054931510) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 5682263784414951669772) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704491029) (lf 900819990092513334) (lf 6789149506826970382372) (lf 5704491029)) (node (lf 140200551833759) (lf 123159530176596) (lf 140200551833759) (lf 140200551833759)) (node (lf 1117015867454554312) (lf 9371954905720602493000) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326235) (lf 6789194529629104635916) (lf 3326235) (lf 3326235))) (node (node (lf 1279038238836817932) (lf 126452897726550) (lf 8781541985277836836906) (lf 1279038238836817932)) (node (lf 98530627489893313900199942) (lf 1117002666804314156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709555343520) (lf 8634112177562782056544) (lf 123709555343520) (lf 123709555343520)) (node (lf 3342663) (lf 7674584206371291693076) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 7305676347593705472022) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 123151745237020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 1035953265466703924) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718443) (lf 7453223270889304653832) (lf 17114718443) (lf 17114718443))) (node (node (lf 1695879) (lf 15033524320) (lf 7453340374375221149722) (lf 1695879)) (node (lf 93696104730989123407855638) (lf 704564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522516036) (lf 1144030862041055290) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 140204243271902) (lf 5903633720499123699724) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5838921751) (lf 128649974464523) (lf 7453340379872779288612) (lf 5838921751)) (node (lf 6644342851) (lf 136354072559706) (lf 6644342851) (lf 6644342851)) (node (lf 120410684874907) (lf 9150621000632472748108) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211559) (lf 7969885229540465754124) (lf 3211559) (lf 3211559))) (node (node (lf 14966595743) (lf 1053965465221333003) (lf 7305766438277950718008) (lf 14966595743)) (node (lf 48933166964745) (lf 1008926169741606956) (lf 48933166964745) (lf 48933166964745)) (node (lf 195719848542244) (lf 6493884492663606050824) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211601) (lf 6789194534027151147028) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 100064886702108) (lf 7453340372176197894166) (lf 1122313)) (node (lf 3288719403) (lf 1144026463994478620) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 8412616117599299239990) (lf 14027448519) (lf 14027448519)) (node (lf 1712305) (lf 7453277314084833198088) (lf 1712305) (lf 1712305))) (node (node (lf 9731940489) (lf 9060401196) (lf 7969732118148251156512) (lf 9731940489)) (node (lf 135801968320663) (lf 126456051843126) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 8043699260418551283784) (lf 48934106488855) (lf 48934106488855)) (node (lf 3449251) (lf 7231817308207136849932) (lf 3449251) (lf 3449251))) (node (node (lf 5973155863) (lf 1117002667811340360) (lf 7453313359374526644262) (lf 5973155863)) (node (lf 55530505183301) (lf 139654620758136) (lf 55530505183301) (lf 55530505183301)) (node (lf 69825364418639) (lf 9371954912317672259668) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 8191029990041315360788) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 1144050653854679160) (lf 7674755362948341383224) (lf 2617548835)) (node (lf 119310502125705) (lf 1008906378532012084) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007367) (lf 7305577260705321746440) (lf 15504007367) (lf 15504007367)) (node (lf 3539287) (lf 7453367392674450538516) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 7231817313704694988822) (lf 1204357)) (node (lf 55528894341157) (lf 112155286667292) (lf 7969930296323065118788) (lf 55528894341157)) (node (lf 120410416455883) (lf 1035937872303685684) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711999689) (lf 8781325793804024987656) (lf 16711999689) (lf 16711999689))) (node (node (lf 24740957921293) (lf 128652189450268) (lf 6125039693076896153626) (lf 24740957921293)) (node (lf 8781505959783715651750) (lf 1053965465221333020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 8412697182392592056374) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121147447) (lf 7453376393276635529224) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 116553870114827) (lf 7674728328156437577760) (lf 12013707411)) (node (lf 69823216705591) (lf 136352864600136) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288981) (lf 1117002666804428872) (lf 6510288981) (lf 6510288981)) (node (lf 3326223) (lf 6272640659568023879692) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897410068490) (lf 1026937272333533268) (lf 7453277332776530870314) (lf 85232590957989897410068490)) (node (lf 8412634141899923931268) (lf 116553870164012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338129) (lf 1144042956669141078) (lf 6510338129) (lf 6510338129)) (node (lf 3277119) (lf 7305631310497920057364) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3539315) (lf 8191075027137100775446) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 128649974415388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 125351037157428) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139978) (lf 7231844327605877866504) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 385035) (lf 13422878792) (lf 8191102050933888303130) (lf 385035)) (node (lf 31339638464533) (lf 14630469676) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 981894675969933370) (lf 1728595) (lf 1728595)) (node (lf 1693419988264353848) (lf 6272559594774731063308) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 46732801187861) (lf 981884783653765174) (lf 7453250307880231714852) (lf 46732801187861)) (node (lf 1564833) (lf 139652204838996) (lf 1564833) (lf 1564833)) (node (lf 136354476007624) (lf 8634112164368642523208) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522845) (lf 7305739392490930634764) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 139647037456470) (lf 8781559999676346351658) (lf 2214846487)) (node (lf 127007486189767) (lf 116554004594732) (lf 127007486189767) (lf 127007486189767)) (node (lf 7181492323) (lf 9372063005305799114848) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 6494001592850987663380) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 112159246352395) (lf 6789194535126662774806) (lf 13221666949)) (node (lf 1053937981793255562) (lf 918844280247222300) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 1144050653250650164) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 6272640657369000624136) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 15436144742) (lf 7674755346455666966554) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 15435874356) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522401300) (lf 136347495612474) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040505) (lf 6789077436038792790028) (lf 1040505) (lf 1040505))) (node (node (lf 100065692762246) (lf 136348770959418) (lf 7453376408669798318116) (lf 100065692762246)) (node (lf 6644392003) (lf 128657893703776) (lf 6644392003) (lf 6644392003)) (node (lf 120410617757850) (lf 981901273039814740) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326247) (lf 5903633724897170210836) (lf 3326247) (lf 3326247))) (node (node (lf 12819095703) (lf 1144037459983581280) (lf 8781505964177399201848) (lf 12819095703)) (node (lf 48933703852041) (lf 1144037459110920236) (lf 48933703852041) (lf 48933703852041)) (node (lf 15369789637) (lf 7674476113383164837896) (lf 15369789637) (lf 15369789637)) (node (lf 3342673) (lf 7969786154746709934100) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79174032212100) (lf 109960491499548) (lf 7305793441184017317910) (lf 79174032212100)) (node (lf 3154468903) (lf 1026937269984591900) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 9150503894947532996662) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 7305739390291907379208) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 123154631229484) (lf 7969741125347505913888) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 14227767354) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 8633995070778330677320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 7969687071156861091852) (lf 3178761) (lf 3178761))) (node (node (lf 3825377289) (lf 112159246434380) (lf 8781478932684030279718) (lf 3825377289)) (node (lf 97926681079912863791333380) (lf 116553870114860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025195727) (lf 9372062998708729348180) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 6272586620770541846548) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 426012) (lf 8191291218610912624696) (lf 6644097059)) (node (lf 14564270277) (lf 1116992771199516724) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 8191020976244990836744) (lf 16040911015) (lf 16040911015)) (node (lf 3473755) (lf 8781532965983954173972) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 7674755343157132083220) (lf 548869)) (node (lf 15235063971) (lf 704540) (lf 7305793463174249873470) (lf 15235063971)) (node (lf 14027399305) (lf 5771837492) (lf 14027399305) (lf 14027399305)) (node (lf 127008828350631) (lf 6124994647185017716744) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 109960827576452) (lf 116557561364508) (lf 7674737329858134196246) (lf 109960827576452)) (node (lf 7449600047) (lf 119852807929884) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8486457137089800208438) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8781478916191355863048) (lf 2023651) (lf 2023651))) (node (node (lf 14027202705) (lf 136347495268363) (lf 7969786161343779700768) (lf 14027202705)) (node (lf 66524279136309) (lf 15704342586) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603593) (lf 8265096218100487585864) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 7231844329804901122060) (lf 3178765) (lf 3178765))) (node (node (lf 5973155873) (lf 1053954472319729740) (lf 7305793449980110340134) (lf 5973155873)) (node (lf 117111747322053) (lf 136347495333932) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202699612367) (lf 1035951066443415638) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359031) (lf 7305604288900155785236) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3457387) (lf 8191048005539336503318) (lf 1597575)) (node (lf 15302172834) (lf 139646432804892) (lf 7969930297422576746566) (lf 15302172834)) (node (lf 129207314800843) (lf 1144026463994478644) (lf 129207314800843) (lf 129207314800843)) (node (lf 136354878750920) (lf 7010456377123196321800) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 80999653353768227677749252) (lf 139647037456412) (lf 7305631313796454940698) (lf 80999653353768227677749252)) (node (lf 167129056133136) (lf 1144040757645852700) (lf 167129056133136) (lf 167129056133136)) (node (lf 123709085556937) (lf 9371954895824997842998) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 7674755336560062316552) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 125351036878859) (lf 8781541979780278698016) (lf 12013756563)) (node (lf 96114251522628260181950494) (lf 125358016593996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510288969) (lf 8634058121173113978952) (lf 6510288969) (lf 6510288969)) (node (lf 3326231) (lf 6789167508031340363788) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 1117009265149542484) (lf 7969822195638356869162) (lf 981871590588432522)) (node (lf 43435608825923) (lf 918844280247222316) (lf 43435608825923) (lf 43435608825923)) (node (lf 123710025179345) (lf 8634112174264247173210) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227973) (lf 8781370836397368541204) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 8191093041535610290198) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 918834384642424860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920055308) (lf 1026940568519524404) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1957999) (lf 8191075019440519381000) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 14228217940) (lf 7453277323980437848090) (lf 1433745)) (node (lf 1499191) (lf 16643981356) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1117002666804314170) (lf 14295916739) (lf 14295916739)) (node (lf 8523735103) (lf 7305577262904345001996) (lf 8523735103) (lf 8523735103))) (node (node (lf 116558232961156) (lf 1116992772206690358) (lf 7969786163542802956324) (lf 116558232961156)) (node (lf 1515681) (lf 15704342614) (lf 1515681) (lf 1515681)) (node (lf 1558297154224275530) (lf 9372062992111659581512) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293473) (lf 8781478918390379118604) (lf 3293473) (lf 3293473))) (node (node (lf 6375596059) (lf 1026940568519524363) (lf 8191183127821809025072) (lf 6375596059)) (node (lf 1035941177349128326) (lf 1117009263874179116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15772475619) (lf 9372063010803357253738) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 8781397857995132813332) (lf 3342667) (lf 3342667)))) (node (node (node (lf 188423) (lf 229387) (lf 7231952421693516349462) (lf 188423)) (node (lf 24741897609229) (lf 1035937872303685660) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1116992771199549494) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485231) (lf 7674593206973476683784) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957261) (lf 16644137080) (lf 6272631663363885400096) (lf 5435957261)) (node (lf 135802102669463) (lf 109963377180726) (lf 135802102669463) (lf 135802102669463)) (node (lf 118761551708356) (lf 1053967664244621370) (lf 118761551708356) (lf 118761551708356)) (node (lf 3187075) (lf 8191029985643268849676) (lf 3187075) (lf 3187075))) (node (node (lf 3825393685) (lf 954873081225707592) (lf 7453250308979743342630) (lf 3825393685)) (node (lf 13624729795) (lf 136354743648356) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001999) (lf 1144030862041071700) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375405) (lf 6789077440436839301140) (lf 3375405) (lf 3375405))) (node (node (lf 6509830173) (lf 1144039658738401380) (lf 8191237175415384080440) (lf 6509830173)) (node (lf 119310502125765) (lf 1144042956669141036) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029808365607) (lf 6051198663690790535176) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490133) (lf 7969822183543728963604) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 8191291198819703324692) (lf 548875)) (node (lf 12013887651) (lf 15435874332) (lf 7969885257028256448574) (lf 12013887651)) (node (lf 50033081294923) (lf 136347495383092) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805189808295) (lf 7010438362724686807048) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 352267) (lf 119855827861532) (lf 7674755344256643710998) (lf 352267)) (node (lf 16040468655) (lf 139646433148956) (lf 16040468655) (lf 16040468655)) (node (lf 44535388905489) (lf 981884780365398070) (lf 44535388905489) (lf 44535388905489)) (node (lf 1859763) (lf 7674701293364533772296) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 100059182432267) (lf 7969822190140798730272) (lf 1812111379)) (node (lf 16644513974) (lf 116561655005256) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769431) (lf 9150539933640156676168) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 7969714092754625363980) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1117004867103031372) (lf 7969885243834116915238) (lf 1269787)) (node (lf 117111478853765) (lf 954863182198259756) (lf 117111478853765) (lf 117111478853765)) (node (lf 1144037465621479582) (lf 1035953265466703958) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391803) (lf 8191048004439824875540) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3342703) (lf 6493974572352735019030) (lf 1335443)) (node (lf 15302172804) (lf 112155286732828) (lf 8191291228506517274698) (lf 15302172804)) (node (lf 8634058124478226456714) (lf 1026937269984591924) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545429098538) (lf 7969687068957837836296) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112709673787525) (lf 1105972) (lf 8191075029336124031002) (lf 112709673787525)) (node (lf 1466419) (lf 426028) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 9150620988537844842550) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 8191327221019652587528) (lf 16712130743) (lf 16712130743))) (node (node (lf 3556941843) (lf 139646432870411) (lf 7969930276531855818784) (lf 3556941843)) (node (lf 17114325167) (lf 139651667968076) (lf 17114325167) (lf 17114325167)) (node (lf 136904298930389) (lf 8486511190180933402696) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195163) (lf 7453250294686092181516) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 123154362794070) (lf 7674728333653995716650) (lf 18143888187405)) (node (lf 56630151028807) (lf 1008916274136809516) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709958062288) (lf 8634103170363527299168) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227975) (lf 6789140490831622602772) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 6494019608349008805910) (lf 10000343173)) (node (lf 32438613270563) (lf 1035927976698888220) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724033677) (lf 1035951066443415604) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503584176538181550126) (lf 6789140484234552836104) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 14630871130) (lf 7674674281662374150170) (lf 1695883)) (node (lf 30239992635415) (lf 13422362676) (lf 30239992635415) (lf 30239992635415)) (node (lf 981901281160872082) (lf 116554004594746) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204310388927) (lf 8191020978444014092300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5838659603) (lf 9328836666) (lf 7969822192339821985828) (lf 5838659603)) (node (lf 1597507) (lf 125358956118106) (lf 1597507) (lf 1597507)) (node (lf 122610245066955) (lf 1144026463994560588) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 7674728317161321299980) (lf 3227941) (lf 3227941))) (node (node (lf 10805829787) (lf 1117012563684425818) (lf 8781541988576371720240) (lf 10805829787)) (node (lf 40136939708425) (lf 126450683002924) (lf 40136939708425) (lf 40136939708425)) (node (lf 8634112179769926238370) (lf 5903588682303826657288) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490125) (lf 7453250299084138692628) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 9060122652) (lf 7969822184643240591382) (lf 1237127)) (node (lf 1351104630041640972) (lf 112155958018076) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 900819986804178998) (lf 7449731143) (lf 7449731143)) (node (lf 1958097) (lf 7453250292487068925960) (lf 1958097) (lf 1958097))) (node (node (lf 3288604689) (lf 3490021387) (lf 7305649331493499338784) (lf 3288604689)) (node (lf 105015642742935) (lf 119858981978166) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761551593620) (lf 1144050653250650170) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260675) (lf 6493947545257412608012) (lf 3260675) (lf 3260675))) (node (node (lf 5972959255) (lf 981894678989979720) (lf 7010591501604692099110) (lf 5972959255)) (node (lf 15235375299) (lf 139653412798566) (lf 15235375299) (lf 15235375299)) (node (lf 52232909938767) (lf 8486511196778003169364) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522861) (lf 7453160227091591118868) (lf 3522861) (lf 3522861))) (node (node (lf 15100813457) (lf 1117021359777448042) (lf 7969885253729721565240) (lf 15100813457)) (node (lf 14027399367) (lf 918834384642424884) (lf 14027399367) (lf 14027399367)) (node (lf 13208400242012121219142) (lf 6789068426640514777096) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424599) (lf 7969849205141493235732) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539301) (lf 6125012669280108625942) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 3490021404) (lf 7969885260326791331908) (lf 29140078338083)) (node (lf 99740291233317385855918090) (lf 981894675969933364) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15504023753) (lf 7674521149379438624776) (lf 15504023753) (lf 15504023753))) (node (node (lf 1400971) (lf 123154631229468) (lf 8191327228716233981974) (lf 1400971)) (node (lf 12819226791) (lf 1117012562409111580) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502292496) (lf 1116992771199778870) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523817079) (lf 7674728314962298044424) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 109955995041803) (lf 7969849211738563002400) (lf 5570224147)) (node (lf 1414164371814563866) (lf 125357748158536) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120901719) (lf 1026930672914841672) (lf 8120901719) (lf 8120901719)) (node (lf 3244303) (lf 7453223273088327909388) (lf 3244303) (lf 3244303))) (node (node (lf 85231410240267290920763402) (lf 981901276059746388) (lf 8191264187117543702566) (lf 85231410240267290920763402)) (node (lf 125908377182341) (lf 1144014369366392876) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 1117019159478976598) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 6789122476433113088020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3424627) (lf 7453205264187376533526) (lf 1089541)) (node (lf 10847144907794593103878) (lf 123151745187868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 1144030862041055284) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 6493974564656153624584) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112159649513604) (lf 12214951990) (lf 6272640667264605274138) (lf 112159649513604)) (node (lf 12282388643) (lf 13690830892) (lf 12282388643) (lf 12282388643)) (node (lf 14027399313) (lf 918844280247222330) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371723958) (lf 5903624713299868942348) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 3556941829) (lf 918834388870463542) (lf 7453232293481722200100) (lf 3556941829)) (node (lf 1144019320927797406) (lf 125358553464916) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123159866671304) (lf 8486529204579442917448) (lf 123159866671304) (lf 123159866671304)) (node (lf 3375389) (lf 7453277316283856453644) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305586188) (lf 128652189450326) (lf 7674755355251759988778) (lf 1279039888305586188)) (node (lf 98531217785703672605851654) (lf 1144024264971190316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859683) (lf 9150621011627589025888) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 7969732111551181389844) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11074117765) (lf 3178881) (lf 7453250300183650320406) (lf 11074117765)) (node (lf 90068884532267570048622602) (lf 128649974464540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114362968260748) (lf 1117018059967332404) (lf 114362968260748) (lf 114362968260748)) (node (lf 16040943823) (lf 7674584199774221926408) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 15301927012) (lf 7674728324857902694426) (lf 1433759)) (node (lf 93696104703966975552176150) (lf 14630469684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531272257522515988) (lf 123151745466426) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140204243271870) (lf 6051207673089068548108) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279781031942) (lf 128652189450298) (lf 7305793448880598712356) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 139652607492186) (lf 5033746499) (lf 5033746499)) (node (lf 122060489244874) (lf 9371981929517390020684) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227943) (lf 7674755338759085572108) (lf 3227943) (lf 3227943))) (node (node (lf 10671579287) (lf 1053965467436007520) (lf 7453340390867895566392) (lf 10671579287)) (node (lf 48933703852101) (lf 1026943867054456876) (lf 48933703852101) (lf 48933703852101)) (node (lf 1603336999258325028) (lf 6789032397843495747592) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 7231916391796985692180) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4899020805) (lf 3892543499) (lf 7969849206241004863510) (lf 4899020805)) (node (lf 3288719399) (lf 116554004594716) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 8486403093894271664182) (lf 14966989007) (lf 14966989007)) (node (lf 15973613744) (lf 7969786148149640167432) (lf 15973613744) (lf 15973613744))) (node (node (lf 10805715085) (lf 9328836652) (lf 8191093047033168429088) (lf 10805715085)) (node (lf 7010591510958326464662) (lf 136351656640566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 8265060189303468556360) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 7305604284502109274124) (lf 3514795) (lf 3514795))) (node (node (lf 2214764553) (lf 1144024265575612488) (lf 7674674288259443916838) (lf 2214764553)) (node (lf 55531042054213) (lf 3892740140) (lf 55531042054213) (lf 55531042054213)) (node (lf 105784551419033653416149022) (lf 9150611997831264501844) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260721) (lf 8781325800401094754324) (lf 3260721) (lf 3260721))) (node (node (lf 2885984291) (lf 1144050653250650123) (lf 7969903268128231079992) (lf 2885984291)) (node (lf 13490512009) (lf 1026920777309929524) (lf 13490512009) (lf 13490512009)) (node (lf 15504007335) (lf 7453151213295266594824) (lf 15504007335) (lf 15504007335)) (node (lf 3359067) (lf 7674728321559367811092) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3506535) (lf 7305604289999667413014) (lf 1335429)) (node (lf 10773132750418740527108) (lf 116553870049308) (lf 8191327254005001420868) (lf 10773132750418740527108)) (node (lf 129206509478091) (lf 1117002666804314164) (lf 129206509478091) (lf 129206509478091)) (node (lf 2040037) (lf 5903651732698609958920) (lf 2040037) (lf 2040037))) (node (node (lf 42334217707533) (lf 136347495137287) (lf 6272613645666841002010) (lf 42334217707533)) (node (lf 1450033) (lf 1117015860944044060) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 8634058111277509328950) (lf 14027448525) (lf 14027448525)) (node (lf 8523800679) (lf 7674737322161552801800) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 116557561364532) (lf 7453376406470775062560) (lf 14161191059)) (node (lf 69823216705583) (lf 139651399532616) (lf 69823216705583) (lf 69823216705583)) (node (lf 66526426865737) (lf 1144024264971305032) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 6789149493632830849036) (lf 3211543) (lf 3211543))) (node (node (lf 86871821664394) (lf 1026937272601968724) (lf 7969786166841337839658) (lf 86871821664394)) (node (lf 8412670170696942895236) (lf 119852807700524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332689952801) (lf 1144050653250650198) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 7453205263087864905748) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 6272631657866327261206) (lf 4630585349)) (node (lf 819750800901554310) (lf 136347495333916) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495239061920104516) (lf 126450683002932) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857656139946) (lf 7305631303900850290696) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81605370723245044590002182) (lf 13422362635) (lf 6789167515727921758234) (lf 81605370723245044590002182)) (node (lf 1387139475112869924) (lf 15033172012) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5839167571) (lf 1008916274136809530) (lf 5839167571) (lf 5839167571)) (node (lf 16712130777) (lf 6493920523659648335884) (lf 16712130777) (lf 16712130777))) (node (node (lf 10000416900) (lf 1008906381418037302) (lf 7969759141945038684196) (lf 10000416900)) (node (lf 12819308721) (lf 14630469718) (lf 12819308721) (lf 12819308721)) (node (lf 1117015867454554312) (lf 9150620998433449492552) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178785) (lf 7453313345080875483148) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 139646433148939) (lf 7305739412282139934768) (lf 4228128799)) (node (lf 927851487757353094) (lf 981901273039798316) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15504023779) (lf 9150639028225121796196) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 6789149498030877360148) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 9060401163) (lf 7305703369191469744150) (lf 13221798021)) (node (lf 128654538793098) (lf 109956934729756) (lf 128654538793098) (lf 128654538793098)) (node (lf 5436465227) (lf 900819985864540214) (lf 5436465227) (lf 5436465227)) (node (lf 17114718415) (lf 6789149491433807593480) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 15435874315) (lf 7969903251635556663322) (lf 1187857)) (node (lf 105015777091735) (lf 15704342580) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530437) (lf 1026940568519524410) (lf 119311307530437) (lf 119311307530437)) (node (lf 1040481) (lf 7231799293808627335180) (lf 1040481) (lf 1040481))) (node (node (lf 100066162565254) (lf 139647037456442) (lf 7674737337554715590692) (lf 100066162565254)) (node (lf 13356277955) (lf 136354475212896) (lf 13356277955) (lf 13356277955)) (node (lf 999919527894007962) (lf 1008922871206690900) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195179) (lf 6051207677487115059220) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 1053967664244621323) (lf 7305793459875714990136) (lf 14966579351)) (node (lf 12101460473106039095364) (lf 1117018059967332396) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15369789605) (lf 7969624018563054534664) (lf 15369789605) (lf 15369789605)) (node (lf 3375445) (lf 7231952420594004721684) (lf 3375445) (lf 3375445)))) (node (node (node (lf 900799099506311300) (lf 112159246352412) (lf 7453367393773962166294) (lf 900799099506311300)) (node (lf 4228243499) (lf 1035944469373550620) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 9371864823832450269238) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 7453313342881852227592) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 126453166161964) (lf 8191102054232423186464) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 704570) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 9150503904843137646664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 6051252709085342334988) (lf 3211529) (lf 3211529))) (node (node (lf 5972860937) (lf 112159514869836) (lf 7453340380972290916390) (lf 5972860937)) (node (lf 117111478853827) (lf 5771788332) (lf 117111478853827) (lf 117111478853827)) (node (lf 140202833862875) (lf 1008926169741606998) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424565) (lf 6493947549655459119124) (lf 3424565) (lf 3424565))) (node (node (lf 6644129827) (lf 12214255644) (lf 8781587028970692018232) (lf 6644129827)) (node (lf 119310502109321) (lf 1144014369366392884) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781959) (lf 8781316786604770230280) (lf 16577781959) (lf 16577781959)) (node (lf 3490139) (lf 7453376399873705295892) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p34791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eee036805101014ee613480e525ad2e7e23b86768e331c6405f4b9b973e10445cd53b7809a495a9dac05124ad4ece0289276a763013493b53af820e4eb623b80dca757009400f807ca7534be405553a787ee02029d2c6750b694b0e9618158a74701bc0ad92c3803a4b0a043c053010d4e861e98494a73f17f4120539d811e4bfa978c7ab0df91c4e05f92f10e254d3e032934ea73717bc41a881aa73302fc3df8714a7030d5c9c052fda5fa02fa9cbc27d25b14e563d687bf90a21efa9c9c09705120372217c099085d4e4603280bf0e26213c37e807b000a4b729c7c59d0af110ce04c8432a71b01c414580dca7170f642495389838a0234089938785a24bfa9c2c03901554e0e03283d3076d4d3e9a792d88e2f1c5c05f52e5a5ca02fa38bc717264e01ea38ec71d017d4e063158418a48f167c923537f8e2602fa96ed2dd046d4dde9bb80bea69f49ac153483590a620d4342475ba69e1d6a9bec05b027d4dee1888320a6f3167c24c52fda5fa08ea9bbc7190f3b20ac3ce5375817e1c4c4278771054d4bb600b80bf25da1ba29b9c8070ec94da62cf9368a6e301bc0ef815a8f4f20fc3d3536f82324b7a3dac7a10f694ade95b933aa5f34be405f536d840608929b5c715017d4bbe18880bf25de065a9b4c463248f02fc24c92470e254d9e02d820104494d96993870a84a70c4412953638dc234d29b0c4c30ac615223c7c8530f1d4d7e18d9304a6bb20ac3b1535b80da4d6602792c2a67f01b499f53578fba1e84388535584aa4d4e05393518eca4d3e403870e9867024c07c9322947b4d34619813514794d36099813b15014d2e145823ea5a74b4c0f553498d820c3a9a3c0c501a24c0a3fcc8530ff1211642388448e371c6c05f53458b2a11dc2da47e190a61f829a1c2b305814d061598314a67f03fc981531f83f24c7c96c533d895a19da99dc2b3057d4ce60ec8336a66f03dc97b533588f20372379c0f50de54b4606280cb25a14cce0c99304a5bf01bc0ee92dea60b0acc9825331817e4bb43af532f80a249d2996c06d0202101c042532b83f217ac11e5329907e1d5a993c83f0e014bfe03380bf25fe055a982c2bf255e0c523c6c8550f190a8e3af930505451c264288708a64b1754973c68525ce2032991c05701614c86047806903f24c3c98fc2550eaa4c76428875ea5fb4bf43ab531b80d24c3a98cc1bb03564c5e05f80a925f31c4c42787068ea709a415146f38126013405846e78ea61d6c37386f30dfa1ecc97c53158e2e02fa97cd2f900f51ebe41f87aea6271d6c40387b2a62311f42ca530f83f208da986c35709f20eea985c051249d4c26053930785421c24982c8510ee54c0e027807ca603013c03f4721907e1c8297fc72125fb20fc38b52fb854a1de63798778a5f3001c1db52f781264b4297ac82b0e614bce42787528e5f214439752f18dce1f4c24a47ab909e1eaa376c46100d6071c05f87130e2e1b9c37687d30f5e124c2b183b4a5df1cbc976c8510e294b96972871aa5a702fc969873e834702540d152eb81ea01f2974c11902b11c8e391882b0eb14b9e42a8832845f025c11752638132498a972c23525c71bcc3ad52e1809a01f2411c85310454b7e16f8158a5bb1d6c05f86f30e3508be149825e844f089c00f822ea5b70ffc96541a7812a069a96cc1f90469069e09081a6a5af0a8496ac0bf0ee24b4e4278712a5a3015405852cf8dba2b22966c0c5018e0cda965c06d01054b26038829704020902963c02100660892962c05307f54b0e07e807ca58302540d352bf8902165295ec4810b5d4aee32d86d68f170e1c27346f98df21e2a957d2af0f190836105820d0d254ae60c981b0a56f210c3bec8530ef94ad635283b109f94ace357830d0d854ac610380348f0f21543c352af90aa1dea956c4c109ad4aae0aa82d4906f20dc34252a9896219da953c7390fc7211c3f147f78d561b5a395c6ab0cbe1b5a37bc6f70e551bee37d87f70a8d4a962a492a3862a1ffe3ff880b0f294a8626a85470fbe4a7e42a87f6a53b064c18c46f58fde151c37a87faa537152434287fb108e20da94cc7df0fd721543f55297a51a1a4a94ac2c125271ce43bfc8470efd4a4615682ab01b94a3e2618548a51b00bc01885cea5171aa4288928982aa13fa943c29304b54a16148825ca5070e442285281884a114293fc50724fb12fc26a527b803a00c41cd52798406096a93bc06d01fe01f293ac06d0812020a939c11d027d490e1b39242a4e3026423d8367086549be08c813ea4db0a8c935c753109e1dc2934c0c901b207c21dfc073077d01fe03680fd00fd1ec63d8926790561c8a2fac5f50bfe1a4a103c205040e1a4a932c07308f60efa931c47d0865498624280dca4bf047c267525d88ee496e0ea858ca4b303f40e881f0a4af03f492ac06d00f9494e07e806d07fe01fa401c84f1005494608c8140a49f01b42038080a49b1aac361524b80da03fc040524980da10040405247909e1f4a921c09908f610aa2c7c09906c2490a1f2c47500e60f941af83c08b17163c06c858aa48b07542d584770b210fee036810107f601fa921c44908e610aa920c29504bd48fe104825aa47b210c407c853101d48ee208854c8943128425a80dc834304a40d05239898e132401a523784120a4412352358ac648ce2618546a463143424683b107bd) (ReplayFast.packedGroup 6 0x6921e1c07307850f1603983c48e1f0d9c93243fb80a2492a1d9c10126150576029925282b301c491b40bf85364cd2041c3b3010645fc8e590d5235601a413b808d03f2057488a81bb01de05647a58265035609543af876510a2201c38a870f017e029c01b8039008a0fec746415982ba44549068e8d02ee3fb408c806f25a205620aed1ab03f2435404691cb04ee4ba47f692c31e9603941328041035a4d52041c3b301061d5c0ae90c722da467479b808d038a0a0c18881f904b21d94403873326424d1c88293eb27ba3f620aec27927da057485d8ef9218642a4045826503f24baa0aec73102ba4fa4737415d84f201bc0fc935d02b91cc6046827922ce399487d8f23062203ac0d5803904ca1cc29f6c1d102bf01bc0af52e983a201bc974475787661d5c863916d233a02340e28311050607e412c8765100e1ccc961910527d64c3c7ec53eb811a043c0d481968eaf020c1d987571cde4b0c9f4d10102ee4f747e753e78b9600d29eec11927af01bc0ae476d90621db23abc08307664f749f487571c5642a40bb8f89261f04649eb47018e0220fc3ba82a68eaf01bc3ab93e727d5447e13c82a68eaf09e404781f9062209643af88510e2a1d8441f87570e021bac0e28069021e4b640d48e4101d600ec05f930f002e01ec22e85e5069e0eac1e483c1223d4fae13c808f03f20c4412c875f10a21dcc6fb80eb054d4fa60378e6521f605dc7e193e7823205729eec3b3258707440378159003a4f7a058c0930161020e1d9806f2586431c8b6919d011a0714188828303f209643b288070e66483479b9321268e44140d592d9021e020c7ec534780de07440ac5321811a042c08c8197035a3f62961c3b304f24b0c99090c3011a482488080ef241a3cbc0d5934727ab00dc028913d04d24c229a3c06f00fa0464041d34702b101f6797910101de430c04680691f9e010403e808302020fdc20091b7236246b4230843d26310fc6231846d236e0fc48d8532184f2023c0fc9209241a4c8477c90a904ca4bae12a875f10a21dcc975535d8216046496c9353a6a606ac0d48ec8a6a73c2c0d68f9ea64309e404781f9062209643af88510ee64c841328f0b01de0a9a990c279011e0c4412c875f10a21dcc9758f0b01ca4d4c0d69321009e3e7a9a9c08f062209643b288070e1e4b6400180a6a5d709e497553219e1606b49378f9ea5d703bc15052d9811e0714188935d032d4b0e13c91672176023c0e28311241243ec077920d1e4609940d582570eca201c387873327b94836026806f25d5482603781d125851cc69a9825687671cc496c917f239643548d5907500d209dc04681c303f20ecc88a80ef0de63d2c13281ab04aa1d7c3b28851100e1c5438780bf014e00dc02283fba41201b404183fb07d64844230920c876707e408981c3011a09dc03493b71e96039413282550ebe214438a80bf07664ed48aa43b384ee02340fc826504aa1d94403870f0ec220fc37580e500d2010c99080a7002e06b41d98fed241a0fdc98052d9a5b2431c8b6919d20c24d6604681c506220a0c0fc82d127a94b6613c86f325b201a49ac90c320ae3cbc16880e5279a44f402893b522024f960b791b9011a01b403e808302020ffc1fa91b7235a46c421e804508c24c629e6c0e500d207d4134926d04694d6613c808f03f24d648108ee1062209643af88510ee64f329eec0a70006065a9e6c26501ca0a829acc1f9011e09e49ac8ef901ca4f329acc2d1039207e4047827906224f5296cc27900da459c85d904b1e46023c0e283110226099412b8765100e1ccc0cb81ab035a43ec9ac8fc2a4bb16ac92e4731a5b21cc4746907502d6059488a93371fd94f460198031045a4a0c0a353c98fa6125a991c09304c64c8c8aa537b811a4f22398d2d927a245b48b38e652176412c0478311038a044c398819d26f605ac87d537b811e09e407b93e326f64f748cb537b8ebe21443cc871526f54f8e047809304b207dc99191368e630c4404782790e6220ac3b1825903e607dc89b805704494f8602b93df812603dc05853dd82e64f3c8ca53778ade4bfc0ab85730e4a1e7c193456f8ae215bc9bb8326a7b705ac0b290fb27b34cdc7e153d1a5b20a0c9e882d12042418470a9057011a03ac18881f904b21d7c4288773054d4f5e02a813ea7a34f44715902102d642a40b293371f114f3e0ea85a903e14c7e3438642a5b34f3c98f92d922da459c73290bb1e4609e4047831101d6099412b875f10a21dcc13c82a4a6f703ac0328279017e15cc19152d985a24b64810531fa79e4c7c9e7808d038a4f448b691671e4609e4188826526f6095a1e3c073078d4f4614181c5011a4f4418881f927ab09649bdc75f10a21e649bd53d383aa16529e8d0571cde05ac0b89101068e46929e7d17f239643548d58e8d1e9609dc04681f901d64f3613293cb8546095298fd0bb218e3be486180690506022c132931ea79306749aed35d04b14f1e32a86daa6bb4d7439852d9811a0a0c16890611c2a415c77080eb062207e413282a304b11e7e403879e8f370a0c03481c526f64b643ab883f0f354f169e2904b059645d29e2c2d1059241aa5e5c56917951f1e3d087c6a78712a4228472d909e1cb29e0c08b01ca09a402180a6a77f0a649cfc071273d4ef60e880dca5c303fc9705331a6620962920c0972481)) (q (ReplayFast.packedGroup 6 0x4f229c2c1f904c60a8a9c1c351076d4e0678592dd84ca0a8a933c0fd24ce07e4047930d25ba099478b537f8de63902151c27505454c0e1a08df71cfe095c98153798fa6124a9bbc5e1073d4b0e3f98838a397472c87d807d258639949bb818322e94dde0bb8fc326de05ac825537581f6113c059535580aa052409f80b1016e00bc07d928304594b0e8e590fb01de1bcc79181ab04ca09d404792c3000a4b729a7c04303ee029c9a88254a61b023c13181f725b9472e03e91cb1e46074c9869137269e3f0c9da8e6502fa05948ba904b05be057a9a7c34122ea4d6c9a78e64a5f74bec381534f83a605c4825934b8232056a986c0e504ca09d40fb82a385460952984c36506c61a4a97ec1c70f79472e8e5917525fa4f8489b52fd84ae4f628e5c34100f90af63c3877a84af09d41318047010707dc15e8255043e1d3c3b0407d81060b1c12b807d23951d6697e82588e03013c92a43a7835a0bfa03ec3a704ae1c049868f2f2202430c0d59319227a01f4737816b02ee4c2482b407d9e5e440486181ab01ca023413b806d27aa1d6482b926f00f94c6613b80e5008609a49614759835609dc04680e527aa01a49f247018106095c98690c3074e3cbc163932b0e011d4e08284ba8e0346ac79787591cde00e407281c5011a09dc03487010eaa4b8c38487030e3601ec22e83c90ea644f498c80a9086a12248db8105097616ac8dd84710cde46f23a9c0e525e61dc413b87528e0309dc163870104754d1e260837309a946c61f983c48e0303940e2808d04ee01a49ba803901ca09dc38091b100f54c660d69309a6423f3a933c05124a91d668d59057058e039413b81c5011a044c9958e6f02ca3f3c01c931900d208d43ac92e324ce1c0c38d815708ba01ec00b83c9075a0d3c984532b84ee4ed49e6913ca61b095c13b83a701060b1c0fc930d1df209949958254a61b07e413b930d26571d84991d32904694c8608c937ca6274ca491f530d84b2095418882651e950e9e12b8083074e0b1c8e5d1cb218e467496cc31104fe07e498643a78de6095c04192d9218646ac737808d038a0e9c88081771f9e0b1c0b5905702320154075827700d24dc48dd9313046a4c660f981f5105a44f2989d2e30e36118c8db930b81f602c21d3d1ab038a023416393371f9e043c1d381f527c244f28d8c45d0bca0f241d783c523610e9e99b8fcf007603ac13b8069046a1d5497187030e36117403d86e907920d3c1d39309877e46c296cc25704ee1bcc04182c703f24b649858e8d222a05ac0bb923f20ea3fb43aa931d04aa098c9849154a61b494c12c931d0f314c2e0fc8277058e48fc3aa931d04b2095418882631c5642a485a817702d63e2481093098232015c09f52d983f209dc16380f725b248fc3aa931d2646095296cc2c725b14c0e9f08e54a5b303dc0fc8277247e1d5498e825904aa0c4413190b500ae02c217fc10f10a50bde17b868b05fd0c8698983b684af020c16390bb22fe459c8b6831104fe0c84791826504ae1d8c3ce9252864342ec8bf81c522ce09fc1888083058e024c3798e6527b6412c037930321f60c840bb87991f864c7402a811904b207cc0fb8035226e4f8c05b80fb25b14c0e85d81c5062203dc13f93e325fb1d8c3ce8320a5d707349bb46ed811a1bb296ec27527954b6601093d0a587022c984528781164ee2942c08b275149e603492dca4e701a497e526581c64c6242bc0f32741215613b934e8dcf01ac373485384fe4b62129c08f04a52146076938a909f118c9bc484781224e0241fc283271120f6035932a907711a4986483780e64e9a418c461270520be0459384905b016c112407b80ca01ea0cbc08d032d08d603482348157022c0554255811e09520ccc08d03310676046819c876f01ac1db40a78116029a20ac09108290ed603583b4877701ac1dd43b980d60ee20cdc08d033508e60348238847b01a411e423780d208da11dc0690475055e03381568827024420944178122105a054c08b015102b604580ac84b3023c12c44198122106212bc08f04ad20ae0379302903b211c41b4811908e20723f7c8470fdd202e42388108f93214c3e4476990a61da2375c83f0dd51d3e41f874e8f7b213c9bf46e5909e1b923d1c84f0f791e5e3d187968f0b1e8c3c2476f8f461dba39ec7a30e791fce40587f28fcf202c3f347cf90161f3a3ddc80b0f751cee405873a904f20c441347cd90621f323dcc8310f71204e41888128de32154378482190aa208240cc85510311e863d0882e90131e8440447dd8f421f723d4c7a10f51201e403882c8ea3201c3a84805905620123a2c82b0e891ba642886e88f4b21443d2474d90a21d32371c8570dc51a1641e8684907320ec342483390721a12378c8330d09005e37880168ddf1bbc00b46eb8dd6005a374c6e9002d1b963728016a4a70c440e2827f064148fe0349396a46f06ec9f5520d80e24d2a3b2c09725091d7e04b92868eaf016c9394731812e49e2215c099085502de04980b6847f01c411f442d813210b2218c0990861091e0388246848701c4121424180e20902122c0710489096e04b825a84bb025c12e425f812e097a38ac097247d098604b8260878301cc1e0416180de0582042c06d010902ce04980b2816b024c05a415b80de056a040c06d0101068604a81a0833f02540cf41a5812a) (ReplayFast.packedGroup 6 0x3d5e13e81f900d20c448e9825908ba1d8c97a879d24a60c8c16886c5206e16542a0819d0336157408581ab098a050402a8ee08ae701a40fc827d0ae53d2e14780dc8ae73f8c805833f2382424c7a5831123a6424412c81df0ec61e7419185730ce63d5a7f1cfe302fa05dc8864fe39f3e060c7f14f4ba0164704849831123a6424412c81df0ec61e741918f4b0ae7043c0bb937b0ae644b27a5cf4b200d424e7f681772229424618882590ec61e7492982c702c200749ae80f90161402e805903702ee3dba805c16502d63e7a7d9d08f08ca424a7abcfed201640240e2847123a53d2e23190089d53423c231909090a739940fc807d1d52214c7158e4105fe38ac33a8ea71e963a347ab8e7f02da4e9c70a4f579d4e3d2c19f8e8c9e9706ec0fc806923a6118c75593591c2a3c5e08c93709e170b4492942ff9c8237dc9fa8179218e0bfa429c07d01fe399438088528eb309f40fc875890a709f442993b321523e2485a93b11df206bc9a74853a76609f40fc88530de64d4c785934f1f6643c40bc914a9e173b2479f81791e15214e9d9806d25c24d4c429833f1e2d3aa6732827d03f201f47548f571e9642ec71550c7867e39fa85dc34b0686412a7a5cf4b1f120d2c86681670302408486f85ad24b13aa603e8e6504fa07e47548f57a6b63d5c715504b9cfe09f40fc87591d193d5e1a191451d193aa603e8e6503f201a41d3834b1eae38ac6fb8e7f03023aa408193cf1d560d0c0e3846323a63a327abc07d1cca0d2c13e93b31eae3e248668083a16a020c9274f5780fa39947a5c34b27661bcc1a1827d0ec13c5e7a5934f22a9214e4299319021e4d3c76443a783f23a9c86e9007276e0d0c7ab83a72421399603e90bb218e3994032910521f6060c0748177030a05ac8ba8fc3232a412c08c936f26e245fc8cb8f1708ba118c236919323160fb49eb83bf05b70b6c173913786d60da43494f17a1f606ec8e9801103ee4bbc89b8c331e2d441603e90c71cca44147e193f722ea05c482593fd82324cc60e8815aa20b05f488252ef811e09fc97751d3811e09fc1889330a18f01f407f870100fa4ecc89b81f701fe42ec7e1810f218e43ec0bc8163035245d4825885323a645fa863c07d276644dc7e190bb03ee1bcc79183a7218d4fee23a83c0a7f3101c04252e987da0f12894d12901c603c47ab51299e16039c89451d7903a1fec2a347618ec23fb47a591d7010645523b0c1f906221d8497453f7869601f217fce8d05fe37da3b0c2c90ec209629facdf7035239029f9c65f0da94fc60d681ab1f9e4d6c88053ef90563f3a9f5c481078d4fa633a9128a7cb118c3de53e3805205829e6c0f925ed4f1602d93bd905a4e86017813e9e2f4d4c78b8ee1035640da990c7dd09313c5e9908f17035643c2974d2e91e7d4c6678b83a71f654c060ef8160a5d30e9c7f152618cca1b52927c6f31df1474e96f91d1803a49528e6c6550c81451618882590ec61e748a251cb80de4ef28e0c1c5037644523acc311038a0b243ac519d81b612ea8b6c34900f945161a59253058e4ba49e25105869645d2863c34322fd418614681e1275d3f660f092609e6f168c2494e7586a20ed2041c0410105095e32b80dc80fb01f49d08257218e470479b8e75030605c40be910520c24f347ec4f37a38245b479b80df228a44140bc80f11fb24744027924ea28b037c8ce827d2632473279bd16d233a09f48e093011e6e472c88281870356474c9a7932f2289472e8b6827d23954c0607a804d01024c64882818726014c6607a804d01024cdc7ec8181260310248e940bf83ba01bc05f51cd9e6e039c8e892c5239a0114203930101023f6402891450107099c04151cba4ae013c0288fd9228a06b49a74257a74201f48e58257234a4c64737818302e205f488090571f9e4f360e9934aa6134c241cf5319a34a4c64880817902da3f3c9d39056a65707740ad53198de63cbc8d290c3279a415c99582c725d23f3c0d69319276a44f29e6c27702ea0b349e691b9265e44f29ecc6f31e5d4e0617982eb0d25498614d9260a25712041e242a38b82190a12bd1cb03f20a8c9d0912b1df2433412b938101de060c0c3930d27b1095e99b8f8902fa095c0c093d99c5642d499790dea2574e8403e912b27b23cfc0b681791dc24e9c76453d9a2564e8403e86f327b205dc0c1816b1fc64e9c83553db89020efa9ecce7f02da05e470a93a71bed4d3e133934ea7ab0acc18953d1887a02a28e5d0bb2396459a9e5c39d006608aa9e4c475077d4ee62fd83c6a7430ce403e537f8f7a1c7437e87b526fd4e0689590a8a6ff01ec00383b4a6ab13e40ab53498f2e1a12326c8070c99499e1af83c6a257472c0fc926701d644ac9c0833d00f944ae93391cb03f209d403e937f27423e7c9d4910d26de40dc0b9912b26920b1c91f8755263a09541319354a7534e847cf8171206e4e9e0ee934aa74305940be9037221a4e5e16f938583ba057a9aad35521e14dfe93391cb00fa0d0499b80eb26fe05f49c293e122954e2e103822ca6ff03ac98693e11f654c4e993807aa607120c1af83c0a5bb1bc43bd5267a39607e403e930324ce3c2c151c26501ca0a8a933d26701e603946ed8f5706820ecc79f8f1704ae4d6c764526783f2499c96e8ddaa6074c0c9bf4761a6261d82981c07d0de64cdc98153898f7a))) (q (q (ReplayFast.packedGroup 6 0x5092a18c8bb116e00a400d813f27c6024c04b8095286205544655431a86250d41a08f68923f50e409a8133123d50e6439813b110d50de354815528620b52a1acf5b1d6606ac7ae543387de0f02a18cf6306223d6a955c6a9255550bea1589b2a85b12fc28584d6a8571aa40aa850b026a13fc94c84d6a853135ca13c2c121671e143f450b18126025c04a8ee9216209948595425898a1572a11c4c324755086a0d82d11eb6404c0d78ed2a7c7032c9f1541f8ac21b62a0ec5f30d25506e0498095213a3dec0d78eeaa833094418c862f282f209c3c954159026174aa09c093012e0254776909f035e3df2a08c9d1063a24f2a05c5bb0ba9500e0c989c8a803026404b91cca147024c04a8f059e0a428a7ccd40b116d3c16a008f99035a3c12851d4032145503e049809521423bc40d78f80a81b1be4426540b860e22caa04c6e1112d501e36e89489df706bc0d48efaa80b195433b54039f0606bc7795401835206ac76153ff835a3c3a9fcc291041209029fbc28b27dd2c8659b8b2106ea2c3a33fc6790cfe13f29fac20f04221a4a9f8c08f04ea1c6a9f7c20104814e56233835707764e5420c53e98b52164a372c06903ea1b929f3c46b06ae17ac1dd53d9812211a43de53b781ca03bc6e753b18c5209729d4c10326f7074c06e536f8ab2163a9aec10326b3075406e5353a3ca0f648fd534f9fca0f647ef533f89060f1299cc2890e614c962dd85d8a63310e421b8ec4a15342a431753079d9a05cc75952f1820a03dc76552ef8a86104a975c3dd07b2420a77cc2651df14b8602d81448c1b183412352d9a5ea1c340545259812e0a4c06e524f821a044c75a52498d6a1a4a917c27503ee098c12a522384d24c1c055521383ae04840b0519388f6464a908c0f9016547068bc82cb209946f62dc85d4a37712fc28284d6a373206440651b78b724c920a4c11b033d050e0a4801d028546b695381b4a3570e1c27751a5898a1e2a8cbc4c509cd465614a8730a3270d9c1e0518b8ba60e8e405882487330e6401083a2a2ff03ec059516d8f0a0afa8b3c4c509d1455626284eca29712cc2da51458722178a89ed2af268544b62e0863ca25310942ab51158aca152a886c08d012241d426091058ff61f8c26b51018f4a1f5287dc4c50aad43c634385e2a1c707640cf50e18cc2037286fc6610cbe07bc06e50dd867a16ca86cc13d036943563c68736a19b0a4c39850c78f9a1ff2861c2b3063142ee101825ca16b02440479090a1532114412509388ee12e406e50918b7618c283ac4c10a9941ae1499338a0af01a43d987af25c64c540068236a097024c07b80dca043007411243e786be0f9c1df4fe380b202ca193c311064d3ece217843306c2116a7c4c05b04553d661db8f57a5e201ea41dc1d5020a4eb23d8c06709f220ec3d881569e97171c31e4ef981ca10ec02292849d533d642f58f529ccb075c429c121033d15462a881a08ec303fc3acc053249115ce2f0839d07420ff4274440582360fc60e7819e874f0d7c9ed42db81ce011421e80aa8107067c0d181290aad01f603e808322ce0b6c73783492202060c1a291a485b7430c07f82db22020e9c8d2816d02f24fbc82b43a7a76644f407f806d011a01a499f92e11f9e49540428f2f02f6058c023801d00a646e482b92df26e246b420283f523563d5c8db8283087a499216dc2ff236e0b6c07393d885ff03fc9fc42dba18646dc07f806d011a01a49db92571e5e0d0c00d803700a64fc404291ab235a0a0c0e2843d01521c1c3de845d07e211948dd91bd03aa3d2a041c07d05b6020c07480ed06924fa2041c2db00fa020c17f8e2b215201b407192e11df10bfe04182db1cca01f41d382ff01be4cfc72080e325ee376a17fc1f905fe037c9fc43a781060b6c732807d074e15cc3b087591c811d8606f882a8eb303c47534573a25207e437982fe8107020c2b9935b1c5515ce2b98083a7ee399413e807d0eb238ac7c490cd2766020a3acc07d068601f473293f704fa412c9d987611cca4fdc379904a8c13101404243a785b601f41d381e301e244a49d88ea6874f0b6c1d38e410de644a21d3c3a70ae7399403e834b068618221d3c2db00fa15cc16d8e6500fa0e9c073834b0686412c42990750eb241aa429c6f31d92059c8fa80e71e7d18269ad904a8ae739049d8912885b7399413e81f900d2023c03e885322da15cc854818302ee06140b590cd1f12437c810811926de4dc486a90e1037e182486e82db21b211b438d92e326e6201c12c8ea9063a19cc87185eb0ca13aa613e883d0ce6438a16dc3ed27ae0b6c9e44609830643340bb8f8902d640849b790d5037e04649b890e104fa01a40478fb28ae745b403e8e6510a619d42b945cd8b9a4f9a2b9c609212615cc0ee8ea88ae718242b9934b1fc53aa68488ea8a127060c9d44fe39fc6060c848c16b067e41aa7f1d03702e23aa619f910c8c1315cc13e8069011e470475486090232077c7f1921124263ece231871b25c63ecc91f4fe3a5b23ece16393d69eaf3d5c231846d24453d5e9178461244918268e081f900d23f8c8e98f5702d619c47d946038c0618243494f5783f209f418882590ec61e7478590369d534d2c8e0827d03f201a40478fe30622474c7ab8ea9022605ac168937b25d644b27abcfe323823d5a805c6c50b293f8e88a816b20e9) (ReplayFast.packedGroup 6 0x27422a8251091e1b8c361852f21461912371c099012e4c7a322d3e3012600a400d81410c8a26b44cc8981014a04d40aa8eb28c8b4f8c06680cb01320254858855b066e16a4780448f813202544e489b7286a156c2ae94571341027618e848f013a026404a90b10ab615744e094571355123ea1a852f249a504204ec31b11865044355809d0d8616a436c445591860ad49f180cd0196025c18987910fc60b2c19b86ab21621b0c4d6852f1332114e09a942c8597459482982cd2341051e04488b7028e21e448488a5287a4f8c06680cb0132024c04b802b012a263c052845304a227bc1518455139e064c7758ef11da6091c16585c71de61914331833688ab27944c780cd0196024c016801b286a42c44d383a1066e27e41bc831d1e91114e9f180cd0196024c04b80951e4e3bb476c81930596273c79490b1066d093e18d81918d624aea044c14711ce06440448879118622dc9f1824f286a114c446424f811222340448879118622dc9f180cb018200a400d824f03e205042b381931359114e06780cb012a26b42c68454849f21e446193e3012600b400d888111ee2654361862512da114c4bf80a506e60e6c76f8f3b059a3c820c8c099012a15842ad8089116e21e49f18191049e26b44618099012a025c03e86c301960304014801b0a86123c0f881410ace21cc4364567812a024c775941b281e0b34a208f5a891f032c060801b012a14c44d9888d03e202040f3886321420b3484e424f8196030404b8095135a23dc4d9888d03e209440c981e7213d064635589ad136615944e040a18126025404f898112ca150c700902307b2407204fc09f1dc610dc76f409f887210ec8404089916e21e49f180cf019a032c0158095091e163404486ad0d56091c19b809f0146028418e9411032622a2050d1db20f20b348c1409f813e27142b489d0813f158c2b889dc813b00a400d813f1e01022606780cb091e163445b887927c60304016801b012a1b0c04f8531077e02040f886e302aa218c04488970ac6224a044c1c70132024c04480970326064447d8861138a159c0f3902d1daa40dc81a824d049e0274050835725d9218e80d901303063802371c15520e240f40c18e1a813f21e446180cf0196123c2c688b727c6025404f8887133626642b184558326028e8699027059a42f204fd3e310f222dc24788630c4a230c3618503019e032c2c68147119e027c44b89c50ae21b8c051409f819e032c2c685630ad2274436a866f0132024c016801b0c3e0e7c22a809e919f1aa415a93e3019a032c0498097012a233c48c88fd22f642f48b482cb04a2460ca019401066d246625f8099012e025427f902720b61fb41288265106a500c83285b70ce2191247ec0cd0196025c16682d12352476c1328337238e19c436a48cf9e8a3b9c1668f2491870334015823e90c7033c065858d056a025447e886d11e623ec0c984c10ac6434c2a4902705964a8a247c8b710f24f8c04c8095286a22042ad855d0ac212f445686c308a6033c0608099012600b400d80970c4a12ec1cd848f110e266c4bd8969014a12347988f4f04a20dd44cf448f88a6027c24744538132024c371840307fa114a371c099012600b400d861f073e1162247d42f112d028e4b98863019e030404c8093011200b400d8097012a260c25d839b014a0dcc77a8f4f1e563b7c7a681c308be123c12687bd0dc5027e46180cf0182024c044802d0036025c04a83bf09760e6c4608373091a435c84091af242a3d3c0e1811300ce093412783a9075a028c04f92ec9103033c0658099012a1a2435585930abd21d63128536828f22b4370814710ea24fc440893d2162501a440c1930126025c04a86dd129250044a282511dda0294a1e8936828f21e445686e1028e21a4a1a86dd1102233c4ee940113ad233e36e8093012a50f446780a528a23e6477848cf930e50044c84881812e025412888cf11aa246418390bf287a220248cd43d1231051e9f18879115a1b84014801b012e21a436e945528a62774a0089d704a2051c492813d060e3f2aa29c6dd10f24f8c04c809528a642c42ad855d1382515e2b084bd2855514e36e943d28ae27444c8819328a5515ea0088c328a6500c12888cea8a70334049802b012a0294a2954558dba0334049802b012a266c4d5943d216225ec4cc80a50326514e11f8eeaa147026404b82a3012600b400d90a2919f02640498097014a3cbc20888ce9dd73bc476982cd1dd551460c9940328022742a27c839289b1f9c26a499f93420a8c4cf54219f2e3e040d58ec0a147116422b84a7073d3c0678090a306225082a25c52d09cd51262ea944790261e02a22c2b102660b0280ac2b1058121ce04c8097012a21cc151889d04a240647be8163213d21ce439801b00560254116889b043a3de484d81632029510e7c881ab1d71508604980952842428aa20c1af202522064408193130150fe459821d11b550f604c8093095a115aa09c2511e0142c604c80950afe156a780c09728263c040d581ad1f253c06a098093012e3af40d48f009ddf024c04b8095032602948588eef04c63bb2a01d403113950ee26084d70fce50e642586bca86f10442a354318a3a4ab243cc87910d204cc45948798052006c09f830327c6025c04a943110ea21e443982b505821dec3c3888d056a50daa1ac099012a)) (q (ReplayFast.packedGroup 6 0x396480c806d00e239a482d86d320361b844f5505b80e201b473481f500de38640318e9103920b44141885925c921761e880d501a22174829858d22ce41460118019027d2176272885d07a622bc816498592fa0ec44c2502d81a2030c036802300320d1c058819f205a387e6e68de51b9206ac6f14dcd9b9a373c0d68e1e9b9b06bc0d48dcca05b1b844504f59843a176a42ec3cb07a6122c246849101a2030c038806f00da018c01180191cbe383473d84e51bde21747ac80b1033e375c7128041035a02a40e192f890bb01b4045809110ba375c2268e7e9eb30a1413b8e870ce239ca7a7c8b51cf93d3600a80051eb13bce2dc85d2916b0f4c1ec91de915f22d401180190d8222bc0a28edf9e0225024eec06f00da39ec0b38e10936701cc4d983d307b23fca4d9c07300da37d41e58df2928301bc0368f4c915f22d43608941136622bc06a80d10a62164c76f89dd00de01b41e983cb1d0a386c74d816709ca37f24a0c8b50d8222bc039806f1de625047a783d307b240b40be81711eda139483e502d80e601bc83491df02ca13947f04f4f916a3bcc29888bc928322d436080d1018601c4037806d1282397c703816d03e238d24a0c8b51de614c44a089351e9e25aa4a0c8b50d8201cc03688c91e9e18644a083b1138a39f27a7c155116a1b0406a80d100e601bc0368e1b1c2638342c982c91c1e18643698e1d0bd623720a6c151029a4bb2779c87511692776039806f00da47c47518171211522d6816806d1e9e22bc03790531de64acc4ee92b300e601c403783d320a242248c78341241e0b4445a505380e601b475783d324514146039806f07a6422481bc16b224540b631288bca04f4b7415f50238582511c2e9501d811246f280dc07300da3ac42f58ea0a033035406885929da719d471b49e5a08a39640b590f492e325c44d7852712d525c6288851512e127764ee8e18915f3b4c186901913ca035406880230032163446488d1116a22bc4d688c5027e459a80cced313ca01bc7a79097061a27727d2c3b111b93d3e464851111a13b4e4f286c313ca3bcc35686af0c4a232445e88b511ba0ec47694ef381aa034436186ab0b2538e670181751c71279606a80d113ca164c7794f4d9e623d347a78def1f3305b46f04f4f80de01b40bc81631c193d360378f3100da380c6f281671c713d26011801902813cc6798818302d605dc7b34f319e623e5c0b88f5c9e6305940be90309e5708f439181569e53385c0b18df89e4305f40b2906c9de71b040378f011de63c84792d07102d64442790c171030640f2780c0d1018607c2779c06f00da3a1470d816d1c8d3bae0b2816b1f493b9e037806d1c36391c0b18dfc9dc73a1483881651fd13b7e4bb86df12e13b4e039807100de47c484582cd232129f60b581771ee1279636089e493f304ec9a187830fce50b24f9d0b32685279631289c90a6e1aac06a80d10186008c00c89e5097619bc36a858d098a04fc0cf84ed089215724f2c06f20da26cc4eec8c902aa22d24ebce0d1c72058c6f749c99366271645a8305115d270600c8025045526de35292c3256926ce038806f065a0bda4d6c4bf13564a6494549ab827646ea4d3c4090109268692a801f047d267e13b92788dcf1b9c11b499d8d1a1a44109499b83ae056a4ccc351079a0ed24cac1f5130f0a1411b48f789264c4c3eb404d809a23da4c1c05325b526060108027005a00cc91c84ea92ff120c1e0497b8192031c369866c92e711344b2c3610855252608781ad033124fe35986d6927b09ec0729314926f083411f47c5882a192c40387c4924b150c0ce49198386044c0ab490380ce072c38d48ff86de1a4a47ec01f027d23ee13e823c91ef03d404048f3872e016c2f148cf83de12bc2d948c3904e1ff245bcfb308ad2276410877a91371e1442686bc9107220c099813b14f9220e51c8135185d21be44d886f0276220a44dc1350266246a44cc99d026a226244bc071048200ac06e4893856a064c94d48878cb61ac436a4881809e4b2a43ec5310f1521e61bb88738b76174a33dc67b0cfa50a2431c6b3065a1b62430c3750ba51b8e26285ab0b5a156420291668c8b074c92c45678b820a8c8ca863c891f109422c44558b76462c31642cb8b762034410862c828f016405b40cda3d23a1c1e791f28147397c8b883cf22e502762dd85d5011345b440b407d917621e49f188b70112051c461807d11ee028c36186e3013a240a051c86d013200a400d80950a5e050447984bf026a0554a158f5b1ede15842a1855b11f5027631493e3019e033406586ad0d5623fc33683371216192418e907b23ba0b348c2407d90f2230c9f180cd0196025c03e888d013a227412880a30d861aac19b88a9063a0b2a051c0c10052006c04b852f0a66050404081551ec641440be8e08813b22340608099005a00a400d809705461b8c44d86c30a5e14cc443814110fa02041cf815506ee3dac708817d20cd01f643c88c327c6033c06680cb012a02742a0819300fa1b0c35586e3066e1654051845504a226dc2b889f288ab025c04a90bf216e0b24860407d812a024c77580a50052006c04b852f0a6605042b385ad0b52028c03e80a1130e25fc12881552031028604c809308ad01f6060801b010202640168097012a18a415190a300fa0e7c4bf81550141027643c88c327c6) (q (ReplayFast.packedGroup 6 0x24f427c81cb08da01c41a289731bd2113c2268fc51fb6401c048835700ed37a676585ad136b05ac75b4973886a24f40e58345095a25cc7ed493d886a01bc7b8844f0b5a3acc7ae81c1127a19d47b2493d80de01b46f080e1007201c47b08063003200941d78ef71ebd08ce0fd806d06b20f241b8801300de08cc27c8de10f8a3dc2119c1fb00260d6423688cd07920dc4038806f127a1f147b88fc5039626d4765844d200e0d5c1a28fdb012201de13b80eb00c64c5403b87af1f820eec008823325fd26d61e483710f8a10d44b983451fb525ce070803900e23f140318019004a0ebc77b8fb4927b01b4236806f1bf237844b98449089e072c6fb8dc900da01c46f480630cde19d46ff8ded27ce1ebc49e4973811602446e4844d1bed07ee1ac83d3119a01b4009806f1bc213e421a846d136a01b40fd806f1bc2072c06a8063068e379407884970fa6200c9ec87bd0aee37dc045854112e637224dac85f119a0d641e986c120590d6646689b500e601b46fa806f1eda0d1c1ac4df38fba125a4dac4f710bd23361e4801300e6009c00c89b51cd20e6c2248df31fc2406403991eb0ac2432c2ad8543119937ce036885f1be613dc6f74df39be639a47a44df3936a0f2401380191cd20e6c2278435002601c403780631ece3efc76081cb007203848328faf075e37ca734c9b510be13947348f971f1316b47804e6980de3d9c036816b1bdd37ce33a8fd4936b217c039806d136a13944facdef1fc20f4c7f249b590be26d427b8fe4936b26d403683d31e9237ba4dac85f00e613dc7f049af935e39f41ed91de935f0f541e68e7a92e337ec80183cf1ff1217e009856100e201bc0368025214e26d47fe8fcd1be626bc23689711cee3ab470c8e6901e609dc1e584f91d32217c4fa89031cb24b8c0fa823505a23a442d78341213925c62b083c90b5e25c24d7c07300da15840378e9f1d42384c2cc84f30b5e26ba6f9c07300de3e2481b83dd1be6421a81bc0730ac201bc84485af1e0240da7c4c56107aa0f4c2d78f88936b01bc4da90d307aa435c8288f72a1af004c86984f91191434e039806f21a641447b650d3802637cc0399051200537ce27988c8936b414400983c900e601bc0368df51bc237ec27c83cd1be6430403680711bd201cc6fa8027003212b4337839d1bfe184c4da50c1879225c285ec3470b613f360398fcd217a400c1ee9000a17b0f541e9900c9f9b01cc0368fcd1be9429e33a83451ff926d62f589b49ffb01cc7fe90a707aa42de1e991faa14f47bc84fc3dd23d94276037806d1c8a3ab470c859f09f226ba83dc1f924f1416e10e82c52023511c2ed500f84fa4c6a7fec07300da39f474183d11d013f5e3a68772875f09dc0fa8269075d3f1e061801901610ebe94280ab075e1c2c7e1d329046d3bae069806d004a096c7758dd104c6374a775c26504d2392a6eecea70876377233fc67f0bdd17b631c825c89f7446c1e9911c89ef13947a4435ba2620f4c8924013a0a2004a169c77d2029004e167801300e601b46fa82d320020f74801900500de3db42d4835982d63e72169c06d00e6004c6fa900500de3db416785a702e6400a167cfc311a1004e7e1801311a1045e2f089c08027004c1ea83d300de045c808900f1eea16b4775411780de045c80685a914fa3e8208bc06f0b4e16ac7b9816b1f4504562f08de6802701b46fe83c9002622bc4b8853d1bf5004e03680711bd201bc6f08def01aa018c7eb8de5037a05bc6fd85a71bf226cc23083cb01e21b0400983b109ee13ec08a81fb022e022c048808d1b9237dc6f1855312e507ee03680711bd20a1413b8dff0ce237b208bc1bd0e364b8c08b411580da37ec6f786c100e237a40fa81fd022a379c40688410bc2175c35e89e0822f055411e411583fa07ec378401380da01c46f4806f1bc2018c42f89b9059e0b4c14182d1262a4bfc3d78013022a045c1dd85ed0bd23fd2169c06d1f8e37fa167c5eb050a4c543d783bb00260d6c1ac92ff05a60b3c7fac6bd0de221027ebc5a90b563f366fd83d11bf13f1e6f886dd0da626f27e1c59720b53f0613b80630e364b8c0a682349f7700944164f9f8f7e1d527c4c06f212a0344061816b03e244ba4fac5e11f11240636f89f48f8b035406184bb0cde24040388fc11ffa17ac142846f086a034c0128f9f1fea0d5c3e286290c5609747e64f9f80e23f0433a8fd701d63ff4142843501a600942258ec504b63f34132931b0eb620ba480c4350cea112422789011e023e7a480c0711f7a240475d4fa7837a4272480c0711f8e3f0c069802504b619047dd82650c5624027cfc06f1f3e3ddc0b58fa69f3f01bc83d8f9f02d63dba83dc5eb050a11bc069806f004a0d5c3e286290c5609747b1816b1f25419e833816b221141c61e791e2a0cb009c00c9376a0b722bc37088e2a03303440a44ef78bc208a22d2c5a5214e06b478445a5835e06a477b448b9e0240641ee848b079222bc039853d0b4a448a829c07300de40d40b28f9ca037109431e501980e6122c03680d1018616940f88e3e9d374e64209448b87960f4c45780d501a201b42458e9b20321634262905109d9406603683cb07a60f4474c83c90a7d21761ab841289170f24457885d0a7e122a248c0d100464b02245c02700320f2442e839f0bc2184c1e983d109161244457806d20a6) (ReplayFast.packedGroup 6 0x34c1ea83d3212a043484b85ab022305dc81d410d8ac242f2069c06f00da38641e88e172182034c70d84f11191034e037806d1c3216ac066c17b1c05011e023807706b2004c1e480d5018601bc0368f0101a60dc41e78049136612ec3378e1d08de3f1c036806f00e2381c33a8e0b04ee380c0778435019a018c6e58459035e49940888e0103f612442a98e1a81a7011c780806f00da01dc1ac80130792035406980c300e2018c012810d1c0e380c0668e110752385c25d8dff086a11246e58e150082119c1ab885f0e0e1e8c20984150a8218a42488e0124ca09f412e8e08875301b403b806f07523f1c6e543a98916004a086cf0100de04b41e9810d007601bc1e480d5018601c425d8f89086a0ea46ff817720563b5433a811701c240bc3729028875301bc7c481772065011e03b87c506b2004c02383a90b4e16b403783ab075e06fc0e0833920f10ebe03780d1004640f40e3819f20250eae1e7803b0b4e16b4037807100c605dc819902b207a37fc33a846d1daa40bc04580e104ee4dac384874d022e40a40fa8269127a04cc10f43a980de01b403b8fc71dd6372c037806d00ee011c1ac85ad0b4e386c0fd846d1c06004c02080e3035e04420c6c5431c290446036806f00e2381c03186751c1609dc9b58709127a23d470240cd81a601bc0368025011e096c704404780ee0eac037806d06b2033402381171c09011e037807700da0eac70b87c506b21b0400983451c1603cc23080711c0e140c031804703ea238c42c88c904ee0ec41d4869b133e08dc35e87551082212c37487eb0dee04440c681c109fd0eae1ac807700de1f14009812d07a60d1c086ca7d2071033603789b3079e0f4c8404077802605944ee8013021a1f141ac812d00da00640b180cd00ee16b433a8e37119a01b42d683aa80ef004c3e2807702c60d1c76943ab9b9e4edc1d540778026058c3e2834713ba1f1403b8359075e004a3a5c4c109a90ebe36083c9021a04b406a80c300e201b403181651c6a390c6ff86751b9e38dc02093b7075614fc25d843507220eba1d5c06d00e238d413b808b0b4e3b9c0e5846d09f24bfc16883391c7501de009816300ed05360fa899e80ef0f244ee87c500ee0eac1ac87c500260d1c1e980c300da00646e780b307a601b40a68047022e38ca0a6c06d07a6373c2268e4106ae024421a80711c6a0d1471b827701e6118408680630e96178471981f50dd205343aa82348e97024403683451c6e03cc2cb84970faa270472443ab86b20f4c24387c500da026c1d583471c8210e422b83c9004e00641ce861313090eae00983590f8a21bc073804107a601c403688a7075610d41c88f011c6a0d144e08e371c661b9613b922287570f24453802700260d643e28041021a00641ce85d101160f4c038806d1e0238d42f083451c6638dc0fa827704d208843a592f30dca0eac11b48a78f8a0d1c4ee801306b21f14437852f004e03547cb842b06b20f4c03680130136121c2d985530afe373445086dd114d3e5e1e9806d00e238d443780e70082018c21a8391068a38dc1d7c9c11c6607d413b844f075e1c2c0a893229ec3169c7a4c5410b193c862a992c09c9301c403680630f7e1ba420a86291e423d240fc81f71c913d26038806d1cba07d47254f2181a6009412e4efd844a178a775c08b011e034c03680251f8e096c6e94edf835e06a477e49dd80260594009816913b939a634486910601277600987c500da058c1a38e448f8b004c03687c513ba05940b48e8293bb1f141ac806f00da38341ea906e8f8b004c096894100da0d6403787c51c1a0f4c7c48f208f8b004c0b287c500da004c096894106b227741e58f891d011f16734806d0026059409689411f123a0408b835908c201c472f85a91d0a3f1c0e58dd706921f147394e69802604b476f4895a40a47e431591a886b3004c039806f06b2225471fc16520d137fe00c9374927b09a40534895868e004c49e8359025a414a245c48b035e225249ec35902ee004a245c59f0915217e0d780e301510d660368073002601bc7098e7d02c60d1c71f42338d1a13b2009c85f06b2004c066c3c900ef1b0429e4013927a08cc03b801300e601c4037806d00c639f472f8e0d1cf611b40e584f906a219bc33a80cd1ce617ac1dd87b51cd237fa49ec077046624f2769c07300da37a671e8e43079638fa3e2c08b00c609dc0728eeb25ad0d66119807710be004c039806d0f8a37a4036893d0b5a3b4c036806f127a16b470184f91bca3eec7e38358927b414449e4e69811609dc072871c9bff3f1c6eb47c5846601cc03687c51bd341446fa47c5802608cc3e249b380de01b470889738796385a49ec06d136637e23e2c06f00da1f148288de08f8b1f1447ac019004a08923e2c4f90ac2078c2d980190f8a2336256917e8f8b078c2d983590cea01b48288dec86b33bac47a42338466217c1ac88cd0b5a1f14039893c919b08cc46680731e0224f68288f9c919b08cc3e2c07300de414427bc16b1ed90d661ac83d9046601cc8289000889f09a4055435980ee08cc03990511fe508ce1e983cf00ee217c1e4905100de3fdc7b587c50b5a05ac7cd40778792009c00c8077073a0d643098fa5119101de42f84f700ed07ee037806d0382072c701407783f608cc0368077095a37e203bc85f119a004c1ac81fb0466))))) (q (q (q (ReplayFast.packedGroup 6 0xde41bb8cf6a18f431c21f46fb8df62032a20c2c1288213faa54c21d05621bc4406940aa94f04ec16054a585621aa440e54a38f762052a50c3710bb12f2e2b28bcaa93f16ec317549d843a09bca05949b8ede205aa4cc21d01391ca63be8728a857055435484c30ac64d84a1584fea92f11f42c644ab88fe23fc219449b893612aaa4ac8c30c59524e01984cea923104421f529b843a4a6aa17c4c30ac650bc9b0521b86e6487490d84391ea1513e35284bf289d523e0648592a91b036425d548b8c8e15848e9548981b60a54a43c58d0db5521609293d6a9071ac436b5481a85648d2a3fc47d085d51f6206837108a151ee94f8548a517130c2b1928aa8f31584316864723a5488e09d9222a8ef10448d0547588fa10b2a39c37324fd51c632386d4a86304eca1846efa5ea1bbaa36c01f00660e6a924c5bf249151ae124809b04dd321e34e8699190d35d66ba85251a2135ce23e8592922b004c48a45059ae6141429481171ac935ce6b9946d28d551be2b489ac9ae7357c6b985131a0d51b6284851f1a2951ae69985071b1551a60ad82f6a8cf1b8449454658a1e3052a31c47d08fe474aa30c69d0d362fcaa2fd45f1896158c621545f8ad2159461c545d8a52145c61d545b8a222f42a2cc48524b5515e28b852b1a295156064858ca203440422c545386c210b28fcd1f923ce10ec7a25451897a139aa26c207044944262619108a8831df43f6542f8ff61fbc945542d86c210c2a15c7ef0ff5022633e80889f9b04cc7e6542983ce06c2a13c50f0a4a346aa0dc21d157d504634082c2a81f00c4010813ea80f15c42b28d8aa8070c1c5794abd843a2af29ffc5131b094fa61588305057d4f8e3bf880b05864f8c2ec5295856204cc182929503694f8e1b8812d09d94f46077814c9023209440885f0a76f131402f805b09d94ea62618bbca7330ddc43c944d10294dde25f8d82a6a708fc3084db38dc236ca9a7c13b09ad45967dd9164a64711cc99151c786f2471c3f284d4a64712b4217531f972e05545e9531b814a06da979c30720394bb6a1384dca5cb053475d516da2da205296dc6af061a0be295dc3790ba54abe3c0881323794a8e15886a70de14a6e15882bea533511c16252658a3e146c53152518d6a0bf28b4caa122d148b62dd9448a447509c6e251e9895a16ca8eec09b08b5476e25685aea3a71aac36a51c7902621ca8d7c057016d23fe1b688fea35318643128d369dfb00cc0108efca34316f4324862c888b02942224fbb8dc23eea550c6e1154137066e086df1b61465634485589dfb0dbc1b08efca323178c310839a90f7004c43d518f80ae02ca221c4870885462e23985aea30b11cc2d951838d06136a8b6c7e709b945a655686df153d459662e86df18a144be216902d88e640b288fc47308593f1e09e8fc6a23b1acc36c511b86f249f2888c66f0da9435686a8e36a0f3192483c51098ae2151a880c43308e6116a86bc11b027d434e29285131b1143061c3813f09d942b63ff8318a14f00c40108144895712ac06e509d86de10ca84cc7e71029425e3588610834f075c0d3508390861df43f082c10d06135a83cc571076248b2832d34f1bdd414e35593f2a07303cc3895037a6a63a0a817c49f205b11fc33b5019a186404e957933a9ffb16f432486329ff3207441286309fef0ddc93f4fdb8762400a1c5c4ab0716116a7e6c30720293f1e3c290149f8b1e5c18c4fc18d561b62282c5190a36141468e4aa18dba2a827ddc6dd18a53e9614a86769f2f1a5c34e8bfe91ef03b447b457380be15ca7c4c1c523a53d3607e80849e0303cc15347b183961ec2193c27f064d215e232885690ab03ac42a444f8086113a4e4c303139124960e389249dd7039c9e84ee7851a4ea276fc4bf28553b560ea93e884a709fc129484f81e2213a769c0ef223d211e2338846907b0a0441e42d984160b62724c05f0f891d3622f874c8b23076c2c84e4383b63c8242fc04110bd183614c860c906f03fc41b482f81c220ba1d5c5f7075515460ed85508e2b0a4438a4e41885e10b4262836109d9254e71b89529c7717ac3734e37811a023c8614e35818e032412e80330859381e24083e69bff08741374dcd8a5a16ba6e2c13b28592c3632389dd865a24fa4e0c31b127d26ce145824485b30b64121499f8402090a4c3c0eb0dcd261607d80b48dcf3d3437348fb83f223ea49ec379264923d676f93ff21592336352869b0d4237120c0c1811bc1229e1bc8377161921660fa82830469212e02792508f8b178410182288f4b13142ac476583b605223adc35f27911d361a9843708251bde2fd897e8dd308243b246e581fa269a2c8c47d0aa61642248c5cb084618f2245c9fb141a08744fe43af813201bc17a82ed041a1a4c1b7803487571a1c346820d07530a2c120435980b202c20fdcdfb02e23dca0a9c3d7087a0114073846106a2054c4cc87ad0f5e1e943eb837b0a3a124a0a9c3d7087a0114073850b0a220dec8808492822f142c28885171ae504361a88461087a011416d92850e16054c3d783b481a703fc4d34077810a4b2c0648021077d011e2f5898680270354061807100de0f24009835900ee011c06983d500760f3c1e9904d210642546ff86751dca418c070810d097619bc21a90990bd6045c822844f0eb62652086c06f008e01dc1ac80130f8a) (ReplayFast.packedGroup 6 0x168646885a128cd24c636c831b12220ad416a490d8636507a480c0eb00f516861678f0102aa2402167c5a10ac20b3a2d0c01311d255d42d08863121a24d449895710a6227e449c557191a21b844a345a191a21444471957111a2168436c83412aef01cc037903b09f2448aabac8af11d23c04431894691d3234437088e8aae705ac7ba459b89e613c42cd9034aae301cc03791ef09f241ba471c8d10dc2238aab7c6390859437e163830e9203234406880c300de008c00c88a1027e07c40f381331eb9238e47188e991a22404464856911d12406457890091c71aac4714f018dc22342656c68f0d0e0bf264fc2b30de132561fe84ec991319548964c798466178a632c27b1e010c9e0e28326889f0394227410d80ce04325fdc7312a6608b414a912c864317ac190804692871a6c35e44fda1be13f4aaa8c9f18ca2fec64485b30b6a32542b085850b06140c29684c318f2250c3fd84c32ae1251644d9342928725144a187ef256a32b432d956697f7437c27e9555193e3254ab784bf2ae637145fd55738ac231943ef929f2ae315240c98a50aadf13f486f85b2aadb0174658d27b02811fc6099934289fb12cc33784a5128a250c25c84fd0b4e1fc227ec943128a129425c84fd0b0a1fc6aab86da89fb31e44a1894521be129464a85152ada32c434d848702be55bc36d81910ac215fc65683c5193e0ec42619123211213f40b587f10f720f8aab7c4b9094a25144a19556aadb12e4aab87f68cd71ac433586d6aad7130c0c98548aad304f49a15567a52219daab2c5850b654cd60829334aac34ae49499342a1bf55844a2894321be1b649f99562a1bf160cab089451286437c36b956383de555a86fc585128a250c86f5561867a07b40f78945128655842c185ab0d9a03741558676aac307b40f7894512861b6c870c65f21c1557e33086daaabb10742ab555b8b064fca953c4c1026a135c95392b8aab30a3c9ae555786620cbc06e55558afe16caaa9c1fb1fce3a0c0b2906eaaa318fc38a8610aa9f024c04c8458aa9b025404c855caa97367c6a385071af9552612893d4aa8f05dc0b18e0aaa8b1a3c34382fa92db145c295896c8c17182c349552184820bdaa03c1cf2581368e02e81449b07501c6c18da29b331714a9048cd919a3662a9dc6592a7619da135c25104d5516ea2d8bda93af3cc44eb489d913a18baaa1c1090b020372a94c4ad08b5487e5698acf06e62b428cfc3852333131c27651478ca618fa89fd21f241544e68cc913904d23c9a79cd1a7238a09947a14f33813254a278ccf19233e3ce413391469e333c6413182691e653c6678c8265227d488623b8592a43f487c3659220aa830a2412f553f9dfa10caa9ecefd085954ee144828f0c7d54e6144825aaa6f014c965548d818a5232a9ad14f1e8609a48e24eeb808a3baaa99c20304c154c636e952483f707ec0be81671c3154be06380db097619daa96c5c10ce218faa95c251203140860179020aa530d8401a552786c240b4215552586162b8aa91c4310b860d842f15521803e00cc8c8411182223e8c6fd951f82d63dca088d51d02223862a8ec16302ca3912a8dc66f0b69546607c94fe98b7316c5c3551786da10aa995c2fd26560be2a64c0c52991545629d85b4aa270a5c1204d739ae61572a88c29b0cd9530624083c0a22f3a4488b816b20ed10a6214912ca6ef51d42ae4d69a9824ddc6b4550f8dbe2c52a86c5eb16d9542e58e8b5f091a2cb2a84c6b529f61a4aa2bc52928ad541e17e9505824a1a4aa81d1c5229e098c8d34c5b981e094462d55018c86196412d54fb856e53eaa7fd4fd0ced4dd602c9374a9fb031c064866ca9f70ae401a54f588ee12ea45ec013117953ce14c82409e4b3c947424d838ad2360a675cced0c9233aa6bad4f529e635d2a7cccd5267630daa7bc69105f153d66a38d7d0a3236f2a79c51f0a3634d2a78c5690aca2cfaa77c2bb0d2553b635b8692a9d71abca7354e9823a047c34946a38d2e1a8aa73c2b905f1318e15982b118c553960ea904a9f1307e47c454e3891a538a6ccc6991b31538e1b9851924395386265842ca51312b42da4d638a46358a7d9d2890a42142c68e441b88ae3ecc20d9262a9bf145c2958baa977b148c28b8bbc9ac7145c6b154dda9ba147c2848d1aa9bb34342898d62a513359428a8d0ea1032f1c2858bd0a0fb420470883d320f91bd635484c3082215c437a9288a9b74d6c20554d9843a2b1aa6bc35f078553562dd862c92eb004c4ba52898ae24a22a69c4bf167d53462dd94b2a99f0ac4a4c528989864a22a63c379298d125e9ab8496a9531aa4a5454cd8ff6202ca05549ba93609c2351c6a10d46325aa65c7bf0fa952a62dd94a8a99303242ca51c7897e471aa63c37719fd530e1bc94c2a98b160c36d54c386ee33d29d4c4c12751530626084c31ac912be257849d01b948ee28b8d849187230c91d5403a8060c245fb54ada95a0afaa5fc8c30a95022604485d4a7870e1c9e154b38d3a52caa28c37128a10e061c084eca797017c9e554bd8a1e146c5de54718ac251c2a50c80b0efe0b1415f812d0d02528427654bb8ac210342a354b9a6ae124aa5bc7a30e0d52d6079827b25ad52ce15883071fe952c642086bca04f0ac4183902689b742cc26d547ba8f61deaa57c21d1591488e1588305244552b6a239324a957)) (q (ReplayFast.packedGroup 6 0x13da7adc3c90eb6078c07183ff074e165c7ad81bb03d61cfc4018f651bea3dbc2d887a5200a14bc2c78fff08d23dea7b7c5a7030a400a7b2c0e3074e165c1ff81e31eb606ec0f5873f10063d947b78f7d8b4e3e048044f6f8b2e16c43d28dfd0a5e163c2368f7b1bed3d967be80e3074e165c1ff81e31eb606ec0f5873f10060f2481285b10f4a14bc2c7816b1eca06ec7ba8f6f08da3dea812c3d507fe078c2d38fbd9f0204427bec3a707fe3d6c7de8f7d0b4e40241ea951ea01337ec7f6c16f1bc13ef61d383ff1eb63e047be4f838a8637da7c0c5a703be13a4264815a9efb01ac07183a70b2e06ec0f5873f03c6022c2d887a50a5e163c7be8ff12012119c7bb87bc9efb01ac07181bb03d61cfc045846d1efa1ef27bfc209273d3df62c780e3037607ac39f88031eee3fb47bdc543152e1b742bc4f7784f20a0c13f8f77068a3ef438a8fc89eef078c8614f5b87921d6c071808b0b2e378c7c3806507aa3e342d38f8f038211b40f5873f0f7a3d6c7b28f83050609fc7bd87151ef93d9603781dd270a056c16f82ef05d60bcc1948029003a00c4a8384af0bba0e727afc1c1037a3dd26f8ce6501c605ac0ec80650346155c22483611bda0cec2b98f651ebe4a1caba8df09ec70764732806501c6022c0b58f75034615042ab8577089237b4402833b0e323d9413a8df184f63d8c31c8f76874f37c41ff83a7035606bc19c95829e0b15049604e2f84ca09d4150436586ca0e726f8c3ff03c613942d8805d1f0108b62f0822c98ff4fd43af4bb38b62154427443a798fe078c861834503c60e9c2d883ff18fe2ecc27283c90eb638bc0d78e6507921d6c2728df109ee0d54782827900d606fc071808b0f7a1dc47694df19be205ac7b44f0588da55cc6fe44f789ee37d2717c1ab035e038c04d808b03c63e3c6f18f051f0e070423680651c5e1ef43b883451da63dfa717c279068a3dfa1d3cbb3079231fc0d781ab07fe169c1d384e90eb615447c38de307aa3e321d3c76507fe06ac5d98c7f0b4e0f24717805d074e05bc0c290de874f0e9c86d4e2f80ba0e9409f81191c5d407e1ce8031027d38be80f816b02de38ba80fce01204a0f5480f50dfa4de38025d9c1e3176613942d8805d07fe3e063b281ab027e046474dcf811d35430e33a834c9f0306140b78e009d3738bc0b59024976731fc1ff8f8109d214b429785a7095a06bc0d595812b060ce474d8bb3174e32dc60993430dba1dec86f878d278e430c1288cfc9767121c1b880a517322de49a186dd0f02437c3e693c7087e37b45d984110aae2eb2a29c69d0d3631ba7c0c1e307fe06bc0d584df0b6215446f181851f1937b6239945298ff0ffc0f185b50a5a14bc2728c7f1bd93a6e5da80a519fd37b60d781e30b6a16cc70381ab01c6022c7c0958503b639940d185410aa60794ac19589068a0ce46fa8df91bee37b46f8806b08c20d5c21c82791d3549261e98f6c9f0306bc0d58c1f198e2ed4ac0958326860d143bd878d21860994abe4c7f87fe06bc0f185b509ca137c297852d0b66381c0d586dd18fe378c0c18f8098ff06bc04d81e303b639940d1819f2aaa154c00e8031024e115c1ce90df2b1637d46fc8de11bee31fc21c92491a9e0ec46ab558b835e562653e83d309ed437e5db80a51a013e060d781ab01c6026c04581e31f0e3e2c7c0806b08c20d1419c8f7f1e0a09e40df87190f3a437c1925587833e55e600e9578ab0b3e1c7c583d31bc50c5615a8314ab0756047cc8e651f01560618181831f3239946f14deb84b637aaabfc1db033d55f67bf8e6506a955ee0ef815ea63f05e47cc435586aa551c6f64b29965202945614f5b9eb605ac6f14f9983c63cc47cc89d6a5ab0bbc171834c87ff078c02983ff020216d429692ca9fa309ec96a8c6498ff4c7c0528c7f02aa353a7e7cfd108723f3aabcc031073955de0b1816d1d8155d604782752ae3098c96b43ff83c60ffaa33d2c50b69507e4ee807c87ff014c962808107fe16d23d4c7a90e2118260808608828b0824148823e809f013c0a253ad88f60d9c1e35355801e4bee00a9278a3b30eac9fb85e29e6f0f4479b518b86c251d2840c4710ca13c062bf85589c870a641224bbd8afa462c2ab49c9827a4052044c679011126ae07592fb00f508b602f822c930f12cc6e6496f88fa10aa4b3cbbd210115d62ba8718927340b432b863c92630cac1a647ff80be3cca2a4c7ff0a91246e13b8986922303cc24a471780ca1c5a474c2950c72097a471c20d048522be23084f51331216e080806d03c24eb23dbc09705220372377c46706ae0ed22d0c10f03760662108c25f04b6084431e459b8242390a2b5c1cb26a9134e1a883cd09a60dea1aac17702d63d9216ac5c10c7d0b3e32a863e83ff1f843db406391d2272403188c8827305ac822406391d2238c468807300de0b3c03185a1115e49342b086d90daa0d042cd8341115e2344abb859f02aa01bc337909482630b448ec4063859e1aa447488e311a2018c28185a1115e15842b585630db20c6c0aa82d510b62454298891b097e244449882b50f1220d43c787e1237649f409c813502620d5418a8313033207fc37742d582aa238c45785610db20c6c46885630d52004c15882d50f121df43c787e1135624e44b3896f098a15640c79341129524e6298886f202924d69a190b32375) (q (ReplayFast.packedGroup 6 0xe442734bfb890a55625d9c48508fa3d2a10fc0eb04ea07dc01e826305423f5c10f41eb8b3e07aa536d1d320c21fda37dc4c10b760de42e984110df5252602e84e6911b0c7415a83129113130ca1b475b8b8e451a0c6c75b031a06b4850486d84d20394936486b8236047c2ac4803895a11423f9c6531e951d6e0d7818c8e931a24a7b474788de38ea3a1c0e100f51d060df80f10e391c3623a83c48b43555c36c44ff8b5e04142d844f783be55ec2ca8329127d103e20781ad03523c1a207cef5035e4292116c22d1d8d0ffe0108080874f3b347c681ab1f450c867c281ab1f3508b67ce81ab1f0d065e7628ebb1d8e11bc0fa8351079a0c820c6cf0303523bc209ccb6729b22b82056c3ff015a13940c68197045a04e218fc4ff063e05bc0b68e82863f13fc70681871c31065e0cb818d03c602b427285b10b6a0e9c1ff859700860c7c133805d068a04fc017953909fe103a18fc0e310d621b405390610e1a1d140f581bf037a383c0c29076832f065c0c681e3015a13942da83a707fe1684116813904d20fe450d422d89ee02b20cbc1e307fe02b4272818d0b6a16c423b83a70b2e0c7c0cb822d07921cfe1af83be8b4316840c2816b20c516863a18e0a832f01740718345067604fc3b2802f02163a6c0dd81eb0e821cbc0cb84ff2a72103c1888e791c1e05d4748440f9cda05b4704431f83c6038c1ff80ad09ca06342d885b500ba0e9c2cb858f0a82154c74d81bb03d604fc3a0810b0e5e0662116c31f03c616c42cb822c827316840c28138845b0f2402e80e30eca04fc74d802f006206ec0f587410e8e1cfc38487792782103c717822c863f0c7c0b5874382de39da207c25b04c22fec1398295081e44b40548435073908b6116818502d641622d0ce5902de3812116c22d1c9513fe0c2818302d641ba27bc05d27791226122824105ca0832207c08b000200e43de8e5308ce39521aac02f0ebd0c7e8318e0b07aa417a126c3f90b69092ea74813e831b02b40a7c11900ba04fa08ad3f504b502b61ff81e3015a05ec08a85b51f7a16c208ac0ad02f2038c1ff83a70082165c0b18115029e022c0c685a71c0e092c732957b26e200bc12681bb03d61d043a3873f0e5e1c243cf85a10152150421a857b063e3a0421c8e7e863f0b1c04582df05c60d547538e8f081e0c7a1aac08b08723a747468461063f494c18f87bd064a1b7444f431f84e60a0c12d8e5c849b38a47128e2d00d6118416f82e31c4e38840df828325a5092e0bc81e30b2e385c4eb824b037e0ce4707424b8082038c0f587410e5e1c2405484350872385423e89650a82154c4a48e00831b137c29680ad02f2038c1ff83a70082165c0b1811503c6022c2d9875b0496386c70989d7038201ac23681eb0e821cfc397870910061ef4053818d1c0209341708e0f04f20d141aa42e183b2020a126c1c10b1e0d142a095470af209e413286c51c1e382483582e118fd063670d818f0b424dbc0c6424b8a5a078c2d9875b09be02b40bc80e307fe0e9c0208597022a022c732936f049606ec0f587410e7e1cbc38485a1246e02a4053831f091201ac3de824d1cfe150c74244899d46150c74e431f881e3aac2368e9c849b09cc126831f1ce2150c737431f84b600bc9fa82e727ad092e07183ff1cca02b40bc811500820e9c04585971c6238a47128e2b038201ac1ab81eb0e861d0439f870927b2029c139831f0dd607cc125825b1c450c7e732810b025e4f5c96f88631c4e28ac18f8a40829f078c29792b30b6255ec0bd8e18822b05dc056c1e301c60ffc1d3859709ee16cc2da852d0a5e381c27f80ad0072053c0f587410e1202a40f185b30b6a381c01c814f01c6165c0f587410e12029c08a848920020eb4503414f837606f4ac28e6524923dc208ac43500ca078c2d985b51c0e038c045859703d61d0439f872f0f7a09ccac48e6526e25614017810b032e096c0cc824d1f9e15042bd40ad81c60ffc1d381e309ee16d4296852f09fe16cc703809b0116165c6fc8df500d611840568de1037a053c0f58889111a1cfc7cc87bd04e61d2421a84391bee11f44b283452a8502b66fc8e071bea118403580e3011639949b89585005e0074018810b037607ac3a0873f0e5e1c243de81970fe602b40538435008604541ce47f384e609346f5414f87fe0e9c0f184f70b6a14b429784ff0b66165c07181bd03d61d043978df91c0e37d4230814f0e9210d421c8df708fa25942a08553033256123a4cdf30e9113fe0f185b30b6a381c281856101c6165c52f8a6b09fe37e46fa84610fe637840de81eb26421d223f9ce071bea11840718e6526e2378c08581bb03d61d043a4872f0fba06642498541086a10e46fb857b88fa259227fc69b03c605ac0c186dd14da555453084c309fe1fcca1c44f787fe0e9c27b857b176637c40dd81c11ebe39947c74df181c60ffc1d384f70af600e42cb81eb26261d0a5d9c16b0b4e3e040c28f728af7078c7be85b11bfa14b426f875b14be37d427c8de11cca378c3d2936f1f06298227bc1e301c60ffc1d385971eb639945d9852f09be169c27b8f5f03d637c439f8de11bfa200c23684f90af61b745464df189ee01ac73280e3011607ac39f8df102d63dd42368f631eca1ef26f8c06b1cca038c04583ad1be21ef47b284f91eee3fc27b2cf771ed113de73283c90eb6) (ReplayFast.packedGroup 6 0xf4c7bb46eb847e00bc9eb46e58206472a0cbc45f06a61052025c04b06a203c4230806b0fae1f743d788af13320edc75984f10bca3b3c9fc81df1d7a023c0fb82810dd61c74085902702c105768618ec7032e3b4485281971da21b94766815d074b11843378eca82bb03f43ac8ec5074a3aec0cb8ed11ef205744cc8eef0f663acc9719209058e4282861c3f71e99428685081f5046942963388ebea1434ed475c507b8bca3cac76582911d7a0a2c75f82991da2019c13993f1100e193c833c0db01ae1b143658ecf0b2616ac2d3905f9d6e41060b78ecc9e570a4475e808f05163afc14c8ed100ce09cc06d80d701e6119438e936b0f421cbc325864f0c561b143658ec91d9e16542a085531d6a493c11ec311033900460e4806705a2002c98a92ff2652004411e400b80160034795503381e609cc14b82931d763af41a78eb9201e49ac150503184e60a2c1468ebb1d8607e41688919847a1c8c48c5027837a06fc75982ef1d8540960919504a01305ac6e4500781fe40166e481031369400619f8ec29fff0fbc7654ff183c21b4c31c855d0b293f5e19f8ec09fa3006c04c80c11d9202042038ecb07ee3df47634fcf80da03fc06e4fbd87a60f5476585a71d993e660df82790f793e4633781089f1f023c13f93149f1b11e436985a70b253e1e2fd93ac9efb3da47c38f7d1d7d3e1e7c38ecf0ec24c6476280ff01e2117c06992551d9a007479b87d70f5e22bc9b88eb29f0f1d8498c80f108be167c24987d70f5e1bbc27880d31d993df622f80f100d602447bc8f7d1d9e07049234f7d9efa3e0e0de81bb1d66399475a4f7d9ef201ac048845f01e24dac3df87bd0fa63df4078845f1d9a3cdc98c8f81880254da7bec45f012210249978eb91efe3b1c7be85971306021476280c501923d243a64f7fa256179430092e49efb117c3e989831d8a4c641e584929ef309cc13a827704f63af475d8f7f1da13da61e58ec500a63da242dc46d10b63b3a777c3a51d7609dc07e86e50eb23b3476281751d824ed40428eb9080e07d476588af0f664b8c11a87ad85a23d7a1d2c1971da203f414c85fd275609020cbc1970f5a3afa0cbc7610dca3b3407e93b3010a495475c801f032e0a2c30d8240832f0e940cb47ad81fa495407e87591d8a3de4237806d0042014475c8f7d1d761b940428ecd0792101c4cc8ecb0f5a1ebc079931d0fae125424c84351dde166476781d508fa51d43db8629245e3af27becf5d0bd61ecc97189949ef70d447624f798dca3b3427a8f7a82bb3de40ae8f7b9d6607449d1415d89ea13e47668ecf02ba10242d4925b22aa14da7bcc0d9090a3b3c27884f91d9a3acc204815b003a01fa7bbc0ed00f53dd61e983d107963724766815d1d890a8613182a09edf11f41b6459b868605b475b43b9811e41ea1a7c5eb08de03cc7b28dc9265e4ed47668eb71d560f443eb87af076e0ee41ab834f09e23b242cd8ece9ed30f249654f6581e60a141e987469bdb11246f6485b88ce11847648ecb0132216a7b1c27724f205340fc8eb9219a3af22cdc1bd0376166a2cec33d1d8607140e4859b9d6a166c759434f86ae3b241a88ec5000e003c1a7827b01e61184035871d0e361c4c3ee87a126e610d424c859d0c9617942f58ebb1ec63b3c2bd854f0ae63ae491793f91d793d8e079849904f616644278ecd1d6e057438b8dc88b3b10d41ab8ec9069e18a4a3a859d1d9d3d7e1a08ec29ebb17ac1a8846f07753d6e89e93408bf317e4a0e4ead87d21bda5cfc0dd21c22e7c9f94e999d5a3a641e9921c9d5b0f2c1e78eac9adb148c2948d6c9c8b0634a104e399c7239148878171207538e671c8173031240c2783c17302fe06147ae4bdd8dc22f7276dc0c524a93b5e76b826704c63b6a76bced704ca410250fcf07143e04ec50b4f07826604d45be4f038986374a77fd067030605c48194eef9dde401c21d8eca9ddf10f421b8ec89d5711842d183d109313a9e3708b589d3b12543ea87bf08293a6e9ab849494ff29fc09d8a3a9d1f04ec09a8a409d1b130488285469cf3049c0cf4e0383264a924ebcf3113ae4c7c6f281671c0539de07f80849ce30acc2de8193283139be2dd8e4d8d3a409a4abc4bf0a12135a470c869115a504c47048f5898204d426b409784a202640498097012a02947978eed0822064c4ab43a791ea0e9a470c8e11c62236a6eac52d229522a636e88a89ba71044a4a85469ba3099c1328fac93a302942234991a8863de24b1ceff213606b47c845a5819e032ca1a852f0b1908b62d2822c9217374c4858dd104c63752485c26504ce3932454c96313a226444858eef115139ae272839e9c971ebc1db4dd39ba6392c1348e6a9cdb14c48d542bb806600c415d4e5d89861044a5288250c5908ce1c882332289396601884cb1c771574abf85569c63025c04c82a29c5f4fe41d5863e9c5338a461a4e2d81fa4eea715c6e117e938a61bc8c24847307d411c4e27a8362d62340c681057d21b6141886d10b1388e2dc8e21a5ce174a70acd07027a298a707c5b92545382e09e8a6a9c132a0c09d8a3e89a701242694e0181e63f426fec2b31bef094418c49378b8e18fa174c611126e0ba43494937852e24da1b6c36d0a9e10ca6fac2f905fa0774a83815a8ecb15743b285569be74fd412e4df180aa02da6f5c32d0321378e07e81f09bc3)))) (q (q (ReplayFast.packedGroup 6 0xc40118029017a1174232846f085a3b2c763849b2791181e046827302161d8c98e92f526d60674237846b0a823b1c9388ec88c0b048475a808d024a048c1398837058e0bd417786931d8607143038ec700d609f430285c71da21ba42378ebd0622213c48cc71b0f3e494a427c6e91d7a008c01480bd01be268406e8ecb08e63b243158b068c0f20dc091812505ea1a4c01786070481183e303860f0d25182e9d884188b3702f40af427384e6182c768427d805e0902139c27d04e600bc11f827b1d7e0a1c761827d05de0b74759859b1d8120de017823e8f6f0f4c7b48dc88c1709f4139802f273d1816302860a86ab1b4c7f884cd0b2909f675d82831d8609f41aa8ebc8e830cfc75f43ef817a056a1d7c1c126d10eae1f793c885bf0a1427c85eb1231012e76383c905be17942f58ebb08124fdc7668eb90096213a16fcec706a211841e483b70f5e1f5c42740379d8a3b1c1a8846100d602641e489a1017a11f43388ed10f6e3adc01b806d01fe3f3c9c69393051a3aec75e8ec30bd606fc7258f8e806f026423e86711da21edc75b8ec71d8a0f2405e8dc9006e17942f58ebb27ee0a2c9c683ab00c24fe44d98241005e401c77783af1d6500de1a8846100d60edc0c1816b0f6a3b0475980372af6399475d82df1d6a0a14761808d0e811ede76384610792268405e815d020637249c68ebb0bd60a143734713890602f41478fcf003620da1b6c9a100d2057475b840913063b140e783cb1d9e22fc9b441cf82ba3adc7be8ec908fa026405e81cf1d7e03fc9c686711d7617ac76841cf82ba3adc7c181cf1ef217940ae8eb71efa3b2423089a100d601b43db87131d7a0db476885eb27f23aea1b6c0c708fa18e4a7e836d0d9a37ca3dbc47d013211844d0806b017a03743db8ebb0bd63b4414a95751d791ede05e87b705323af4768808f04c652d2389c08f2ae1193e080808483af057475b80ef1f063dfc0e7d32f1d71061e97188fa817b061c6e480bd079246620c3c0bd220a3b2c9048ec701b20f6476292670bf6193c76840bda20a3b2c05e84631d9e077c0ea8eb31d6e40248828ecb017a117c76492091d8e061c76683f50e1d061e8828ecb017a118c76781df1d6607540a6c16f1d6d02f68828ecb13421c4c0e78eb71ef637240eb8ec303ba3acc05e91051d9626849048ec7030e3aec0dc80c502de3b341fa93bb1cee3ae40a68ebe83af441476589a10e263dec6e480bd039e3adc0c38ebb00d206e414191471d66077c9b48ece817b441476589a124123b1c0c38ebb01b2024404680bd1d923ad41b381d703b2076c7598ec31d9e004427983bf07ea3b327bdc1cf1d6e3dec0468eb503ae472a7bdc1871d76193c7688f7b04ee42927bdd1051d96268438981871d7606e49c841cfa20a3b2c4d08713030e3aec0dc815d039e074c6e48eb51d8602341419390934303b407882088e2717949048ec70e2637241fb92091d8e036406283ff07811c4e2f292091d8e441476581871d7601a40dc80d913423dec1e0919306be3b2404893190e2526860c38ebb050626827bdcf7b24120fcc7635209a20a3b2c0c38ebb00d206e49048eb303ba075c0ef81d11d863ad47678eb705060234078921d1b920f4c9b4521da43a466291bc3cb1ce948768828ecb24123acc0eb8eb5011a06e40c38ebb00d2074475b80f103ba3b0c14181df1d9e0f249b45209a43a3adc0b58dc924123b3406289a6a43b44147658461030e3aec0ae81cf03aa074c6e48eb51d9e3b0c07684f9107d48268828ecb08c2061c75d84f502de3adc0ae81cf03a6372475a8ec301da20fa882d1051b92101c8ccc0c5010926864d08ec2a20b193c3378ed0a18703ac33a8ebe9343074c0ee91cb1d6d1bae07780eb04133adc0ae8dc8830f08240e88eb70dd637244d082e31d820314042818722091bae10481d11d6e035c0c186eb1d81082610491991d6508261048ed10c9e3722104d0c3018a007c92a82091b92472e0b58eb2841308041048ebd1d6e073c0e98eb51d860c443388ebd1d723afc1318ab29343031406b89a0a363076c36c519982ba3adc8a3c0c502de0214882c4091d99430e06b939e8c9f193c7bdcecd260e06140e88eb68c9f3dec3278eb69ef7035c0b581831d663b047bd8ebb0dd70b8c3754f7b81b244140b58eb303063b0436091471d8e03a40dc806503ba3b0c14381d71d6a023438c88050e36201c98a87af03be3b3c36590c3210218a48cc83c907fa3dec1db51999d9e3ad40dc80d90a7a14ec2cb87a50af2150c764843306c246628a3c3f307ce0efc29d90db86d213b2861c5e50bd646c4763464fa20a01940e881cf03aa074c7598eb51d9e3b0c8618ebb21b60a1c365808d0372036438e883f0f4213e43278ec70bca46c2882c47121be3b3c0ef9306a1bf11bc232846b1d8e3b2c76483ed0e1d430e0b58eb700ce430c86dc0eb01da082c75f50c383a63b0c14381d51d9e1b2c23881cf1d6a02340dc80d70e321c743ce87a10c9e179412293f9058e0c9c75e50a1801e3af41dd85e527f1409e163823e9def03b438b4eef8c7e0db23d5c483078d1bf60ee8160841719d476540378756118414580ed07a6082c4cc8037007a00fc75c8ec504023bda105c06b0dfa4c9c3d583b70bca4fe412082451d7a082c17782f50d263b0c7c781cd038a3b3c2a88eb49333) (ReplayFast.packedGroup 6 0xbcc3aa80bb032a3afc1458ebb05123af40fc8323008e3b1a191c0bb032a3afc1458ebb00d202fc0908eb5011a09cc179860726d6268476580db006250ca179c1211d6a02ec0ca8ebf051a3b0c1448ebd06220a2c75d81f9017e036c139810b00624c743978259033a18a4315823d8a8210cc76441958176036c09281230062065475d823d1d8e183c1e3423d8216048475a80bb032a3aec14b8ec305223af418880bf0dd60234139823d1b920194237871925ea06742a0879d053e0bcc1918e010d8a1b2c765834d248a3b3a179c2e30b3508f605d80c723a10656018819508ca11bc76583ab1d8d065603486eb017e02ec0908eb5011a0494091827300621c6c3bc92e3032a3b0c11e8dc902ba3b4c75b423d817e048475a808d04e602ec06d8031017a08f476385eb106e49ca11ec3c7077e17941e49390832b036c1498ebd03f2011c11e40bf8176036c06381211d6a049409182730062008c01480b9038e06ec0e28ecf1d6e3b0c7ec815d1dce0a5c7688dc91d7e3aec0ca8ec70e8e3d941e483cf1f7a3b2c76294f50892157427b40bb824a048c01880bf017608f676381958bea0f1a05dc1951da200a401180bd017e037406f80bb1d86181475d81211d6a09cc2f5846f047a3adc0dd8578847b037c0ae92f11eea1d1c6e441958052008c05e80bf01ba037c05d8ec30c0a3aec03481211d6a0234092812304e600c417986e70c521d8c7648603047a1ddc3498637066e3af416381f9247e1d54994931d0f7e4c5412c8195082d08f605e80bb047a3b0a301c0bd0246049405d8ec30dce1d8c76485e50c06182c76347638c6a08f434946e785e602fc05d8ec3024a048c2fc95108c1700a401180bd017e037406f80bb1d86181475d81211d6a09cc233857903763adc0ae92f11eea1b9c6e44579811a49cc16393848abf0b1c19b42f38052008c05e80bf01ba037c05d8ec30c0a3aec03481211d6a0494091827300621b3c36986931d9e071c1798ec927b21dc49488762882f18a42e38e4a85e718d4583423d8d9e0bcc19b40bf8c0a3aec17f85791d7a048475a8125017e3b1c240847b09063b3c2af8ec91da2071c2a1862b047a2d4a05fc0bf1d96181475d82ff0af23af422e80bb1d8601a40908eb5011a09cc05e84171da2121423f8ecf1d92071c2a187190e362014971923f058e0cdc362938e882f07e422e81211d6a09cc00e80470bd61d741dc87b5038e105c767835708fa3b2205fc2ff0af23af422e80c901763b0c3028ebb02423ad4139802908ea02fc23b8ec71da23b3c2f581c707710bfe4d08ecb05fe430c6e442ff93423b2c0ae8eb701de0bfc75f457988ba181475d81211d6a09cc2bc81c703763b3c75b8485090211dc0ae8ed11d8e3b2c6e485eb1eea1b9a2bcc45d0c0a3aec03481211d6a0234139871b0e3a201c3e381e91da215e423d8ec70bd6182c314864a8c1700bc12e441788ba03241db8831082d15e60908eb5011a09cc22e86051d7601a438e87c703d200bc11e825c882f37241e48080847b3b24768845d011a09cc034871d0f8e1c6c4038629225a08f42a18ecf09023b1c2f5864a847b1174018801d0832105c1ab8353086a3b1c76283e9073907a622e802f0906121423f8ec71d9e3b242a183570c1502ee3028ebb00d2048475a808d04e6042c01781c50176126c2bc92f5047a1174241848508fe1c747638ecf1d921f1c2a1892506ae0c440f48418847b02ec09281230bf200a401180bd01ba15e497a80bb0936048475a81c50c0a3aec0858031005e1ddc6f988291d92213c12e92631d7a150411e4829806202ec6f987ab1d8e126c0908eb5011a09cc0e286051d7601a409181250052008c05e80dd0eee1c743e385790f3a00bc1ab882904ba19b475e86c506220c8a414c069017a18a420c85411dde1a4c31b88289ddf1b342ca4df38176126c0908eb5011a09cc0e286051d7601a401881250052008c05e80dd0eee1c743e3857925ea042c0178ecf1be63b242a1892506223af412e86291c9710641ab87c29be73ad44278b078ab210ca427c0690c5218e4414cf891d791dde3bb8ecf08da1f0e3d58ec68eef02f43d58ec708c23b2c3bb84671d911dde25884b928ea19542c945798176126c0908eb5038a181475d8069011a049409182730e3215e4230845f1d8e3b2430193ac8af300c409181250176048475a81c5011a09cc3028ebb00d2126c38c8029004602f42bc8ecf0eee3b2c9d78763854e3afa2bcc46308da3b1c3018fff12fd126e0118029017a037c4d080dd08f23b2a05dc1211d6a07143028ebb04e6042c0118029005e02f4768849b01be268406e8ecb08ea11dc2398ec71d9e3b242f586cb0a8602ec41487c32102211c0f4c62904ba3af205dc9a11d9611dc76784731d92150c05d92f5100a06642bc859703d249a475b449b9da2126c0908eb5011a09cc0e286051d7601a4303871d0f8e1c6c40392e300621d8c767884f0bd63b1c9d683c307563b241f48ecb0a861d34762484f8d96181475d8273005e02f4840862904ba3af447d8837858e057a3b1c60700624fac763957b0c0a3aec2f581211d6a023413981c5058e49ca303c46f08d63b1c9d68ec8893702f424d86b502bd126e2f28ed102423ad40e286051d7601a4092812304e600bc34985c704ba3af40fc83110c0e09643158ec90772)) (q (ReplayFast.packedGroup 6 0x42c05d8eb3017e15ac39387b50e42002c75d81cb09f2019c13981e925fe3e3c85041e9808e3ad409486eb1d7e0a2c24485e5024902fe0058ebb04163afc37582c701763acc0e5802f048641ec11f400b81763acc00582d1054e3b0a005c0bf1d7e003476381e91da217ac13e80bb1d66072c27c82730216049400592fe854f02fc75f80bb1d660b347eb427d801a3b1c05d8eb302160a241468ebd1d860b44179856a83d302fc75f80bb1d66072c0068ec709f209cc085828f093608f497f81e905a23adc12cc3431d8508f6017808f01223af42f68ec883d302fc75f828f093602ec75981cb001a3b1c27c827302164bfc13e9576817f02ec759801d017e37240ae8eb7039f05bc93a8ecc817f1bac05d8eb30396003476384f904e600bc03d85eb1da202fc04780911d7a3b240cec2950bd902fe05d8eb304e6072c0b88ec1001a3b1c27c810b25fe05ac1688f5f1d6d01ee82b93550775011e0068ec701763acc0338273011a070c03d8ebb039e3afc0ce86eb0bca011c76784f908da1c743da92fb0775011e0238ed1001a3b1c1d280471da207a476186d3039e3afc05f80bd0abe023403d8ebb01763acc0e181cf1d7e1bac0ce85e504e649ca104d32f1b9107a60e78ebf00f63aec05d8eb305a207a20e7c0471da202ec7598023005202f4147849b04b2011c76880bb1d66070c046800d1d8e019c139845d08fe121423c871d1d923b3c76587b506ae13e43db83b4833b02ec759819d00f63aec1688ec3059a0ce4760419d9d7e02fc0068ec701763acc0118029017a07a476181cf08ba118442d819d01b9073e75f81e91d861bac0238ed100f63aec05d8eb3038602340c7800d1d8e019c139810b004600a405e871b25fe4b8c27c84f51d9e3b342428fd90da625ec7c68ed506aa3b2c0848ebd039e23ea0f4c0bf0dd6011c768807b1d7602ec75981c3011a0034763806704e6008c014802f017a08249b5871b107e0a9c3df879f09f23af476781e904ba037431486391d920d5c20c854129921b141924209801a3b1c05d8eb3004600a405e845d08c203740fccecb02020676978823c817f1bac0238ed100f63aec05d8eb303860034763810b006202f406d829b052a3b0c75e82d1062202fc153819d08da119c2a08ecf1d9210cc3338594808f01ec75d80bb1d66070c0068ec704e617ac237804703f23afc375820905a20ee476141f9808e036c0068ec700f63aec2f580bb1d66070c08580bd05120a3475e8ec303f240c418882d105be13d441e82091d9e3b343aa89a10e5e3b2c7b0819c808f0034763807b1d7617ac05d8eb3008e1bac09282dd1d7d011e0068ec708de01ec75d85eb01763acc0e1808d00ce09cc38d871d25c61ed41048047002a05541dd42dd859a3b0413ec2d1200108260068ec708de02ec75981c304e6023403d8ebb0bd649ca092c00d1d8e02ec759810b004600a405e80df13420374765847708e63b3c3d88ec880f700bc03d81250dd60ea475f412580f60824017827d05220a5c75e8ec3024a0a9a13ec07b04f908260068ec701763acc0118029017a117423784611da23b2c14c933501ba040411e407b805e01ec14b823f05ba082211cc6d32991082676080bb1d6605c4abb820880f70bfc05d8eb30bca3b0c2fe8ed10bee01ec033800d1d8e11bc0e18273011a1c6c3cf8239005e0a9c12d8ebc854f02ec759808d038609cc03389188473070c1488f2b1d7a3b2c833832680f700347638ed108de02ec75981c3011a019c139810b006200bc05e82c704163afc375823f028a4dac38d80db1d7a1cbc4038311033a150431f84331d9218ac492865120163b3a006c23901763acc1d58ebb05a20b347618ec1001a06f41a08eb6801b02ec759823907563aec1668ec105a23b0c3a08273064601ec2f280bb1d6608e41688ec30dd63d8c153800d1f861dd21dcc28d05263afc75e86eb07710eae300807a864702ec759801d0756372419192ca875708e416380bb1d6600bc983817102d6437c7608eb71da218343d68eba820f02ec7598023005202f483081071d864e341688eba80f700c41d583c100f60fdc6e4407b80620eac03d83c0875708e416380bb1d66007401780db0192091c75d82d1059a3b0c76083c701020d0411e423981763acc139810b00620eac22e848108f611d47678ec91d96072c04889a125fe13cc766823907e60f0a11cc3ab09023b3c05d8eb308ba072c23a8ecb1342042c139847b1d92024497f84f31d9a019c38d92e3019200742f283bd010237240b88ec10c021b0475d853b11f608e42648ebd1d72392427643f582e205ac76083471d6d0eae01883f5077d05360ae814c80f702ec1d54005800a01ea11ac901000b001411a43f581760f1e75983231b920eae1f99306864705741fa905e85e71c8c47d425981ba3f3c802423d936a3722105c28b005e409a0cad2ff024b0b1c12140bf8e661e7c78540bb8062065476881250f8602ec0ca8ed105323aec05f82951d7a48fc163859a817f02ec0ca8ed105323aec03481211d6a0a6c76182951d7a0c440fc828f1d7e1bac05f80db011a09cc08580310eaa4ca498e872f262a09640ce84670c5208f2092c1951da2049409185f8832b02fc05d81211d6a0234092812304e6065475f828b05e60c8c10585f51d8d082e75d806908de4dac4d0820a8647) (q (ReplayFast.packedGroup 6 0x14746b2416782ce3dc4836817d1c2d059e0b38df902e23f920b3c16702ca3a0211dc1db292d08d6aa98129046a3d9c0bf8e0c846b05cc0b48dee84433c94110903d02e2391a110c18302da386a105d2690b250826344869105f507ee8d085bd102107e67578eb10d963a420face9907b23a820f4c411218e22220ebd12d06ca18f20e7c31f1c710736159821d1bfa09446ff81ad0585065609e89f309b9061e128888c8303142488d41758a2e1af20aec1e10b25055e212864282a302c406380fb250209720a6c68f0d0e0be2094c1fb02ea06240c0412588c607343de410785364dea05ec11b2581003e07893e4800b0014759800f07ea372205dc03f07b23dda05cc5fb267d012e0fa803d1eee08843a8870280230834120400f80223b440078ec7006f0fdc37b80212595003e01b8ebf1ef24cb476589a102ba3adc0028eb3037a019c230816f1d9a1024a9b8ec5079622fc98a87af001e011c1b68eba802300dc75f815d1d6e0014759804b20824cb40088eca80970fdc02580910171012e1fb932d1d96119401b8ebf000a3acc0258ecf029a075c766404ba65a3b2c4d08465000a3acc03380371d7e3de40ae8eb7037a0fdc2cf9389009602e63878ec880974cb47659537263100de0ae8eb71fa203fc0258ed1006e0212025d32d1d96057475b80bd0e2602e47638f7d1d9100de3b08ec5265a3b2c0ae8eb707ee3b1c0258f7d1d9e00dc76440b988fe0a3c7e7407b80a24b2a023c46107964e0a008cec704f6057475b84611342004475d834f0bd63ae44ca875d26521e843ba864b1da60a843148ec3045e3af2008c40918ca1dd43d7800f88c202144c192cb018e3b1400f83cb06a209042f283b6801b17042f1400b86be3ab2002c3ef006202ec759800d1d8e011c75a81270252001422e846f08da119c2308ed11d9e3b247658553086610ac31a86930d9a49142c88eb7094e193c804400581763acc0118029017a002c76780b900223b4424280dd03f2001403d8eb6800b02e40088ed1047a002c767800f000a049475d800d1d8e02ec759806704e6008c014815d17f63dd46e48ebf26fe041c3d987b525c61c140a88234820f00347638f7500223b440058ecf02ba372405d8eb304e6019c00280b9001e08f49bf86ef0b3a3b2203dc0bb1d6600740b581cf1b91004605d8eb3003a01ec75f80111d6e05ac93b8dc8802302e40058ecf00f63afc00280bb1d66049475d800f04e6003476385eb0022096203dc00d1d8e049475d85eb00163b3c05c800f000a02ec7598273004600a403d81bd1d6e057441d8dc91eca3b2a05cc005024a3aec0068ec701763acc1398195017207a476885eb00223b0c14682931d7e3af4819900f1d961d743da93e71eba3b242c78ec48173036c00281251d76002c767800d1d8e02ec759810b017226843758ecb1d7e041c147828902ae3b4475e87250bd6061a0f4c005024a3aec05d8eb304e6042c14d82951d863af40e482d12739065600281251d76002c76780471d6a02ec75982730216154c7648091032a07a4768829b1d8607249c341e9832a011c75a800b1d9e154c7648541000a049475d800d1d8e02ec75982730bd600449ca8ec30c560a4c75e419581b600140058ecf01763acc08580b913421bac7658ebf020e0a3c14481571da23af438f87bf03d100160928ebb00163b3c0068ec701763acc05e84f51d9a00144d086eb001e3b2c75f80db0b4e041c14782890b1a3b4475e85eb11f63e7c0f44005801a3b1c05d8eb309ea3b340928ebb00163b3c0118029000a06f40e48eb71d86057405f8dc91da2065441d8ecb1eca0d0c75f419581b60cbc76a400581763acc0aa80051d86003476380bb1d6613d476681251d76002c7678273004600a405e819504163b4411e8f8d017e3f6411d8ecb0ce20db40844005801a3b1c05d8eb309ea3b340928ebb00ce09cc168819504163b4411e9315264e4ca411d83b110b200141048eb8847709cc09292731d75082e0ca81251d76003476382730bd649cc0068ec7024a3aec2f5864700163b3c0238eb50062008c01480bd011e024446f8ebd1d9211f42a9843301ba532431d9096832b049475d800b1d9e011c75a800d1d8e00c405e80db032a023c0488ebd1d920a542a984331da2165431d85eb212e237a0cac1251d7602ec759806704e64c5499481951da20a5491f8ebc832b003476382730bd608ea092c19501763acc092828b1d7e1bac14b8ec3039241ea0cac00b1d9e04941488ebd05323b44047827305163afc37580bb1d66019c14b8ec303921c743e381e90e361e7c06d810b005e02f40ca81c90b2a1b140aa832483d3011c75a800d1d8e15042a988471d9104960238eb5025200c400e8023005200bc11f82410bee542205fc4850da63b52007c023005202f406f89a101ba11dc765400b805e002c75d80bf052e409c0058ebb017e0a5c05d8eb30396003476384f9008e3ad4094812704e6042c017856b0e4e1ed409292ff011e02440078ebd1d920eec2f286e9048e18ec1788692824b00bc09240bf80163aec0178ec3017e07a43758ebf0516049609285e5048107a676181e9001a3b1c08580bb1d6602fc2b587270f6a1c840058ebb039613e40238eb5024e019c139802f25fe3e3c0078ebd07760a442f2823d048e3b4417d86b30d9626fa0f4c00d1d8e) (ReplayFast.packedGroup 6 0x25e44f5897500e601b434086210966278420583711de6205439d87e700e601b4259840b06e2452c0f188a1128e268c0688387120a04b498d898a928f142c93e468192f225d43408947134624a64ac89f91251251e4f5807100de008c00c897d128e0cb43598301027e1a44274497d914215fc4e584c30ac21a94259807300da102c1c689e10b72224c4ac468192ea218c4a384b3114201bc01180191b9a268c0a081350d0125e630d897490ff25e44be8e1b10fd27b60898541033125de28b89bc81ab25dc30d89ec81a3035406891670b2a3732758d18305813abe29680629327148c28b89929d5b3bfc73d4e3d9d5a4522356c6ad0d85384677f8e1102da38f2756c5eb22a53aae25986769d33063c7804e97825a13ba74ac80d102e1e343b787850399380e2618e029d2711fc36a4e8f8d321a7457a4e878c7a190c14a81149cd7103491a4e59856a0acc5fa4e4baaf64e147e04e398d1a139a70dc13512ad385e15e82d69c1b52f45e685091781382621c882e9c031b8458a4db38dba36ca4c8ce2715b1258e4b18990835306a40d681ab1f4106a600281a91e19258e4b181af03523ba2542d45f150a31126fcc4651c0137ce6f98f4101e63cd26f9c0e501ce470a040c0c10101098e1318f12866f1b5419b42819be6473c140919a9be709d413d91b49bc3153c23e95169bbf023c04690c48f3b1a6c3ce4dc988be10e424993570155357e047808b01223cba695c6dd16c11e6691c84ec864f071419383110f321cbc0cd436d899a132c01a409f813e0db4770843d211d32c623284989933047c9704c8b8b6a07542d74c6589c6497a630d14b0966536a23cc6d90b6211e42d74c53a5c2368c2f14c35897219da618c2e50d252fee1d8822c97d72fac0dd81c320552fae7d3901696a711fcab74b21811a4bf2583c03d11ed246e1e9891a950b314c2b88c3a94ff15942b18d1e93e74adc35e49b5a6e20c024d0d4af15c5265618289f892f72afc3708ac6924b24942858523192d249664085171915246623290389223374400249018afa156a47ec08f04ea4c5247dd4570a2234ca466c21d2039230e1bc916d257522fea2b8d1d0a4e362a453c45706b21142430d40f1c81126e261819309350f7e5d9858c83ff141c93f81ff07bd21762dc886090b71acc2bf86d890b30e943084851899204fa427cde10d1a4512423d0b3255920fe3318f4a9023039c408483d88ea4af241bce8f150a04cc61b460b832655a4949860a853b267c14e45498326130418ac549062920c65f58a43027a3182414cc1114b604f466a48118872204240cc133026a3012408c45f2509201e4f992ac900b38243e3c135026630d23e1c68f05f91ede73c9297033d1ed602695370f67182422d47b1850609fc8b147ad96ea1b7c5af42c3a1660b0a3d4c1d91cf11e861b981948f3f048c37e479d8d3a1a5c64c47778d461aa465a47639b0636aa23cc10508f11d760788eaa8843108472c475588ca24423a3c0d70e8d119e233885c8ea3118491b474380721d0a3a0c6b90e8104361e5810c85730ae4a834747865e52220b4c1692a391d0634b88cc8e6717b47d9438b815e0e2a394c35f21b515a66898d2b0ad2348211dc55304751c9e02d92b08e4b04fc0a1805d232d1c8e23484370b3e1d34a6588508e43076492c43dd852a18e485d41f583ea3a641ea83d1079a3a5a0fac1f507ba0f6c1eb8e9e87bb48541ee8e9283eb07d490b471f9e9e47b216fc6870d1e0b7a14bc297048918de2dc85090c6d1c6ea5192308e330c6c95547138b0e4fca31bc63724f90eee1d883ba8dd7063c2ae420b83aa082a374c2b525551b9e29784e88d0305542858f728cff147c9a3447988f2041a335c61f073119a602c93de8ccf129425c95570cde1b6a328c3490ced192e197866a8c7707bc2da4637a82a1f920fac1f5244d183e2bf91d28c1b04f426e460b827a06c2303c399073e016422b46058baa511c2af4603a22641cc0b58e86824f049c1f8460181ba161c2fdc0830ab517e629c84b30a7517de2918d668bdb14ac28b85231a050ede27283b68b9f16b43a9459d80ba39aa1d5c3ab1dae3b622cdd02125c1164615d91368af305540c5456b80ba1394658455f85660b0a17ec2fb05fa0a5c008451da1f241240b58e5e89ef0a5c123449b8822230c316448f856a20d222ec04506f61ea40544419a822175220bc21d101e1df434085d487eb05ac0b78dde87df503c2e7928d11f90f1e2dc86a50d09055e26284250eca13b20a8c5c102ae0034247820300ae05421dec6b10b0619a436a43bb8d4a1fac40c867e87733a5c21c8e9486db027c83f435586aa0db459343b780ba429c1cf43ab81363b5c81f8269209d0ea604d826522710e9689b83be86db2c841aa8373162d0d96134826522750d564538b20869f29fc09a813318610d0607b80b4864b19544ee432388e610aa18fc46925dd0bfe7ab86ee85f318bca0b831285e701548bf42f18236501a0c5c133060a062c394901485bf44dc1e142dd9b0636f2168c03304b6098414a8490854f10948e642a1808a038c0d592d903310a6ea4d85d48523162c147c1e103210a2632a86d684af196412b427d84920c4a139c23d14f204cc615423d826a04ec51a4117822e08f429185291abd096604c847d26b108fe033806b1ed908f608b8d8b022e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9cc0c08d091a1e256400989690afe221c43189151a1631b425c84a50b720ad4aab85a1125a1b6c3448d0d0c8e3c040c7941917510606333825315f6141445f818119fe34748e38d4283031b8467b94ab1a2a34c431b84bf03021a6c2dd89470fbe0ad43784667802609cc2bf90b10cce2452129c39904e61954a008253125a141429a88bf12ee25f43708cff0d022ed44bc8a6a92fb33dca558a63175e25e60528f5092ef261405a80f90ced25d63878610925b004ca00857f278e245425c955684a7004c06d80c901b2094a48ac57f0a7616ba462c0130d5615fc7e088cf06621684a31808312010e862bf853b23b509ce5878afb04e60e844628013064a0c34196886313ba1cac330866f0ce20d34a7288b6918b2b9c567899516211246260813b05870b0c9a743a1961e1ccc24888c5125a0e842488b1712521b845d784191831230e2db8249059d21163708c72892324b42488d231a522eb45308c17043a04f42af87830fce255c6894491925a12441d0cd3b176a307c1d0821d108912462608273125a2c5c4ba88c312ee52cc18385b70b72201c09e891514ce195424886b1077a0efcaa848c3895a0c9443188c314d2106c50d8251013652724bbcb8d083229124bac4ad145a4a9c0f195149187064c256832510c6106c04d88c292d70c1c4f949479a5e37ac639492d998232f45cc8a531802106610e813d08324ab2494c6e114c524565348a2d29a22912482c6e11a4123d625691db0b6a106c07b93df114e23260109262918723d409a91ac908f171caa84845908e157a40ec13b060a201a20cc7e50fd2204c3c284188627092431f427d8e1e5542139c27d108a09cc67e8cb719e233e42dd88c9174d09ce587827d108a20744828d270b760c4c959850304e6230a189c313120a0de463886191a4a25ac4944905922a2c6a40ecd23198234e42608411120a15848d485bd103a374c5868c74920b221c4318d3718ea20762de881c908b1aac32a828923a608ae11582930422234463f481d856a1a9c40e91d7104a51e2189ccbd122a3312115d1cd04560b3a13ec84519ea33fc65b8cf119f21304496827d0cb6221c0c888dd13ba158418d8cfd18d616ec34e91d70b7620743c88313120909f649684c119f233fc67d85b90d3209f467e86f1120a210432389dd128e31aa189c62b0625251e67985090d7a0c1c609492d8566304a482c81d104a527c1288ba684fb33fc67d869919f216e4260832518d60ad440e879104fa15844498a5c84fb0c9463582b50caa4f1c36a831b0d0e09f416748dd8322196c35885c7125a1fca422c8dd108a189c358865b110e06444ee832f128e24146938d051a52530c63885bb056a1a74710896b897e344a482c8870ac2196c4ee89051a1a343c63684110b760ad434e91d70986340a4afc2b50d3a2072482c6b1120a2c6a4a3c5c70fe62ecc9218947085525663708d06925316e415a86a71c4121166918d091a7613044a58d390822256469b865b110e2774494856118ea151c3fd88450d3a257a4acc4c11a7616f434c89590c8e27744948c75091e210c4afc3090d7925662088dd30c5a15844128863103a0ad463a494b8caa0c9431386b10b8e221c3f9819112de490c197894780664d4a4a0c41108a924b692188d105d124a669d85091a2d23766608cb9197a331c1bc84c112523314208892d1986221c46e8561254124b61bc8637197524a665c84c111ba1d2c3ef929f197618dc661888729761fca48ac37908221beca458454920b10441bc86fb28e2115247dc02f2925237665c85091975235e0c980a50369234634495171bc24982464cc1314ba087409e8604918b34843708d28917f34ec3708d2c917b1b8465f4899827a314c002488f872e23cc276487f816e051c43dc05509d921be05b814700ae0032303c60725010b8621282e10ab51a0668794c71a751806516821d14c9173634983b9802617321d0ce0b1a1d0dee2bf86d484a7109c300422b8b9625ba0a0c8fb117d035621291290ab613340cf40d18afe16c2061c04304ce07dc053935104a502ce1858ada80e740940ad407187723762037c3cf231101b61a8837a80c70acc80e4027a1d645442cf914c804b14cc9594019879e4482009c013138a01bc009830300e20bdc19e90511281004e00980d100c600644b5869b122a145c0128013128a252a012c13310f5008e0aa82b12881006606880630dc2234425980d500323754aaa899311921a6c31086bd10861f843fc8023118a264c93e92ad06e200944c98899223621fa012c80323d210342b0923280471f844cb8e1b111d006600c88c901a2145c031401981a2018c37080d50d02234400c84b30026030c039806d0c42009c20593cf10c60e84059802300320504009806d004a21bc115830f1fd200147d78fdf1fca37bc21e88a188c62c1a1d0c019018602c422d40278c4223440118019028212cc039806d004e00941fe83a1086a21bc1158dfb200640347db8461160d1a0606880630dc2234430d84b300e601b4296862108160dc446480d100c61a6c35e8843101e235c77988dc81ab034403186e111a212cc36e801300e601b44de869b12ee1a042968621081603544f383710d7a48f4779468181a2018c36e89bd1352257c4fc892c81a3189445e406392ea018c75789a3125226e2031c0631372) (ReplayFast.packedGroup 6 0x78406e44a1894218ec06e489390c612144ee4861974e4d0a422d3b727150be618d82f8858712fc09e82c2907f24b43494821a0264f523b5c1e325111bae36e93628b4b06041efc6dd163d06c60d880ad03690e4e2b485650ae23452127c9751e9506060c0824f0d561bac1ef8325061a4acc196886313ba1cac0c885a50cc219c4337834d03aa496c46284c50f6e15743b3842108b60e4c496801125b51d9e430947487bf060412783df0dd714bc9268339068e546c3fb468584a232e21efcb1507be280a2ecc289065e0cc432a827d08870cec4c543df95ce2b3c2bc8b1084e34fd4130424f849e34ec0c08cc707be34cc5da8a6b183e268c13884431a860f1e2dd83c6888729ac663832504a631ec69481931a3a158c261868506360c5213ec2ad255109c666382b314d62ed467f80a50bb2350c32a86eb1a52131413e8d3f0b724f8c3b587cb1bfe09c4124829f239a19dc20684428dd70c9463d8cc70a821baa2ecc2b3014a16ec128826f0bb21d9c18c8821031e064c3188d29081a5092375c8dd1a7e34742dc86a70ac6130c44945d98b761e443c9880b0eda209c2ec8dff087618c21efc24f198e34ec0c089971a3a31ec5da82b514d629b460f89a307be064469f85b90d0a34a4262857f27c64f1c3c88dfd1a851a160c88d3f0b720ad435484c311261a142b093c71a850f7e60f831b060a272a127c997049d0f1e74a85d4849f0f7c1e38a65030222f4370824e8c031034375424f975e348472c8c731832093c10e84c5060e063ca5086010aba209413e840d14ba34c21efc99707be0f1c532883f03262114370824f856a2ebc60c8307043a18041279304907f0f1c4944601975e34bc4668c1887bf22f41e3ca65161a0f1c4cb818107be180441f82b51186286c15a821d060e0afc80e877b0f1a2984358865b03220dec18d95491a4d298669e8d251bfa131474c4a1b95be306c60b48c384fa286c4618c1494370ad410e8307203a286c692427d8caa1ac42e3827d0fe5286e262857f1e024f1c0c7935e9187195460b84c50afe3c0412993c71cca25dc6098339014a0c240aa8edc907f514c5f68c71043a1c942818b9f13e518065168601148a29841598307203a15fc4438a6687bf514c5bc8a1b175a2e3418387250a0631b21e3c99714ca2c340c09453078e2eac41f88c303260f7c2618c151a360874183952a87bf064c15a83df0d0a2b7c69e89c5843a4bca461ca2d14be180453484c31cdd20fe5868a6503020f1c5d582b528a620fc0c988c30986305410e8307203a32dc98248c383260ad41ef8309056a271410e8e4d118640624e2c9c51802307241fc655145a297c30083070986393480e85b7107e299a5d5d45317da291463782b3043a130c1ef91b718ed0f1ea298b7914362eac5c682b309860c1c1ef8bb10b720f1c95185032961306e12884c50afe3c0487d818f081a0c64a0b90908d0b16ec1288684980316e47fa4b9984a23fe2586ca651732300410e8c1b197a15fc44388631986317c5868cbf8562407260dcc01197629942a084c3197e306c4cbc32d132d32fe5cc821d0caa0c9462f82b1060e393480e85b7107e330a60dccbb173232f46008cc518be130c10e8e6e94cb306c6608a651a2e1a6c4de830b18d932e620884c3032642b42a643df8326221c0c8856106364a921e3c69b056616e41e34291910e0a441ef4cb7849e346263ac5170d3631b609989448d0b3f14342422b851208ac36a457983ce14442bc42bd857a1ba2635c3ab02e6242a629c19328552ece099860497534d0c2618ba7832651ea536c18f032629b4694483f907e1ac413e4b9f86162fb2586c30b18012c1e4068821293d11e623c86d48e4b459c2bf886b0e4929b62628f0094bb094484845f38bfa17cc6fa409f85665262011c6a9060a008a038c09f00e205c4529ca5314ba10e421b8f3a94bb478421e8f3e80e301c46ee8437087a376a529cf4123ea10ec8f149eb865a01f44bc49e78b0a1b624d4c9a9159d278636c94590dad272e66389a32609271660f8517182926f669d85171a2d26e628b8cf2878f0f1c710878506e23a5c9a149a9843a2ad24d1c9a3183d2166346869110b1268e10e8bb4932b0ab44ca49978322189a4cac63712ae53124c9c1ef01b91e6607c80b48027004c3cc436d80260db223cc01308f11c9e00987268e43004c39042598026096212bc01304ad1ffe00987fe820f004c083498b80262e7a2d0c0130b4125f60098a6c92f3004caab49698026558a4acc0132acd255e00990e0928f004c79944af802612ba496c01329f519160098644922b004c9ae48c58026412a45fc013212520ee009883a9073004c7ec463780264a4206ec01301b9128600984a0806b004c01a460f802648e21d0cff31ff613e47b542739046206a0c0cb0f162e060413983a10c322c543078b11163216e425f8a0315ce2b3c951813d0fbe46ea307c53725650e86858860f0caa1aac389857f118a1b6444381cd03b2067c26687b6839b15fc78094e10ab506061398181039a343c1d08958839b09cc0c0825307422bec31b88391a3a34cc6a18a6b183e04f48dd87e50fbe1fa43b6878d0f0a07345da48398dc234546988c19097e1a6c2dd82b31c2a20e4333c7e712ad18de1398181074222fa129c655084a0a9c80d82110d0e0a4c144418195f6)) (q (ReplayFast.packedGroup 6 0xec4687490994ba55e471d46819aee1a02452cbdf1b7d103e35982fb26e21b6204bc9ef114a2574484898f012e273a190c40f0642001227bca7d1e51091e12384f7193d394e88885b29ca3490411786d69c9b074c36c4641818a067a2e5c63f0c82172c2154e41834607648d84e23a202015498580b108a2032484e4999807a2662710c2b5253938764888faa9c3715ec31e4cd78036335a70ac9e712ad37a605880f909f5363e12b863e99af00b404c80c12a9e229c254839e937b1ae429589bc88b3335c22c4d838d361a646c743b9a86a0ee22f8c5b90be1335e9858450975b0de4711451b975a142428d8cd6845719541154d7d8b72123a6b9c52309823fd227dd4fd18690ee61dc84b6803337a427d83d9003133a62548cd08547170410982a292e712142ca45c787560594485424f8b8e093a41ed085211a0f3c70e4033a3263854019897287b720f41e243cd87b60f346c143dba40e3a241ea920a879b0f6c1e68e8a97bf33a41288bde961b48845864a5da85a462c52e8e409a2f35ec6bc86491af933ae6758cee99a735ec68b8cd285a3172c1688d7292e7172c4a3406f8e3e25cc0374d779c3635dc1b983771aa5386e1ba83771a9138561e0897f2326036c1084947aa0218f20ebc9472a02075a6c1ce91079e483a6b9c4230c851d8e6b9855885bb360c16e87630ac6367a709cc1b0f59382e2f086269bfb0f3c8af4bd98dc22f6268dcd1b16e137de41c86769bbb19b433b4dd9845a387c1e7840f000a37640d58f849bb711b42318e9e9bb33e6c1e78f9c92eb05940b589749ba314ac2934dcfa12a4bac70c43f59dca0fd4787442f885e51fc9f94dcba4ba1b6a6e0c1ef0211120624085b29b67194c4234d618b8a178a69ec6dd16d1348e6918d609a5b34f472f4973859a41f4696897299fb17849e5497392e6384a44ac89523f233f20c4c6df163d05060c481409adf1b7c5974d679a5e0d32692c52b1a490626a2b852682e706248bc8173209106260c4817120991c5e77b871701c23d02151c00d128e0a8a6b0d1ef216e3a0a69ed17307a645da69dc63f0c8202641dc46e98d7a50343744d3995921b7c55f4d3783de255a69acb5b0dbe2dba699c6e1157d34c68a483d322990b2636e8b1c826334c4164813120dd0b2616682c920ed34c68e091808ad353746cd8d7b0a0e350a037c06f0ad117fe2ff83a49a5f031c06b81f09a031b746804bdb978e2f6ca718bb894ff394c72b83cb1ca115a66978e6687270e4c2b48a7f1a690b2e165940a9a5f39841e58e6280df01bc1ec83d3230d01be037918c9a5b0f641e790869a4f372c0b68dce9a4b14545a448b588ee16c238fc71f116a41c474045278a4e14546c54d239a463a041e88e7c9a470f5484f4d2189f247ca68fd12b267e474a68ed3852af61b6268dcb2d08222d5268acd1523c934665758155166121e609a837722da21e268bc251178d22d645a83cb1cf5345674183cf23dd07fe1b981fe929f145c4a74d1384660e448cf910100ae02c406480fb08664a0a630c4ef0966261c6308c8b257d07364f386b30afe0dec2fd847f085a0734688c031033d21ce407882310e651f4a6a4d0b898a342c1b0855c99eb459c67a9154993f0a6436b46f18b7a327a2e9c5bb0ba651443784d0d87224552685c4c526ee1e9267dc38719f525061bc89409a131a6435e4d07857e19f435e49b39366390c33b4d0582660b12681c2b1294d33ee253944b08a23dbc6e64c4d8dc23132658c0f319611dde34d8776999f03c466741eb81e207aa67ccdb31b8133de182944498cb07640d1436386c631923cfc2eb0f3d0e06263838083f719240fd491984f62462086c0e702190ea614f83a881df03bc7cc400f8382003a145c28b0911333e2308f3683d707040f54a678a46145c66748598d12216250dca1b085a03640a48a6694bb036452e4cf5870e14f2679ccf31a3e14246884cf38a26147c6b34cf18a0616d408b4c918a5248ea640c2b51bed2ef69eb93dd099213a21bfc52d232e46942628bbd18f60dfc216450f8a1e3244642450f8a36143c6404c938d361a746494cd1870e116a1c7c38f00b613ba654c69d0d3232a2648c509192133162de94189987284456280a5165533066b786671b0d32f61858309159530060f68c009403016c01a4187830e280265dc51719ad32de3708a4c97330ad45cc4aa78dba2a9a653c13d25d931ee50d916698ef03ec8c74c7382860012638c2b30585307636e86e1194d306e36e8b618dc22d82333d569027a199c3c14baf8d361a6461f47ab8f564fac36a49b58d6626d443143338666198449f41dd8d0e1a3c34682fd0232056c06b81dd175d305e34c8be298270d242d94c018b0216ca5e5d3f929e618fa5d8cac917962afa5d7c5c5048205325d6cccf0a1e33425d5c5631b712e9e258849f01b92e7e2de8dd2971b4a34a7449e78d660cd44f34b798a2e148c6b04b0d932e229a536c5bb1e0529a63708db8841308240084a678f4a11f450d4a6587de092a108c2110c812986a138d3094bb4554ac387a4943713143b249cb8dc226424d1cabd15ad265e062948e896f131434944a3894612dc06e4975800a37447c949498996133421683f10ab524a628b852b197523764a484e8919b14ac68f48c38a46145c61445f78a2e17da422c4c5108922f623a83a48c77) (q (ReplayFast.packedGroup 6 0xb9435c81870bc617141308035003a02dc29d843f0666218c4f38ab4806b21b417281870256178c34785c5006a0ccc1968241136900d60a185e30b86171474f84fb010a0184454803490db0b940c3812b0bc6171413081cd1d3e10fa172d46d0256061c35c814705ca0ccc4ee89e704ba14eca9b88ad1a6e354a172c14728da04ac35c826105c910fe35c82e58a763c6496742a383be1e92079c0f3261904ae0c3812b064a306a095c00d030e04ac172838d0a060dc41518303068e16d419284871d32459c63d812d081a10fc17347cb8a56145c52f443f887e1b743e5877f125214ac9a18c2085cf14ac4dc42e58256075e35c8e8a8257075c006818705460c0c09542a390de0e342e08e3105ca3a64a9d82a30ce2386c60942a392720a8c0f6899285cb0b943388675182618f4600847d12b10b9649c82a303da1b8c0f782570ced0a8e498834d0652037425c9537021104ae0c38325001a0d1c30987410d7a210c3fc812b1d3216cc2b086dd16ae2854585956b169504ae0c385c103ae00341cb8e31070a24b4309838d2a6e0d1c19c834510de0b1c26284b705ca0b9c151802f128e1034056856b0256154c4a285b2815b0fd488b80ad21fa43d443691068547061c2e081d7001a0e5c7188385125a12dc17284c50c260d14437813f1c760a8c20686390cee251624387410d7a210c3e483710dba25145648a15014a2cba4a2c005088229d40998c2683af2514181818710de17040068e310c2618846cc8bcb24f6251c6a481d7205a014c5178329067a1d7c19582d51f220372517c34d05ee07b40ad424d87fa09324a2c945030e0c9436e8a1513922cf24a2c187064a2842306c74704bd17b65c18c811815136e1fc83fd0b5d061e65e818709b62bac310860d030e17b2306c60d0c26061c26d8c87128a2812516c6e1178118360c38ad309b71834284851f09b6188463749c9827a28b2306c9c909b6184c3068621145a04f45238373148928b633d90830d79183630688430d7a19f434c8ca7149d18363f0860d13fd272626d89c90a3e28b24e4c4db17de184c5fc86990d7a210c3f089c9145b18845f649c986e649fc5f944db89b62bc4517869d13921af442187e10c4228b41b9927f14652bc626d869d13921af442187e10c422b445678373026a13724e4c51f0a12188460a44db8d3a148c35e88430efa340a136c13d09b627220c3c621030e2cac0c39457030e34cc3098e8f0d7a210c3b48af1030e0a7c3708c1b14162c94052826d0492317c5ae82511605317e32a82d495e3061c5788b2b8e4a0c1c6bc4af18c263a3c0c386b90e4a1b8455f8b1514162bc459280a516560c3c6e88f432a0621bc92089769657140c4a2c6bd10861df467b47258dc22b620c3c621197a061c73b8613030e01f439283490cea16d474785030d7a210c3be86b9061e0d24609957b2256275c096856b202a251438f8c5e8e4b1b74571844786920cec4ca86752ac9061e309818685bf30e40c98a3285a7330c2238b2a830f061c35c830f18f2178c747812d1be21a3416f84e71d7e140c35e894510860b4c57241878d720c3c75e807d028e0e5c2ee81870e4a2ef435b824b046937062d8834d03c21652508c6dd15c51c963928ec3094a19bc25c89791b960d320c3c5dd070a051c35c830f1d7a01f46e085031d1e0f0c35e88430efa1e3c75f8ec51d660abc160813313f628544ff818714213b1676185a7094a19bc25c89790db53b0e33b8d372aca354a69bc1ed1a6d3afe5678aaf15ba27f456a8ad1014a0ec479e4dc190de1ae41878613001a54dc7188ebf1b823b043378e990dc60b5426286b718313b0633b85b519163ad60f782569b83003475f83850b8238c47598d7d0d6e3ad46e0866f0b5a306416a4dc1aa76300408a8dc11b1d3afe2e089391c621954a028c351d3225e42bf93c68943160c2504ebdaa6e3aee4408c789d73503c50d4e839cf21d8a60cd3f518fe54e41a6452598321494a32404ba29e45e48fd804b1d05306661d851318313adea6491e89d6b1a443458e870856036c06480d9022a363a759c4df29d9075ea3681d69d5f1b746794e9f816a53f44bb4e998cde163c8964d49aa7254b25e3cd49014a2f1a74bc30915f10c7636f8b58862b0c740c983149caf395c72d859f1c65238633781f4915b024c45648bb91c222ea456cf1911593a4631085048f67260c3d94e8b8c421cca6a9c6711aa5084e10986929d134d6c6ea888094fb4d2c180460f895e29f446285b48427084c3074bcd979a516a3d9c6f30f65190605b80b5003a19024bdcf1912f539be33b84b30c4d399e06294549cc73d3499685b49cc30d044c285b4956b3c644568ab715722ad445f921a9b4b014c92b94669afb1a342f184df07fa14ea6bbca13165a02945634d538cde04244ab424f8caa1ac430d824e8947195433b84a30c4d344e6a98da5082236fa583cb0728152f163548d129787015c9084bbf97862efc5e293a91af929de6bb8a77098629e265dc5291975365e2dd85bd16c5362626094d2951314a45444c858dc232126bcc6e115e135de26084bf150d344e961928a9513145c5444caf9a26325c3528cae9a271a9c3548d969a1b34346894bcd8a52145c5e64d658c4214ea64fc5171b112f7e0c9942294fb12bc22b4a5d8eca10b4a3a80d9029215624aecd651af2) (ReplayFast.packedGroup 6 0x1b6c2c185850c6e39ba034c07d0caa1dd44bb8331065e1dcc12284a3067e0d0c31b913521d63c4c8a98583094a01a4142862701c6022c8a8914d07920eba250c4a1130d111e03e80350d72230c2238d370ecd1dd63b993c70b0a265431384b328090dfe15a85b90a11073601a8ea7006a1dd4152837f13ba218c0e68deb0c8e15843e48b2716ca28345a18b4f1b2e126a3e4cce71996339466c8cdf0f8716f4781437f854a01f41bf83bd8c960ef40c888870cb60cc445f895886ff00d43ba87c315822c145938b65141a0acc12887c9168632e41bf8b4e8f93283459b866716851f0e01a8775170a308c51c8adf17ee303412882b50f8630f465c837f188d1f0e01a8775181a2fdc15a8adf18aa16f46548c2f187a142628484bf1fe91dd615280350d72500432a8773088f111c7374773849e1d2e38a875a86ff13141bf8eb91212010a35dc529193d13c628b8cda854b13c435d86dd142252bc1528bbb082e210c3a588170f0a0afc33e86bd0a2e353a3a5d40b237a35646ab85138d6a186c2e142a58dba2d8435d86dd0e962844a578513082e210c15288170f0a4cec162813314b50a96a0591bd0bb617541b883750cf21af428184e7232e1a2463082a50b863502289d4af144e144c40b87851a09144e8de85db0a262f8a3b3cdd50c4d1d2e571874b1a9629d43a7c52313911d2ea57874b0f02204c2ed837916791d2e41b82c48dd71ae431346bb806a34f234bc147130a0d046f880b522aa01822e1c7f30e1e36ca2c9c3491d8113c627880350dba2b245b48af915c61a7420b88430d7a186c11e45138c360dd45db44e38d721b8460e916509c636e2278c0350dba2da45b78af915c6138ea578cbe896f29040528c26891327ec5578fcd15610f6e8cb8c6085770aec47f43d5843a2b0a1ddc0e71b910e9e0b2903485ff22d42da42e787623d52152c6dd05490b968698a60854b36742898d44847b145c46641f789ba1d2c11e41dd91a218f20c3c68d0f8500ee0179468806b188401d9457006900ee0c380350076279c43189dd066604ae281896d1a6e03ae45f85b4807700d401d852b0dd502b663d9167232e0d8450d403b807600d428182a4807700d4a2b80350256140ca6f8e610076035c06281ed04be02142d881df18d500ee3098035030e04ac0fb850329be1f2c17380a51cc202b427d8c7b010a0f6c1d381dd05ca0dc40f183bb090e16ac4e887d10d761cf479f8f351bae3cf47a281b701d600ec1ea84f105fd0eee2d78677090a4f4a1d3c347268a42f2111c4c51d0612da0fbceaf006b184c01a818703ee088c36e9525074e1a6453443a78d721b743709165154231b46714223806a0d2401a833b030e00d4111812b068a0a943cc83a70ad60eec36e8489034619d40ed8c12891354947228a1487770d141558d0b1cca0bdc1208675005e30040cf42a586924e92111c187006a0a941118d990556178c120833b02990e9e2f191d902990a9635c82a5030e00d4a3683bb03ee14fcab682ad055654dc12083a7068607c421fc1d105ed0e9e3cc83a687770a94ab680350d7254dc29f834b030e1e640fb83a795420e9c7328110854b0a941a48034854b088c93d946d006a061c155824106760bdc33a93710b65088e1a2803483ef19c44ee40358c2600d2030d4c90b65010e75c9154806b00d409581870d72010c030832d0d66218c449834d1ca21d9c0ea822303ee1632130c2b70481088e431832d069a27740f785a9115a3852030c223008600d409581870d7202b474f826100c224c429e82d318f6020ca9882a4844754c411142e58b6a12946e042238d72061c01a80430256077411186dd05c907762f181dd18f10b9674f95351d7a535c17285ad0ad619dc920913912223afc0998a1485cb0d3411785dd1e72242c6be856b27023cc2169c5932442121433b42a59abe540c8e28f43234e47dc868920101ca09d423481c70a8623e496b4043830e00d409586b9015a010c13082a510c607dc29e8e67016a25ea152c12b0086098418186b91d3e088c29e8f1884c3097c920952e8447088c34b8c1683ef14f463d40619a5e49a43a98ddc8087061c01a85d10d72010c199832d0d6627744f383470cde16d46be848900c254dc2da856b028e22ec76140618bc613b43478a7c808700d409583030d721d0435e884306721fe40218d7d00c2178c27685c314360982030c6b9006a04ac19c80431afa0d1c18187410d7a210c3fc837100c207dc130c6dd142a2d2c5ab8b73165e2f7c58542238d7a210c3be86dd144e2e943f88b8883ef15ac3a086bd108213ec0428e9f015a342c87d8e650ac2169c33b86470dba07dc1d58975121507de5e98be307762eda056d02d2a79018618187410d7a210c3e4812b04c2097c920802f01ae036c33b819f2a7a121c2ae86dd05a62d5ca488b2e8087061c09584fb010a3a7c01a8347058e42f42da84a52a7a31ec2ca80d703be04440218e390bc5010e05684e3091100d635c8187008600d429a8d9900c20ccc19686b310c60904053d4e726e20bda030c12b1b320984a98806080871ae401a81870a7e0c0c0958d9904c2018402189dd0de6051c4c280b700421bdc0fa8e0080c304ac74f80438286174478c8a1f000a3edc7e98fdd008607dc13a80e5054a1dd43b9874f0e12088c05389c9145900d6095886d2a46)))) (q (q (ReplayFast.packedGroup 6 0x89c03140e3884a31ea044ccbd01c604ac04482de825702241de80e30112055c2dd885b1c5604ac3708c0b049e31141bf879112be130c61d424f82561b84262824f10861af428191a50a49093e3c788230bda1804848412b8dc204ac5c140898942093c34d869d01122e42127c07d05ca055c071862910b633ec12742e58942038c36e82e5172e027c63444a190b6038c0ab8a110c5233eca30807d049f18a435c85d1095a093c47a85030d7a210c43986470c4e19dc19d9482849b191c439415781c6055c12682df9a6652643708c62849b038c0ab85bb1c561a743708c2d181639642848c3a82af09340ab885b00fa038c12782df09420ac4a4c874f1571128642d84a129320874159940b10624a62250cb93171622b45c7860b0a061daa16fc2df056252644fd42df9432027c521424d81c616ec42d807d02ae0934a308acb049e0b7c5be8c05185230ac15a81930986128216fc5bb05be0ad456642df8a12301c5bf8c3905be1304250d3491901093e256865711690936a308a2b145228c451982b50a11055e07186dd02ae093412782e585625264564424d94b6027c51341578b7630dc7cb8bff18220ad42848c4281c709340ab84e309422f6420b821d01121b8442180e30d7a186c17244a190b61ae42e88c1b04a6128432a86890d0e1ac431f874704b6007c01790c10c4d138e0ab885b049a01f436e85d109c6196467d84fd0b4a1a7429586bd10861df420b90150266288a271c85b095a055c03e86dd09c6476c9448c8b03de229c23e82590c6e3b0433b84fd17ce1974158821d203a370a271c5030f3a207435e8843082e2e9463a8bd2891f12b447c4089843a02220abc85b049a2b7c0ab8fbb04a6128432a86890d0e1a5431f82490e8e096c00f802f2182149435e88430f1e1b841bfca3717ea302c7108c4482af216c03e86dd095a518432c8bff02ae210c47f415798220ad4520880f0f1e055c62581930632310c12484c30eb6123c2dc8c5882af22d40ab865306e23bcc62c424f8e9e3232126c24d0a460dfc1278bd90ba2087437080e31ae2186c03485a4849f1b742e8850f0d3a183c1278bdd0ee638344e486bd173a2efc421424f85621a7420b929b043a1b844218781203a1af440985d50b6e138c1678715049e330428d44e38d72138c30d8d748c1f1b7442d8253084a1fcc271450f8a1e2724642437f849a2b7c715869d1f761dcc3708c2d181630ec1bf8c4e8a471f2c65b82b10d3a1b8453d8a2114aa1f2410e861b24ca27ca126c60f0dba093456f934d09fa1a7480a8785109a358c35e44fd89fa32ca126c85b095a01f436e86b9049a196441b85230e9e2f246468cd51ad6416c0c9837123ba4a52291d461186e312c291943a8cb312b432c940503da0d0c4ca481d944e290452d879d043a27ca32cd1e9095a1954a0295650b0609f415580dc8c1f174435c885b0dba01f4307865915be2a045288a57152a148c40e465990b612b403e86dd0cb221b442188d10d3a23fe35e850311f316bc76085b505560ab412c88a691a3290c5248a1914960acc10e8523092121b63be8417143e405450c4659948228aca308a29146228d415a87731ae616e451d460f895a22d43078aab0caf34dcaaa460f916a194c436424d895a300445a842525021fc432b86590c1e093429d48cd8f464de245dc38707b522d62568c01287a09f433b88a7083a18da456ca1913922e3a454ce45091521b6256842508ae4a0445380f7049a189a42dc5d10ee91fc60f68eb487b714b41ed47d18c8e0b2a3e5c6e1146d1dd611380b283bb1a340ee47678ae23c0a059c0350ece02cc753476781661dd43b38deb18351dd605980350eea1d9c39286e10f96282c55f8b031d2a0c945ae47cb932246f45ad42bd989a1af4421877d0dc20af23e4ca4d1536271451042bd953233dc65040b380c61d9c01a877510c615fc4ee83250c8e02cc18582bc8eeb54c40314767997a018a374c6db069a16ac33b45f389d2237480f84e68bb330d433b84a513d5147e2888c52875f1ad42f940f181e20eba278c32d13691286a0085d88937118448d42a183760a820fdc69f03f51226688911e85170a2c18044478d720c3a1dec69d1c550a968ca86d4839b04cc43040698a3e2722031c2a5039a01a403183251bd61c94699821d0dc22c0c1599499203a36d2095c2511815018e1528069065a216c431856113ba191c0e68035064a0af4031821d157a2adc55d8a6d1589018e1998deb064a0cb442d89e710c615844ee864700c6105c42183bd013a19f415986bd0a06299c095894f09410ef61de82b3203a36545528da702662ea21deccdb09e2250a031c063013a0b2c1598b9a80c72e840318be0857b2b7c2dd82bd077a122c5688ad515ae126c56643bd960e0b2c1288c030822302215ecb7b142e2dfc5c0849b16ed01a603481cd054a0af42518d33043a5264370901d16ba1dcc5ad42bd80d21c92071cca3197e36d2034c07d054a0ef407184a3039a1ae41528035088e0c6c15e821d293201a480e8b6a857b2acc5588abb057a1222251c2b105662b92223c07d0945038e1528acd088e0644071444795961a7418d8ad50a2e1ba2071c1cd0d720a9456e85b915961a745668aaf006a01f43ba80e3088e2b7c32386bd04a242a2251c6b9054a00d40718d370ce20a16187834c81c7) (ReplayFast.packedGroup 6 0x4eb438694d708a10b861c984b305c10e4e37082e187260b8400c862116cd0e4e1c98e0107260b8458e4393872611bc259c30b15b1124635986550512317c36a912d066a31fc23e854f0b1911be3708392884f109471d439387260b845af427384e618ba1d0c7311b1d0e4e1d0839305c2109c59d851900322d9c3098b6d0d661c4c1e48b490a6a0f141d888050286400a213c3330d661c4c262811505c22b1c584801916ce317c5b882510c262db41e48b49078a14341d8853d23650e861708ae105c20e4c5638b5500322d9c3098b6d13ba0c943238b09142639c45b8439385c21eb21c1c69b0d32361a1b2c5c1203508061008bca85c318641704211884e0842170c30305c22774196867110da0d321adcb171bb22832176c2ed04810c765d3845a85db23ec00842e18c3e006418e8b6885bf0c0c4eb42a38d5e19c471788310f9109861c18395125908be1cb84df070a20fa114c4ad116d088e35a85088443026ca94420d99da2aa46cd8da90566380a0c3c78d0c8e27049ea402da52606da00cc02d04520064570417d896614b42c98dd4805b00641148a13158e04cc0168ac7043a2c2430285b90a262db2016cb71078e2c2200cc0190182006c92a80cf0196024c0168029012a1744959817d02b614cc29788cb10d2050c48f88c1077e0e7c4638dd906ee16a41d0417d80324acc43a88d5019650d438d86df11d90066181801902fa1abc361852f0c3214cc2818221041a061c2e8837106aa0ddc40188b5041226a458d840d0fa1061e1108135030e1372104c421041108865698b3915fa2ae450285b9043a2eca106c9fb140627f45038377027612fc26c8f5884130b842d382de83ef1abc30c89e706660cb4192803d8f2200f20bec303003218640be86af0d861864299850303ee26a45898acf15f60acc24841f786ee07dc0c3c7e510263bcc56e8f59158505f618186af0d8614bc299850316662b4c5878b3116720ec426186a50b722bf4159939b136e191c2b889dd167905c6331884682db4cac96493ef05f6035c0ad40f382da38cc0b8902880e32b7c10e8ac4803303cc95983030442088c31280190a6d00f6357820905ed006615583030c324acc06986af0032061c4eb94e9027e0cec00f952080334acc06985d1044e0c0c01e867113ba19d415686250c32550435782c71cca1e4415180d90656077c1e280711d3e05f41f783b709c21a4c176820d072600640c18a7e841b1e2c0c18e5a80e31d8c106403d8ce2277433a86250c324acc06995410ba200f44eb940f279a0edc22d80711d7210c201ec5d11322122c0f389dd0d5e39943c882a301b206e419581df13460f141b28ddf1c8e449488c9103226244cc01e835b08de09fc77b42238d5e34bc93483430dca0bec17b861904c1088607992b310e6189429b92b306060d3419686190c4a127411789310ba21abc1698791030e088c110449d810a1824a7f42218ba2089c18189d729d204fc02a822107562ec21b2c5d113222a142b294ae82fb162c2e8822702f90bf61cc835522860d9478a42ef82862074168c005122209a47e4420d8866229a079c3030c321abc07982ab0ce238bc32e81150f9105f64b1876b02f3282c50a8565141103ce19283030c4a21cc95985370d5e24c41a683290e9e0324106865d093a31fc079887f0b9619bc0848881130613b2079c32506061864312887312621abc9598537041a12741a6865d18fe0ca43a782d30c52174416382d10f6a2e9c08480af125a173417e8119044e05f40bc818301e6379a0bec22702fa43a48738e3310aa43920bec48b01e604cc0be8a851c8d083618186190c4a21cc1a692b30a6e1abc3ce82ef041a007c27092cb13ad21ce181861910db34bc19e843e841b08343ce443f8d5e19b4120843f0af919b601782b70cd921461818e1082db05b40c18e0480e317444c880711add20c632e8c1886430e6424583550641126e7d68de71f623ed424d8fa8903b287c0be890a8e53503c39447cb805e0adc20747c9867618fc717814c81e7264424581e71f423e540798f928f3b0904a898d668f3704cc51242e1884a44a42ad86890d22399417082fa8f2301cc946815a8f17446487f90af0f36440a3b5cfb902fa396a24ec49d04451d8ea0783808e9f037412b902d04211c6e449858d10c51a762c488628afb53aca34441d8afa10742fd449d8d1a32b473287628757242c0b883aa883f032420f849d114d13f629792b2895f0d344988329095e16cc03084fc8cdb4cc417d465d8d5e195e34686911be90a8e73282a30a35182e159860a8c230dd438d885c8c1f15f48c28900878f08741e345078a0e513a26cc4d91029182e10e91b68c0f12fc283939889b31f9c26c4601a2ae456c1e98a7e8bdb2e9c06e902f114d1696359822a8a4b35341d88d548a3713143b142298a3614942e8801b005608a4a1e80b28a3714942e8801b005608a406580c1012600a404a851b287e04fc0f8896328111496a98852306062774196889313ce18dc69b834c8a470c2c392451b86162aba278c2b7005e1acc10684f08a1f107c1084509a4a2046499544fda622229a271c10108b512860f68930877b006c016839f2a9d0dfe06b80d90cd9078632a940505121b540f08ba685cb1e2c42891aa85bf1094303425987e61842127c5872ab9055e12c8e928257)) (q (ReplayFast.packedGroup 6 0x45d41df83d9012210dc01880211cbe01fc07f80f502b643e48b58f1f209221fc13d8067037a4be2456c3c9108e45dc6969173079654dc8b8489d86c22d4c216839d22c618a42f0922f226921fe227932f2269046e0d590b902363c82439c5d1030121b69a5904890d319bc8be48558a3a05dc78b8fbe908f0404082883f818a397c87c87d18a3a05dc3e84831830a397a40ed0490fcb048487147d1a6963efa3e4d0b91cca41223dac0190112500a3d5c0312af24554215479d940a04cc569436d933a0db2025cd2300951e2e052802d826633dc0f3802c81e309d4078474f867619da394c74f0e511dae9028d2120e51d9e441808910091d8630f81808ea7145495a474f860a2b52394c01915d919b62a9896e86a70d4c21d831f296e02a231dc4770c75198e2728da282bf0b1c0aa86c107fe171c0af93ed27ba3a84891817720050ffe1e483ff29ae0f0c386803127ae373a2e3c6c121110b462e382d11c39197600f93a08caf15042c54651a2a647241348f468c1f53645b345cf8c4214f2031c0631a35173600c830515cd164e261857123ad163e09981e72ac115f6128889d2685020600d808088831d4c2e785ab217a0fba006c00d0c3e19dc24381331aee0dc49a187810f9a11045964431806a2c721efc36f0c3e18841ef8b1c8743308499d8cc88077026477e84310856170406d80c901b2363c3988efd085610c400683a100760d14a93403b8192170404c80d91b1e036c01d825a874302642be85df258e10c421580db019203641d0457daa46003430f862112ca03247f187590b1e00d430991930a6b0c3c58e8af715c235dc182836285171a1c347828b2a8912de25b8b888a3352142ac43f58dbe2d2a1b7c36f18be0fd431093c72672501428c843f0e6114662bf92c712dd0fd61b785c10caa14643108c5f03224f1c23e93ad0132178c01a89650aa616242bf863707e9149e8bb91ed2a1a47fa1fac2890d5606443599405087e1d4c25d80fb04b600bca3681610a6a13941fa8527163914d65b68b1d14262fec5a443f59aee0fd228cc62108fe178c96287610ced11fe1d983fb0ced0dbe23f836106de14642f1447f88fe10b228cd2c72a7a11fea3a847f0db5144669f8d470c92350a284ce7f1d0a150c71244fd8bfe0f02126c4ad049a19da27dc52d235513762538cd089b333ccaa5420781ca23f20b4c8fb040d057e9eb815f003a3b6a088c1d303aa3f02066c1111e0e13640b480cc89b33c1c7f68de4895f44dc3d544a18a16144459a44818b520fc42ac43a5874a22f4240449da90a13a2237c67312f911b673394f4887f031c8ce441f852e390c3fb41839c3e060c1e9822c87ff0f141e180c907fd0fbe4d78d1487571ca41e1439f9c4a433c1e990ca86c73cf46eb83d31e810d6e032806b1cf90c86895933f0da9029e359832d014e218a17ec23300690bbe344865685cf0fbc34942e189c20d8c20542df992a13a2151d17308da45ea117c40d059500967f28fdf07963f8200cc025003222cc18588e68033187c00c88db004904a65b68b710b7a04a2108ca8312ba334c5e38f2c84130ec40528f5483532c745b68b491aee349417341a38a624aca0c1c1a9215606a477d8f8a82a31acc2ee822e804b00941818060804b54c4181802500c3277419688630d661f2c9df80a6804b0184309802482532d245ba8b2d16aa1d9c5b840eba14e2972030c1a306060b840128061100a050c09480eb055a1884399853b010a3e8c0c18dfa81d71284310834d0a760ca407585b0825300940d182e100c2050c4028ac703da07bc0a88341000a0d2431087330a7602140948fdd02b609a48108fb682a3050c40284ad0c42229c399853b010a1c3c80690031bf60f4c58e406185c20094181820900c20ab40a88697067600941708211060619d46ea8e770b66322c0ef82f723b213944eb421185c200941568151034608445634151895a0e4422d8c3325ee08ca030cdd509420d3419481510d2e0a8c25c810900c216d4440898322a90a8e06e84a51bee16ca030c4b900c108466ea8b4915c2284c5b68b2d163a04cc1d880a5000a4d2ca078e891a4e0f0c0c18f0882a30d3419484a1072217b4257815109f5082601281a305c207b40f78621010a07dc34b8ac706062b845098133165a0294002833d06924d2c17b93f926ce0eaa0fbc1ef095a0e4422d846f25ee34320d1c61f004b009400c861916cd00961708303004a068c0fb8626804b00640128b66834700641048b6705c213f495986af0606050c1cf81a30422031425080850cea275c0ef8c1284230c0c10880d30f22275a108c49d0f220b7a0d1c30305c20e7c0d182a30941068e1708033060613f400c8143073e0e6495982ef055618dc33880d30f3208440d1835a85df0c0c17084fd0032220c0a1839f1582089c1a682ef033e056c16f92cb009a007c488875f06423eaa177c227005e00743af92cb016e0bbc17e439fa56607b42d485ad18260cf433b857d053210fa104c62705c213f42568303073e082420f91e92afe1364a64841b114e23246f444d9916a183c33895110699107e95986af095a07b42d48c13067a19dc2be866d29e5082627e92b30412107c23791e9054612842ca446f895a1fc4328439f803a00c41cf9529100637a49ef80b1084a3ada1b4d12b275a0f0c1b485568727) (q (ReplayFast.packedGroup 6 0x1efc384885f1f7e011c00383b509ea21b2023c0f51e3e03f487c885f1f7e037c06280a9017606ac2a08045817a42e2007c0fd21f203d478f83d1108e45dc21e8045199e1f5c3d787a7115e01b4269904909a2212c7df40038002003c8b980b91e3e011c09091710812211c8bb843d01fe45ac1e8800322fa1d543ea870910fd000e035884722ee118421e804f22de000c11c404f81fa43e407f916b011603bc383887e800701144239177087a0d441e88541009e42e42a991750e9a1f043d3800310e60df2027c84722ee10f407e90f907a2037c0d582a108ba042c08784d1009e3efa090c983008d000e07e90f9108e45dc23083d101be03144cb94c90b2e150424987d50e5e1efc38480bb08ce217c00191751f7e154c08d8f1721722fac0cc404781723c7c4239177001e45cc00083d10192031c0608e5f024243e448a81a7040e011c0f99170808f085406080c9018e43e448a916b108e45dc01c83d106a2095438587110f5e1e9c3ee8751008e0df43aa86a50be246e48de425581820324063891522d620bc1328008840f45ac89a83d726ca113a0f9c3fd0bc2060476a41a7886a000405c8f1f108e45dc21c9175087a45c48c580c10192031c09090f9122a501476a412183c6005205dc0df018a217c0548467092d02e600080f501ee0052033c16b2091005687c88551cbd003e00080c907e617fc8954001908e45dc064917b000216648bc800f22e60fcc05c83c510b217d2007c0c5018e0324423917722f6167c87c88c51e3e03f472f8039020645ac1e8800f22ea019c00a917d04f626ac8bb843d22e245ac1348265226a39248b14067801e45d406280c70192211c8bb859f21f2231478f808b01fa397c032810322d6118c1e8806704d2099489a916307ba42ec8be862904f6246442b856d0c9a1f6a033c0c5018e032442391770b3e43e44628f1f01fa397c23183d101be3a6c417400f908e45dc2cf90f9020645ac06280c70192231478f80fd1cbe118c1e883570872003c704870b0e0e1ebc3d186ef0ac6104a007c84722ee10e41e880df018e09a4132913522c642ec3148e9c800345ec000917300ce3c7c00790f901fa02ec1dd9174817703f472f80390176211c8bb846307a223dc00ac10322d6022c035884722ee118c1e880df0192031421a843d093245c48b1836112ca09d42168629002a4c749b9936b1206071c824885321710056132827506c201ac12a922f03e6005489a87ff099a069c10381c7039642e40909048834f1ebc1da84f90ae64ff4824400f8176022c035884722ee118c1e880df019207040d3800f26d61f4c21b931d0926397c21a8439087a03fc8ba917122d6014c200889c834f02ec423917708c60f4421b8e5f01fe45ac13a916307ce1f5c3ea87af0f7e1c24279917506ae10e4377831f082613e485c8541034e4122279c84722ee031c31c8499089e42ec89a4499886a10f45a9836122e110de03a81e3018a1f42092c66322e102ee8be80bb22d603fc081883e8177022c035884722ee118c1e880df04f632c43e987bd024a2c840e5916f103a42e2033c00122e645ec05d917501ea397c423917722f60f4421b806722e110de231803f086e23da033d175012203dc87c80f922d601ac423917707a2019c078916280cf016407a884722ee019c3e283d79cbe266489a40bb8176019e38287dd00cd02ee423917708c60f4406f80bb0931019e1e8884722ee118c03340bb81ee03d4035884722ee118c06f87d309e603e48b5827b04ea45f48b186391c6a03d472f8847017645da000c84722ee45ec231800107ae45d41b385771e3e03d407c8e5f22d609ec13a83e722fa458c3eb8b53264e02ee22680bb22e115de8bd884722ee118c2bb87110fba0f9a2bbd17b00020f5c8ba8367018215dc72f80ff01fa45ac87c827b04ea45f48b18b530c7210d4938844f10be44d47df886b040628022bbc84722ee118c1e883e70fae1196993874287af211c8bb8463018a11943ea87bf0e120f5c8b580f9020603fc78f90f90872217c7df934b0a390f5e423917704f209ec8b7917d07ae1d342a0854318ca42e2232c3d1108e45dc06f8493087210dc78f917101f245ac13d84648003211c8bb917b08c6000478f80f501ee0f9c72f8065108e45dc23180df0fa613ce590851d082b399485c43e787a2211c8bb806781be1262000c84722ee45ec23183d101be032404580012092019c0e587bd0e3a1f4c4048493086a10f421c917122ea490c2a0857709e60f9c8bc40018116211c8bb917b08c6037c06480c70182000487c80fd0dca397c8b58065082a2c8409290b90fca45ba232c00b22f910561e8884722ee037c3e98493196210f48be83d7801645c21ddce5f0072211c8bb846307a210e447b40098e62458a000c08b108e45dc8bd846307a2031c1eb87a3001e019400080091cbe03fc8b5846522ea10e41dd841504d2099431491352176458a232c0651cbe0fdc38743d787a2211c8bb80df01921f4c249843d087245c48ba83e70e1e45e41f5883087a3211c8bb80c9079211948bc83d707a245c439f9172892f3efc08d917488cb22b41e480b9115a03248be846507ce45c2232c8b322f6211c8bb846501be0f6472f80ff01ea03f48b58f1f21f210f443f859f092d22ce423917708ca22b41e480df01920314703870f22e2) (ReplayFast.packedGroup 6 0x4d40998bf080cb015486b404f8cee1fdc13e849f12f1011e54683b114d501161e681f9227e0f3c91486cb24550106909957b0a3100fe1f494d68073128c1604037a086393c0b590ea802b272c09c400b83b619b412b912c80133b4c0778770800f112c4c2400383aa378a000c00321f2005472f800102e645e40bf93fd1f7d000600391770806005472f800321f2000400391770b5a07c4697800b1e3e523421a834922d600dc417844f04ca002489a4037800643e4000800722ee16b40f881d322de005472f834922d609e49e7917b0372002c78f80e100ca022c38387bd08e221a200ac001010a001c2039176801f050c09f811f09cd002e0039177000643e400086f31cbe002c0f885ad22f205cc0bf930f1f7d002e3798e5f000643e40e8800b2091001e0078007000643e40f686f31cbe4cdc9ef8fbf003a05940ad9048801f001c379800321f200040f881d12092001c72f800b82ca4cdc7df4007801e000400391710eb2397c00583fd0029002e000800722e21d6472f800b002b45e40b9817f029e3efa005c00321f200049e7917b08c6001c8b887591cbe01948b58f1f01ce022c24380151a5a002c8be827b006e165c01c9287271244d421a8cfc8073071c0e587c8806f07c40dc8df8802b00e40738f7714061c0c38287790fba125405282a8800f000400383c907b2021472f4007800e003e001834921f1001e0038e5f22d63c7c007843d0e161f043eb882f089e1d54132913522fa458c10183dd052a09748ba8629032d003e2328e5e800f3c7c000808508120fdc8bc815322e5000e00080031cbe001c82481630e023efa003c0031cbe001c7df817b22f210240008084800f000c72f80011055000e0f1807502ee061428e8fbf22f2046400a917b0006001c9eb815b1cca088c06c90b924ce4eb41e2917122ea0fb42a1872322ed001e03a81e3030a45e400a917b02ee3efc28e811901d245cc00390b90286134427287a522e2028c01f8351027e503c02a8f1f03560d4c22e843d22ea10d41919176800f01d40f181771f7e147408c899a800701d40f1818522f200548bd81771f7e147408c80e90d221a2c34780031e3e00e401b82c705d60adc8b7866322e2010402291730546003c20a917b038203a40d58006801f035c0394007831e45bc8bd8065001e096c8b187b1000d011608c815b1cca032c85c81ab06a645d41b393ad0e1e1c9c12c9135033a030c8b140418232198c8b880750792028c1ec9177281e4f2201bc07503c605dc7df93dd0a39003e09290b922de00e4045917b00ca0d4c73a91750f5e3e3c98a9163050e23a48be400380ea078c0bb80031f7d001e188808d0ade0c44046819b064e4bd42ba400380aa49bc28e4001800e3c7c07a8e5f01f245ac001917b001e43e4423917707a200dc0009162806f019404780f08003000410780c704b5001e001917b001e43e442391770b3e118c1e880df0082124c3ec874503d6001c7df800f21f200dc06281ab008901064239177087a011c8b84007908e45dc001917b001e43e42cf846307a2037c02081af000e45c402394b90151011e01b884722ee032421a843912ca45d2007c0471f7e03f472f800102ca003c8244047806e000c8bd800105e242e40e38047009e0814112404f818a031c06488c51e3e022c07e8e5f0072040c8b5884722ee000c8bd846307a2037c89a87430e2e09a437f827b04ea1c248be91631c1202ac24c9174808f040c8b580c5018e03244628f1f01fa397c1e8884722ee016c02e913522e21d0c134936505b500de00180010d22156400080c51cf1003e0919330800f10f4a5c8eea8007003c00190f90002031407a8f1f00ce001c8b8884722ee03d478f843d01fe45ac000800321f2013c1e88eeb0e0e1c4439687dd0eaa45f401b879f0f5208e482489ed217100de07f80030699001e00180371cbe011c8bc80ff00020d343cf800680cf06ac73c90b8809f06fc0de916f0f3e4122023c00321f20004347868b018a05bc0399048806f000c87c80670002048c9b8400f907e000e000868f0d16031407e8e5f000645c4039904902e605942d48fbf09ca0ff429b4003800642e406280c70192231478f884722ee10f404580fd1cbe0194060891522d60004347868b07a201cc824817302ca070c7df891922fa02fc8b78279001e09a43ab9134801f211c8bb843d07a2022c032891922fa000434580c50d1e01cc8248039021a20448b98f8722e9000e06280c70192231478f884722ee10f4060891522d603f472f800f105e1c1c00187a30b52399c11d8541006d000e0019178801f00043458691018e099400740378e9a45d2007c11522c5001e82489830002397c0b28fbf023a198a001c17f080a3efa000c0011cbe000c8bc817302fe3efc062934a8003000c8bc800107a2211c8bb80df018a03d407e8f1f21f2168c0079171087a001c0d781ab1f7e42e408d80bd22ea150422f88cd0e99001e07a8f1f108e45dc0079171087a001c8b980ff22d60f4477587110fba1d5401b917c801f001c8b980c906be0fac27e400781ea3c7c07e90f9000645e4000884722ee003c8b88007086a10e48ba83610af619b42a090b9035606ec02381990216044c9b89048808f1cd43ee875c800f211c8bb846101fa43e407a8f1f000645e400083d1018a333c3eb87d50f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc6a985b5130603ba02fc01b00be049430f81228213006c02f861f024a0424091c5d9061e1ba2084c61f0c420034337951481e30114310861f235e39840a38df118f214ea02fc61f024a18842c28045001a017c4ee85b512ae14ec0a880ef021246bc6f88c7881df4cbc7448c788057184c02280350036003400595330056160c2c28125235e03bc25c8109265e16d2077c95713d603744ee829c80571884309801b001603bc091837f12e5006e06780cb0b2a507c06780cb0b2a187c01580c10036158411280f0822f045c06780cb0b2a191ca0f4121806a239a08bc61f001604840a781250c262db40868561008a045c675414f8c42184c077c045006a4b1ca608125001651fc02280350bc219d41fd8bc3068a03bc00c8cbc824b160c2c286368243191c022800b0cee30d430984a5024200d4a99814f02471884022803508fe178433b8c350c26187c2d3800d02460d3409280d703be4fbc1878e6909ce166c06641258cee12942ca4123a042169c31d833906524c040e74121801600343238c350c3e19dc25286210c262db409185a7017e0484a9985e108fe04940a7c58500be27ac14e88be824b14441f78b7506721b1c1e6412386060d344bc811a8243188432386770c2602fc61a80450c3e02d45b684870016046c2c288bf02420cbc36b837121e104862b0812114e62aa454681e9152d04865aa947f0ac22cb40908be503d22f42090c0a50186018c7a9411b96ea19245b841178566045c6ad8dc71b3e36ac556868517d1045e32486c70419043656f864918b902fe08692c727f5017e2c28333117d0116006800b095a47a494480452aaa187c310804b250614ea025cefd24c5011630f804b0c4200349448613095a002c022951925ee08cc29d40458c4254a41c8800d0089012e00580be801b012c2f0805f001900ee36e84d8801b184c1a48347001a002c3108349009638b40f7918f258e44bca9983470c3e01b42f086130076045c1e080ef0b5a110436e8bb7047a3ce2077ca5301dd045e005804b0c4238b40f7918f00760d24963912f068e187c03685e1094a19dc52986f701df1c7c680403b8c3e18840368349009638b42f092c7007616b433b86f7163a0d1c38f403b80961884963861f0c260d2471685e1007616bc33b94c111c22c7201dc621009640841f8800b0c3e4b1ca99806d03de463c71685e10c26085425285ab0cde045c9fd80ef088242f46a3803b0d92225208bc4a5001654f2025c61f009504369fd83e50219043e2de82730bdd04361b585e2820f1a7c3528d9e81e3184c005864712ae50f401a8b6d13de263c4e787c3137503be2d584a5095a25242ac405186c60e7c0d689f480970d24005862103da07bc1a3808500a200d4a1e84ad0cee0cf402585ed114e07dc2f1952901b60a640a1868d213a4f7c0a6801d02c2120411a404b8c420d1c02880350722184c2568677260650f40f7808503da002c2e885ed248219a414c806d0a761ccc79c804a80a3184c5b6800b001a014433b84ad12ee2dc45ba8ac700da192432840518c262db4005864716e2284c5708ac7161201b42de81330af900360f781ed001a34dc330865f00fa225c053400d867a1ba2005ce31001612b40068051020d017e9f0952880a30d24006c00d0b82002c0288c3301f2178c1ca80b080a3002c25695290722187c3109514801b002c2e0800d228a188430f8045895a5452006c00b095a50148f485e1250254a402b94c90161002e00580f1001a01149db861f00a2016c00e86210a7616c49b880cc808b03c4005800d276e170402f861f021e014402d80ef0c42184c49c83c5021a19bc2d685ab05aa44b486683df0e66011441b8970801b03c4077800c82272a0c5468a73008e07fa087c0f118be195489690cd06dd04360778e31020f1fc433b40f18016187c07786210c26170449c83c5006a178c02c83970a7606a2074c0c30459002e31092cb0015039e67f8bb514d6029468780e91132307a005c00b0c3e18842e080e707be190c9b6843081cf039c077886f0cee38c486e88390fe20422073c00b0b8203bc49c86211c6212e433782d5225a0f7c149863b020d00ee5358cc7183e4ccc694400d8b8224e4073400b81e200342d385a9001603bc30985c1040219dc718886f021220e412b85810076159a005c61f01de184c01a85c10bc603c400685a70b52188449c83c51c6214ec2b5838510de0424005818314250036718800d0cde1fc42d9410b8ae22dd2006c2d526da1704077862112720b548968c35020e03c433b85ad069a0c0c01a861f225a10345848a13001a2b82083c721219a178ca9383610f4a0e6a078c5c101de24e4718810b021a03c427f8645020e0b52078c613021a16bc33782d527f244b4085862100760b5421486e3073603c2086c10b01de38c42d58ec0821703bc30985b50cde0b548bf861f0c42170449c83c501e2178401a81a881e317049b685e281df03bc71886130cea19c4717833b182600ec23e85810c6d03be338912c81d3007401890212321039e2b392c7085503861c883870c4d030e5b68b4907622c7205fc4ad0bc2184c22d80571bd102f65658ab1043a2bca05dc9a116d102e622b9519114d02ae08b8fe681534f74a4284ec8147006474b8cb480eb2014639406d803232f4570830515ed01ae5de8ee480cf) (ReplayFast.packedGroup 6 0x9a022c8630ec6498a011c531008a008c0238b710a6214b436f805900c61504310829116da1504148865513ba325c6338b95195632bc261860a80c715046cf82dd0146130c67781cd22d101668b28adf064a2ff2023c53100b2018c56f8c410caa130c02380ad856a303a031c5310a5a459202cc6df0a5a14c402c8d9f0af245a202cc53100b2366c2bc8aa880b314c402c84c31a9a2f443c58a8c80b319541588b49008f4a2c5e287ed0b6e1fe4735863c804701142a0852d0a62140c6c58dbb098618846d88047194a314401182911b6e16e4951877b19ee2a7a011cd8b05ba008c0998a9e808f14b42988c51003214b42988d8b0986150419282dd153e073467040458a5a14c428180451aa2362c20884c300b2011c6528c51015a039c323865b0c5a36dc41386a500c620ca073c6b3127e1b5418d856119c20acc7018a9e815b31442088d8b1b7a1a842c9806385663382023c6f51b7a011c62840598a5a14c42dd86211b61011e15883050d52130c2088e5d23ae20d432385610f121c6436d40458a622d242968531008a158c2619165184a22243fd87ef25162ff44ee8deb0c8e2e7c5b64045808a14c40238a5880af032c38d807c808f01142b186290a8214c45398117144a222412887fd104e42443108aa2808b158c0f381330a622cb444488010e7a06dc95c80a5174500ee8a2803480570064044401b9fee426442e40138cbe255c2c485a0801b029c3e594f2801719bc8e940098912020a002c00d0012187c310800501a200ac29d400580ae002c30f803b0c262db43108009008a006c009804712ba2c741d88525188204f474f8bd1014a03ac00240478c3e184c01d8b6d008e002c02280090c42006c1b480571d3e2cb4083805900321adc138821102362dc42de85ef10361f84a398b4880b3041c03180591a2e0434675864906e6552c0ca40639af615a456f87a119d901662de810f0bde334c62d881b06e604f43be87e11d61004e00980478c4200ec30f8b1c802700ec30f86210c26030c01d861f16ea004c30f800b00762dc2009c6130076187c5b681070b7a19242f7881f0f76206c411862100120da402b954d008a00340058e9f234210342ae8e3b0eca02b4732802f003a004c281837107c2048c6bb80048037011c5548aad144a006c1288a5880af00ec30f8a130012184c01d861f0c421a440068689074a1a3426584c5008a015c8c885e300b2017407485510b6617e42d84057801213140228c99235e002430f8621098a14ec2f08691001a00243108689074a131434686130076187c5b680450b6216d42a884870766039c6ec8112807718843098057008a00d410a86b90012408496380631c7612f4078857f0e8200eca9880ee81e3015c31086b9001a14ec2d840ef8dba1af442187e10efa53e41d084d509ae0dcc41489f3184d018e022800d001651d488f85b280af011400484c50016015c75c84ec80af01142f0803480570024022800d001655542bf90fb1bda010a00dc69f0c92043a004c01b001a16c4310861f0a76184c30f802b0c42006c022800d001616cc2d8870d090e4c8c33786750a06015c077806d00120c3c031810b09da03c425e8689029639947298697045a04845b68a6b15522a5c5569079151904863a086bd10821fac2808a0682170dc42f0803502422d545b88b2d1692054408581e881e305cc2764009a3d60d6c8858e7d23e246fc0488469001247540bb8fe1274e442c73e816b20d1018e309801b001a16cc310870d00ae002c991861f008a0c0c18793c5006a2d540318b4910c6042c91240ef8056184c00d800d0b66188438680570b6219d4337800b2646187c02293f9029e0a0407784e109ca0bcc0a9801901e24f14171803516da046c7529127163a05ac41e40f19e7a47ac1ad910b23e2468c8df91df08d2070477c40ef8c3e003400d8613029e00ac2d9862100ae16c4022800b01de03c401a85e1133e058427640f1a33e1c34078812118f217741cb84df13ae04a417a815281df187c006801b0c26053c2d986210e1a015c2d88045001603bc0788c790bba137c09240f196da08c42f093ef18ee13b406b81a1045a2aa4556811703f503be30f801b001a16c4310830f05c60c0c309814f0b661c3402b8503090e011401a87410d7a085463b884310921df43dc80ef01e2048c1f141618d121a44264816c82a71adc471414f8b6619bc72986db0d660a5a02bc153008a1884015861f0c26003400d85b30cea015c187814f069a40849c2813f13ad054e02286210056187c309800d00ae0c3c0a7801d27ae016c4eb40578c26188430f8045029e058400e801902a6006c00685b10a06002c2d986130c421c3430f802b008a08542ef805b00ae223c3448e5302dd05ce19c8e6882c3058410a801902a6006c00685b10a06184c2d986210e1a187c015804500164f1427686890992394c8bf816f834a05bc3a086bd10861df441180ef1bb22a9c1d88a8b14de2a1ca3b8a8e82df2db40238dd916390586309861f0c4201140a741538c26188430f80450bc2053e01a80c282531a4c49688e2824b0c3c16c8c30824705dc1d3411795522a5c2088a728213218c18740f18dba001416284b681df1b741d0405f8562141a015c01b001a4cb42d9401b8c3e00ac309811700160114094801b0b0a0034078810900be)) (q (ReplayFast.packedGroup 6 0x2fc959814301e200e4250812113fe27f45058a0502aa26b4a378f730ac228549cb8fc0824300e405f8029094203c40a1830325660484091812515d5048e2bc9223166904865658ad902aa079c7b993ed1f4500e60788143017e4acc090812300722b2c4fe81551dbe3dcc2b093ed0b6104964fc8ae4807302fc95980290242048c6e287e90f0a03c41818038824703c40a18a051a322bac569818b1ee6078cabd85b0824302fc075c51501d503a608480e907aa2d8a08dc9570fed038e1138f731f6e055405e40bf81c62cc405f8521023502fe05f8b4301c6050c56a8b310276089c55d821d1f6d02fe30a80e30286281c0908ad5166204ec31180be824300a456a80e316624acc5768303164604845a182b10246188c588412382760dcc29092ec824300a459180e316622b5418183790276416c55d411d87ea2d02071c0e30237189458840e38052187c5a192b315da18645a286a706062b545038133202a1e04409877b0562232c42e8b230ba62bfc5a380e3091e2cfc2c78b40817f00a403f852106064acc0218dfb0946329c1ec83cf201a02fc801410f8c3e2b6a086d1ab00aa0b92033c067149204ec51440ef8786535c4c0405d868e0332014c05d15aa189402e802901de1ab49598acb021701fc084c155076214541ff908927ba400a02ec6ad01de0174312807f0d861a240858109060a187c95984e70286089c05e8fb68217148428a84e7166104267f3888107de1c3481b405d8c3e04243128b170d5a535c959802916860ec402e8227017a14548b04109a566042401485b90ba20dc407780bd0bae205c3c2855f15c9042618282b1005216e41b880ef204502e6966834c80bb0c1428a91ee805300a4356924d1a6900a6361868902121b9c273805d06e21ab492686250c3e04fc2f98029251212b41a4848f017219dc206864716c611545b54109a566050c085810923b655ec11a41098216050c30f8625256604249f6823482134e941a693850211042e3128e6281df03bc3ce812d0d861a2427441038dbe2b6207ec0050c4d00ae29480fc801f003c01594570c423242015c00f020600140868cfb0ee9003e28b810f0a56042c35d810d19f6140c56f802b01662a2c10a838f0266003c16283712021043e08786b9151251745e683c71975044e6218deb187d043e36e810f047a04342e888bb0ee9043e044850313ce1acc087896d08f20ccc45f89dd1a6e16d2087c10d19f6216a086c6b91ac604340eb8b791186259ca4c82b314cd043635c801906122492085c5171621040e00289bc81fb4ffc58b40f78ec6388a063d42f008e15145e24071894e031c2d9858300e21b34ab2943d12b1031e03886ab00da1acc18784fb094e0f2421a859701fa031c26d952927c21d9c6f78fe51f5e22847f440c7a87a1b342c2858312b101c6253810d02260abc27d80090c4a556ca1e810b00da03dc081810f19e24a2406388b701f20ff433b84510c8e10340388adb166e2d3c4038b0480e3046c4218071141e2d445618b3908322b72038c0710596342409c407180e2407456f411b8efa09341608ade81ef129c086955b287a042c00480f68227129c08680090142556c085811301ef476c2d980c701ee22da089c4a7021a556c050810b0012040c94480c7116e03e41fe867709561142087c4a7021a556c050810b0c4a0024402834f11061a640818cf125121af40638843116e28f407c824c820700242d48103280a23d2063c0c703c20ff407c9528821b161472695648217255c06e86d7051a19da07ec6f301fa1d6422d410987320d544288eac820f518c216400f801e13ba078c79d01df04d409d89fc81d7189403f40e995ba0c341d8815f1595039e311807e81cb3a3c65740d18a4221e2054c13d0982064c430890d1eb5028e099942880ff2b3c03f8b0f162217344fc8afa80ff02a40518b1f00fe14bca8740a981522c5403f92b315ce2b3c5018cf70f02204c0028619162e2c642dc89a90ba902a60c480a38ec201fe58e82c9163e06040028e0080d301a459a4063865a4b6a02ccd311c9d00f619986ab065a0c9434e803c809308742dd82b304a24cec80c94ad0f021dec024876d104e1e346ff826b0c5e18c49ea80e5035a10ec143846b038a4c5a022c25100324d0c2be81870ef5010e02680852a6e138a004d0b10afe010c00481ed12d207bcaaf80dc8013010c2bf80d12aaa01148e9837b054a1b6c344833113d6155c0cf8149119e12d401780090ebe0b543d5853a808b011425c9554808b15fc02189eb1f820114084834c808b19ccaaa40438afe0364021955508e617ea021c0d90192036c2bf8863083a17ec05a847308f6518c0ab85af0d12120400e804300fe408405985348087373481080b31aee01d2011c53100462d54021852d0a621eb2021c5310086188432a83250ee62db420183f3136601b41138139061e38f400040438a621314296861b008633a467a92d125ee0524057813f04fa1e9408e86cd0c420b9a021c3fd0085008e01180450a6214b45af4045a7861034674809b0a6201140238c41005a2a32023d481251501169e185410a5a14c402380590c5245940228bfc808f1b7c296853100c612a46748387008e50142048325068a0d2405493cd13ad011e2a084a9278614b4298806d0c421d8c30782270866498c934902d068a) (q (ReplayFast.packedGroup 6 0x2364003809100c602340478089007a006456f901912a902460318007011a023c048808900321b741928961203224ba048c08b11b1018e045800700c6022446c406380c6001c0468091011e1b7405a80a3124624bc4ee8863064a191c2b08adf297e527a05ac0070dba022c031808d0122023c4e389e913ba218c1928deb0c8e15844ef88df0b7a52fc31940a3843a22aa031c00701461b7403188ea8147028c045c0050115028e00380890145018e003801900c60c946f5800f1a12237a045c08b000d028e00386dd13d21b8400489d281171b844694063816a210c411878f000e022c85a80a301120c94031408b92a6249a031c0070f1e1da4045808f00c637fc36e892e816b22e4002800710861e3c71b872481472b7c71b895480c723c471b88ee807b502c1d190b4806711cc22580fb0c4a12ea016c7cf0f29001e00388e5002e14bc016891d0052221409980b5129900b600b8503005a21c400b8503005a00a409d80b510ed00b601687390efe1f8c019813d09ae1a0c01482c08067114c490402d811a022c0314007805200cc003802d139a24ac451858f12b500b601e80b901aa024404680a30a96158491a9115011626fc431802d1115028e04688010e7a1e5c0518e3710ed035600b808d123a14c449089170986158c9b087fb0fde1d4c30c88de8173005c281910d017204d443840b98122023483a87fb0fc650c205ad13d1c6d00f6491808d12a238dc3ca873b01462242019c007011a02444e189b109862b642a6880116061e5c71b4007807a001c087402d805a24ea003c1170c4a187c00b86c10c321afc46f8033000e109405a80b90cde229c0628b0d01a902e613e901b01621a3400e8426816b0244045808f1e5e115c38a866f1d523c8a003c08d0116001c05a80b9024213141cc812906aa3bd2094c4cd0d1a41ac2aa83f10c7a0496338834c82430454155843f1f4902e6113808d0122022c0478eed1e4e3cbc7888e650aaa02f476c88e3059a3c7205ac3410f3202e405a4007811a022c0478019000e3c9c32090be800f1c5400380d706561d2408a40078e2a0064046808b0242539c0a68749033e3a1c08a8ef1000e54ea090c08d011631fc3af84cd003e067c05b8ef0822f0244047811715b2276c58189d51c6e1e4c4138ffd216a237c30a89d2822f045c36f8960822f187c08b86df125d045e048808f1c6e1e4c36f882713d242444f8410f807a27dc36f89d8807b023404588d3007a24ac4ad8e370f261e543b687cd0e76228c86c81b5134a04b48aa890706e20244045808f1bfe278c2228391131900f6087803c80c704d40da403d90e20234045808f03ce06cc39b878d12260c6418b82b5055e0c6c48780630fee0c342fe861f0079043e4338117021e04840a18029011e24cc40c830d014e1c547e54121898a24cc4ee830d014e13c49df410f90ce0234087411790ce022c016410fa1aa028a084c1090111042e04486e11836042656c85d11322006420b884301de0224192800e81df006435e8d070cf25122068cfd520ba0594739402980da1894077830500da043c077830500da186456e810915be01fc4fe80290032034456983ab15aa05541d886df155e2b8c3558e511a3a2b341289054821301fc077830513fa2b340848adb0e5203bc182806d0052186456e86110a3e1b7c5688ad704a62b8a084c61f00d900a6077830500da00a430c8adc80530c0c077830500da2b6456a80290a5e2b4c25f853300fe140c3548155076214043f687e108a627f2077c01900da03bc30c8af481df042c2dc85d101de0424099801915ca02f4302410b80da006430f8af2821300644ff40ef80322b2a075ce45022e29ac5398a9f091a47d2074c60114fe0f646fe40e7857e2b62071c33b0515031e99d8b02817f09049f78d6080f31d8c21940778f362e1a035c6a30eee367a023c3f700ed00e64c881e70915005e05f80eb002e00e405f92b3008e12740358acb0266038c30a862315ea01fc0778fda80d74acc01480bf0072005c023849d02aa0d1c7b9903b019a06bc379806a808f005c01c8029017e0c0c959812d27ba1974a07882d008e031c3548155208a189403f888101d238642f2807901ce2abc4558ac1056215e480a818b1c4e086c3bd81e30f0e042416b40e7a56600a405f8039002e4f7432e940f105a011c0638155208a04b4312807f01d2220470c80790bca1aa418180e72076079c085899115b623641589015042e042470b410b802e40ec0f3807f00f24acc10e821911622b64084904d028a483482c821f20c5039e1a5933701cd0426014807f002e02fc81d82ff03ca0efc2e383ad24f24f441419063067e41da073cee504d2418a063d2b3005202fc01c801727ba1974a07882d008e04b41818acb15e602f416287811026031c30e91bd15e9031e01492b3017e00e400b93dd0cba503c4168047017a22041a389e4808f04b430a8623109e01fc1e18df1008e2ba4558820915e9011e0aa810916523b9200bc0bf256627fc0aa8017025a4f7432e882d208a122c30a86230216283a00bc02913fa4acc4ff82b1017e00e48b38a09024204dc097801714162ef42778da500b9005e0aa86a910ce2194181928b018e011c3fa835d0df24aac16b828303fa005c97182370bca16e42f48a0d02be039a090c9ff02aa2ef47b940398052) (ReplayFast.packedGroup 6 0x10602e80410c8e1b6c36a827d0d12093c4f5405d90c6022400180090f4a003c3708ad91532328459a83071391010644388630112000c004818f0dc236b45eb8daf16063964662403d8dc22b6459a84b31392282a001c009009200bc02486b90116000c10a80090dc22b6459a830b058a19ec44d402f8dc22b6409d8b34800700d4004805d072a000c344804b00fa00bc9ef833d0db2153c01e8456805f012401a86b90116050c02e8389001214fc00186890d2213340178041010e0ce40408029221e058c837402f868a0cec20786d900fa023a001c05d0bba00d402480090d720e2429f839500061acc020802f068a019a017c6b9009200d4045805d00120e2429f85dd000601cc35983950286021c1a393df1a5e00bc78c8a1f010100be12d825f005e109a043c6b9050901ce12786cf04fa27aa001c03500120174349800306761ea42ae85590892046c33b4003806a012400486b900ba0e2429f954d072a108449680410db20c3c00180678692492c0e7400382860d34001823480bb00d402486b9011600242f1868d0d0e093c02e80730db2019c025957a80cf019c025844680cf178c34385bf0b8a050c35c9545048e04c40338081805202aa039c32d067a0ce44f59385039e03d4271405d801214e202bcea3211605ac8924045800e0112025c61f017e0124310861300ae020402586b306420cb44ee866f0286021c2ee807300ba0bea043c1f500fd02063108081012a1884026804b011a1acc728800500921414043810101fe025c2ef845b1e3200d45ed8b1c812f188407740958c4254da02bc6210d1e03bc310861300ae1784359832113ba238403f4057800a012431086910d1e184c02b85e304c200d405b4057800a025404c855d00ad021e199889301b9012e35986210c260c8402483330196031419a893f223a19bc2c481d503be0bb41808e690d1e021c04b804b0199025e34780050bc601fc1308035012d021e9dd80870bc502fe00280490a7102de03f8b3b16922cb4a8580c303fd025e5a48b5f0186542c286922680b70b445578ab113f62aec2bc8abe809301241c68391072e023400286130c3e1774705803b00b602dc3448691098a137c06b860d012e084c122886311261c6c733925b03be1d6406640b78092001430f838d00b614f4274405b809217741c686130c3e382c01d94d707220e5c05b84e5035101260028049232e188430f853c8097016ca264049809619bc05f832d0c26012c32f8005011a035c02b83310c3e0394a9f80db026e1884720833d067204f463c8215235e012401480ea827b02fc19e804b0cbe001404680d700ae0cc4a9f81370c4237c44408d52826f2e9c94140bf8096001406b865f01b6278436c858d03be184c05f81370c3e177c09e85cf09dd04f606d88f3049504de2f1868f0c3e19c4180828481b70014046804b0c261a1c34a86ab0c42178c99f821500922c7407780050b9e2382024c00f0091012e002804b0bc6277403e861f026e04f43449021027e036a09ec0d70dae1b541988e670885012e09b89dd00fa187c00280d70c2602fc046868d0d1e1a1ca2684af0dae1b5431083310096399c22c898b0c7600d419f80292a16149a09bc08d026e1a1c36a804b0dae0cc44ee807d0c3e001406b8e67131618ec19f92830bbe25dc01a802914a62cb209bc9dd003a187c00280d7011a18842f188f308fe343409e83310dfa051433b846d026e0cda024c523009105161a1833f13ad04f600288f30c3e1b5c09bc68901b7173c27540498e4a27cc024408d800a170462f808d01b6178c9b68731276e1d1a06dc08d1912317c1cb839106de1d7c017820f21c60ceca9387a50da20ee2046cc890caa317c2e08005011a178c10187310ebe1d1c1b2836e811b001432a861f01b63224310850518be184c2488159275a0dc47058137280a35246cc8253068a00a490191ef000217ac0464137889210fca36825a81b7187c6b240d781ae036c1978661290d04d636e80ba82274b1c81084ce81df01eca9b85e2819f04dc37080190dba033c09a8d8c819f006409e86dd019e1af434d869917a6044c10e80ee819f003c2fb823d02fa37544c380cf286a4f4a09ec0050dba04d46c941378dc200641928deb001e1af433e869b0d322ebc1c18bcf1b2a0014a4c8d82826b1a6c0ba40498dc22c0a003c007009104be00393888247001c96b411b890a1b4c0ae411195b220845814109851e221a060c0c102220cc43fb86710251030609181090c321aacaad800d0236030425c82ad025225643698e528253005c360834c823727ac03e811a8213005c09181ef0b520422091c61913461c6c56b8b5115de46f440b878527d104860ec81db1f81045e360871e821f14bc00b40fb8d82005a073cb5701ce03ec0c0862516a9042682989eb1f8103ee310861f1a51039e07d89050c4203ec37080e681f700140c0800501d202cca1e861b0cb201c60388cfb028503a6002822681cf36840848bd481ab488c64d40bd990629e40918d5c801b0cb44ee830d001902e689c83a904ce4502055c539015502d63da8af681472d245098b3b027a24d48dd8c671f8e1fa2048cad918c6039a047c5870b1218da037c0e900de02f2046cb3915ea2b745078d8904d901d64378074811700247484063984a28fc0528b86807b34bc41d40078116)))) (q (q (ReplayFast.packedGroup 6 0x15610e82c48017169c0054023898e172417440158c4a18840118003002a0154011808919f1008e67480230219015627d84dd00aa14b4172401589520e1c310801522aa33a49408cfb00ca0174968851a80bb0154359861b14c9005600a876319d24f0c21980c925ee005467493c30ec610cc06c8093070e01c403a805d09da1a2433b833b068a0bea02ec015278619c48168078802b022c1c3805f09da1a3431f84c90d1212f42778cd10de6024427d954f08a2108c03a840d005e006421a83c907e601742f2861702e21d2c1d782270b160d1419c8e69034a056c0e88087002a020401c8e5702ee126a02ec38700be13bc1f9808b09da1a3431f84c90d1212f466886f3012213ecaa78451084601d4206802f003210d41e48621059e19c411381a50b16021c040805d003e53cc1778347002a00e40f38e5702f205dc7dc405d844e1bcc9ef8213002a4b5427b80390b3e017202fccd10116015402f8d3b0c7e24dc08f811901c619da02fccd100ca1bcc1c3954f08a2108c02a805f081614b431a807505c21a4c359858b0d2a140c99b808b012200bc00c843507924b449e690c100e2408431080150072017416e8179150a27cc0f38b02802b00540474091870e11442118e6d10fa1a34170805f0c7d023e87390ef21e643dc71990ed213643a413a835101da1bb2045c08b070e13b422886390e2a0bbc1a2867681170e1c228863919a2015413e80b0810f00bc3bd8785253e21342a380cf05b901d6348887b125901c69a5815b099213b2034c6550da9018e1b8837507b601fa017c02f00c62d52017c02f00ea21d400b4061809a01ec7a688a91f5d00be030807500d20c3400b8019034618640068a090b162d5c099807100fe3fa427288810756479c74283cf23e1003618680a7005e0032030c07500d20c3456c86df00c22d5a03ac069002e14bc00c8b3f15ae2ccc4fc8b0080d3018c0348b5480e7191c2be40638006018a034cad7002e01cc297806900fe140c03a8c8f150e357415880290c3e329c1bb8d8080eb01d49118aee80eb005c039852f166501ce59f8073169a2d5c06080750c3e327203acb57018201d430f8c4680eb2d5c06085790c3e2a4a039c6df169901a600b85310a6601a405e83c901ce01cc03a4069879201a407340758dbe35fa039c6df01a901c6a788b4c80d3005c299810280c71b745ab405f89064ee202ece5b21ee05ac823403d8a6e005a01dc6650a1d006e001805d003600f401a80090d661ac4355869516da35a401d8c2518ae2ff40568bac80771aac00d805d0076018c03a405d807600d485186588037000c01a8005007600d400d8041a802196200dc03b006a006c00486c50792039c32a86b10d0e18f49d6840d0d660b3c0ac80410d562db401e805d061e01b409d850b00023a342f585611fd64f743b5405d8076195435886870c7a4eb435986ab007a0c3c036813b02863f8200dc6ab006a0024358803b0d0e195431e93ad0d660b3c0ac80411ad22db401e81810d020e641d8918724fe48642f387df2546017400d8c7c80831aac5a4403b80821ac4355803b0c4d0176655805f1b2100ee02e86ab0d66000c3588b6d008200ec01a80091ad21a5403880691b7e32ac68982b1114a3fe2034c0350d561acc0018009008201746b4803d15ee1ac403886ab00062db401d92a3101a04e45b8893d1659017635586b300061ac45b68041007600d40048d69007a1a545fe8c4118ae312456f8607183e01c46128411170e2e646074041800a00d201ec6ab00062cea01ac003006900ee2dc85bd1b7d00d601a86ab15c100d6355806d0d561acc0518b5e805f17f44ee400fa27202e41318f34800700bc001803500d2010401d800f000a00f201dc03b05fa0e4407b404180d200bc01a902100824df46864041805e010400180730bbe0172039c04b005d01a6046802e806b00bc002802f0082000c039804b0c4200a43708035042a2b645818b3501221e0c3f3808700d22a4433f8a70810f2b6436280e70152298a039c049005d01768108169022653ba020c02f000a00bc04686b10d2a00bc00180490dc22b6458184b3166a003c35e89c9108229dc54d86f1153900be02083250f6a00bc02094010cb204aa017c7b5011200bc30d8ca919220af2020c05d0f6a021c02e8041011232a44e58072810f033c421877d0dc202064c880c715b101ce007807280bb0104017807101d202ca020c61b005f1dd401786eb032201f432d81090c962e9c3a7402f9bd61baa015c2bb0865000e35c800300821624017943500561954366865b12ae21140598627098a0b7c1c58a64805701040179435011e000c00489dd01120174281800f0056465c1fc940480bb000c4ee808919260024370899100b900be01780b3042a002400180810caa196c00786e115b22c0c1c187b513e50206001802f0166085400489dd0112324c6b680738dc2017602e8ad8805f0024001802f13ba02243708ad919422c0c59a8a991b0a0c1c333402f8082000c2c4825319ae108421a80090d9a255c08d865b2482037c25893eb001e1ae40a18539005e1e447e98f731fde403411f900304fe072423086e1025d019e36b827d12f1010643180890006010400486e115b232841298655278e0c1c05986d50636085434383130221010600180410ee90176650896b1605) (ReplayFast.packedGroup 6 0x1860878090800f043c049810f019e03b40028003010e01b400380ac80b347f42a190ce80ab0024709405381c60014001801b01dd01461e5807e809f0f3c03f404b87a601fa024c3d900fd01061d8807e805f1094017403781e600da01dc019016900ae23a92e880470024169401b80c6002600480230096006c0068626803727741928625010e012c00180ff0c8e2c1c0118101237a205c3c2801901ea4cec16281330159004e88586c12245002e5068adb16b2163c58240098046006c35586251a3e392c20f807d0016002401d8041066218dc2c680690daa00ac720833d0cde005c360802900fe187c1139241008a114400986f3110201840c6800f14a62872022c3b71f02275a020c0170d821aac00487f713c2049201dc0170d821aac01480230c4a347c03f861f01924fcc39589a708ee1c7c1db833d13ad00ce014814301e23f7a005c01b0c4a006c00580168027089c037400b8076006c019800b00261aac30f8023008213143db855c8083002429b403b803600cc0058013024216242ad40138d560aec083400b8036187c022800b003600ec258846f0d56004c027403b807600cc00d86ab0e26187c01180090142012433b8661083e089c00980c500822314057812906da046c3db85588083012433b801b0d56028400980c5002e1b0402280230842187c11380410cc201fc0198009063a167402987b70ab21b4c09480291e9a0144245805880a7131429b40498142006c35587130ce2019a022c625003501062c8897e807700cc00d86ab1ca100ce00d86ab0caa01a41448033059e406c31e82931bc20452019c01b0d560a243468c7f00361aac144833b0036187c11386ab239a0a9c312807f0512008c004940500660ce4014800f156e2aec55f8ac30c222b0201ac2b3056202ca00dc0450046002400d808d007601d401a403ba8021954046804500460a2431384a9280a0a3401d8066803702440118101010e16f400d80490006040ca2480408037008c08085bd008a006c06380ab011e128c04a808904a2035c084805300aa00a403986d680ab158418d86d30a92019c389802e80a71b5436c864705f1011601180450c42012400480b6808b03fc001802302024abc0488041815600a499d40238012184c0c8832d0c36186411380ff00520c3c29e8141229d002ea1a83bc801300240118041095a014c005841b1825002e002800b008a014c14f80410006021c04b85bb013603fc14d40538016011402980e8808b002c01480450129014e0118009008223d400580050006021c2dd824d267a206c323865b02021a942f783b100fe0ff440180ff045d0116005800500060104043809f0089011e10e922d00a9011602280410016021c0028003299e002c059404580160014001821d004650f4004804111ea021c00c86b30666279caad80dd045202bc07c933d0c8e196c04e82cb055e1034401806501c24c22011c00b000a000c02080870b76008c004802f01b6038c07280df017a011c00c8044808f130ca5480e68083008c004802f00160014001804101c6037c2d280e50986039c10e822b00161ac40808e0f0ef64fa2011c009086a008c00d955b008e19540ee828918fe172a023c009005e002c04380230036011c36a8561000a000c37d8088808f002c004802f010e008c3238005000625040444023801200bc00580050006008c323865b0caa040404385b908225354412880b10ba01fc4c3852d0ac21b4c3668dd3008e12f45c688dd027d008e0048435001600140118087280205f44a540238016008c35880fd1baa0d24755402380161b5c01180fd1baa0d0c75540238dae10d43148009085e556c017800b000a186c001807f06ea104421a822701fe4564992873f102a008c8ae87cf073a524402983d31ca9042e073888d0179000e0018b66808f000c02340b7800602da03bc00300ed042600187c680d7000c03541038006183a080c00316d903fe001813881ef000c6bb40f58006316a077c0031c5103b6001889e81d7000c66e40e980063102073c00318f903960018bb881c7000c61240df8006353206dc0031311035e0018a1281ab000c53940cf80062892066c003181d032e0018bfc818f000c47340c380062fa2060c0031ab502fe0018cee817b000c66640b980062e8a059c00318cd02c60018c5c815b000c52c40ab80062c22054c0031559029e0018b2c8147000c5e8409980062d2204bc003170d02560018ac68127000c51f409180062b82047c00315ed022e0018a8c8113000c59d408780062dc2040c4c5005d01961fe880280071b8400180650102001469e4081800634aa03cd155005d01d600a862680cb1b7404480cf10861df400c80030ba201945d280bb26762e22032c10b0112019400c80cf1086105c3b4880f0006174405d812b15be46f42ed84ad18b20dc422d946b0eb5019604480cf1086203c00185d1026a502a02fc557005d01763d2802e808f13a48b384bd0d1200bc0c886d90dae2db42b08647173d00968f391e10a864322005c029002e14bc02e853300be0094005807f022e4f6c85386c101e24192012c0170a66017c005807f0a5e1b040238029110203c4012405f802e017c299852f0cd5017e00b86c100ba002c299807f0a5e1ecc02f86192255017e014814301e227d202ec6ab0db24374005c00b002d)) (q (ReplayFast.packedGroup 5 0x2e001810f000a01e40048657002e1b04014800b020a187c0f8822703a200b2005c0030016005c36080050cea24c403889d68017000c00b86c10c3200ac0048675069a4e1414b800a800b0024001810f002e001469785310c32503c1e1865d0d8200a400f81050cea4bdc12d882d001f003c69c40058006005c2988619281e0f0c32e86c10052007c00293dd0486002e001801700521b040008619021e140c30f866f044e00dc69a8603007217ac00940058006005c360853100521864a0783c3003e043c30f8675044e24c4038802302923c9402e80690016047401b8005134100b602c8ee3017615944c8401b8c32000a00cc62500050016020857100ad000e0048e13000e000c04380290122011c04a400380aa144c00c8e13000e0154002875b0fe603fc124840d005e000c03180a70162033404b80cb0126014c446802d0889000e002800300761e043bd88130f1a176c00d810b0181006602f8e130032030c2b88097000e00a403040199c26001402f84c3000e015400c861b0fe6170c07f840d0d6a00d4031877b253e44242a680a9032602fa01ac4c30162033404980cb0ae20c5200cce13000a000c02f84c3000e021c07f8019016203340498571032653349474019800a000c2dd8047003201ac01a92dd00c5011e00280470005017e70980a301d600ec074800500060874003855f0f061cec045819311ae06d40d8822101bd01560048055000a384a02dc08100bd015607f80090202000c2dc85d5102e1e140488063000e384a01dc08901320154002800701fe142c25f809101ae135c16187e905621e1401d82c480b3393c82181651f5d013e0258e3f1fc101161138029008a3994722848b00c9009e17b805a804b016401280490a11007e033804e803b005c3608029021e193c3798f4d110202147c080d300f64b2c1a680c50192007c00e819f09da1d7c7228081001e28842458f49004d01b602c8509009647c4865854323d501a65a285711755019e0338e7b0096477a033c051009239f2031c0290589013e8f18e81009e47b202cc05923e9018606780b91752028a00acdef009e3f82003c0f1021e001c0368009002a1a5c00280ff044e03dc7894007800e0d1c6ea4007821e03f4002810f044e03fc1878003002a018c00d80770d6a01842ed8815102e1f3c3b785c3021e0014001801b002a002434b8087000e0294222826f0c563c6a00ac10f000a0054256806903de229c387806680d3043c256812d0702005400285b327b6019e0338015021e00141a2933d00c2189a033c029008603fc1138065a292393c025914c80c7038c09980d480c3194c0308133000d) (q (ReplayFast.packedGroup 4 0x50c01480150065002600180090016005c2818001023a003c36f8b35160626446388a0a801f00240058a1516160acc001800b002e140c00080bb05862cf2006c0030002187c1cc84ad0006000401e400b8032000c00b86c1000600040a180170a6e001c014800d1fbe002c000921e801b000c0008143002e14dc003802900160e6430a8add29ae2b540208fe08017000c00c8001002e050c29b8029000e12b402180fb0c323f941c980059bde012c7f040018006005c3608003002e0014298810f0036535c000804d26ea051c1ac844d018a00a40048997010601b402d4001803600a40018005002e000426f810f0012187c11386bf0cea002c1a68c7f001d002e0018017000a000496284e509be043c6978105067a07c4008811503a2009a000c00b0006001400b85312a6e00a430c94d706b6187c113800909ca137c08786bf008a238c9f6820b0002059c1a48df300b23b8c02780d1132202ec6ed856d1bae09dc13481228017000c30c8005007e005c00686af0a6254dc27284df021e187c0228d2f0022002c19e814c8017000c10582270d5e00a434982b9024e4cc4016805c800b000c00b8531000a00740018017000a4cbc2988eba800b000c00280790c32005c3608531021e00a400486570016007c38783c5078603640188f050049) (ReplayFast.packedGroup 2 0x6005c36080030002005c002800710e9001600180290002050c00d80170032002c0048def1fca001401f802b1fbe01247f2400baa6e182404292cb1fbe3f94064802100a20f047f0400980064cb400686190c3e00043868009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34791 : (runProg 6 (evenMask 217) (s34791,get4 s34791 0) p34791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h94 h96 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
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
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s34791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,Z7153,(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R (R (R (R Z4907 u20 20) u78 78) u84 84) u93 93),Z7763,(R u65 Z840 65)⟩,⟨(R u116 Z1860 116),(R (R Z5328 u90 90) u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2649 116),Z6748,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4080 u78 78),Z7267,(R Z190 u84 84)⟩,⟨(R u7 Z1145 7),(R Z5017 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z5464 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),Z6843,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4238 u86 86),Z7428,(R u71 Z367 71)⟩,⟨Z1393,(R (R (R Z5107 u20 20) u84 84) u93 93),Z1393,Z1393⟩,⟨Z2213,Z5662,Z2213,Z2213⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z562 12),Z4524,Z7601,(R u12 Z562 12)⟩,⟨Z1743,(R (R Z5200 u86 86) u90 90),Z1743,Z1743⟩,⟨Z2431,(R Z5790 u107 107),Z2431,Z2431⟩,⟨Z3568,Z7058,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3801,Z7182,(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R (R Z4930 u78 78) u86 86),Z7814,(R Z887 u20 20)⟩,⟨Z1902,(R Z5362 u90 90),Z1902,Z1902⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6766,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z264,(R Z4114 u78 78),Z7297,Z264⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5041 u78 78),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2061,Z5488,Z2061,Z2061⟩,⟨(R u57 Z3030 57),Z6865,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4279 u90 90) u107 107),Z7469,(R u65 Z424 65)⟩,⟨(R Z1574 u32 32),(R (R Z5138 u20 20) u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u12 Z2257 12),Z5680,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,Z6963,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u78 78),Z4576,Z7643,(R Z647 u78 78)⟩,⟨Z1763,(R (R Z5231 u86 86) u93 93),Z1763,Z1763⟩,⟨(R u64 Z2464 64),Z5817,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3613,Z7077,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7204,(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R (R Z4951 u78 78) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1946 u46 46),(R (R Z5388 u90 90) u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6787,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4144 u20 20) u84 84),Z7334,(R u71 Z318 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R (R Z5067 u20 20) u84 84) u86 86),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z5526 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3117 116),Z6891,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4350,Z7512,(R (R Z488 u76 76) u78 78)⟩,⟨(R u96 Z1638 96),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨Z3470,Z6996,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z714 7),(R Z4620 u107 107),Z7691,(R u7 Z714 7)⟩,⟨Z1814,(R Z5270 u86 86),Z1814,Z1814⟩,⟨(R u121 Z2538 121),Z5862,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3665,Z7099,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z87,Z3942,Z7242,Z87⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4994 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u7 Z1984 7),(R Z5421 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2860 120),Z6810,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4176 u20 20) u84 84),Z7385,(R u7 Z335 7)⟩,⟨Z1374,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1374,Z1374⟩,⟨Z2166,(R Z5570 u93 93),Z2166,Z2166⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6911,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4419 u93 93),Z7548,(R Z545 u107 107)⟩,⟨(R u65 Z1692 65),(R (R Z5177 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,(R Z5755 u107 107),Z2401,Z2401⟩,⟨Z3521,Z7040,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),Z4686,Z7742,(R u71 Z751 71)⟩,⟨(R Z1842 u52 52),(R Z5303 u86 86),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2602 116),Z6731,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3708,Z7130,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,Z7160,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4913 u20 20) u78 78) u84 84),Z7770,(R u65 Z849 65)⟩,⟨(R u116 Z1864 116),(R (R Z5332 u90 90) u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2656,Z6752,Z2656,Z2656⟩⟩,⟨⟨Z194,(R (R Z4086 u78 78) u107 107),Z7274,Z194⟩,⟨(R u71 Z1158 71),(R (R Z5022 u78 78) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2031,Z5469,Z2031,Z2031⟩,⟨(R u121 Z2956 121),Z6848,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z386,(R Z4248 u86 86),Z7445,Z386⟩,⟨(R u12 Z1404 12),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2245,Z5666,Z2245,Z2245⟩,⟨Z3373,Z6939,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z566 12),Z4545,Z7607,(R u12 Z566 12)⟩,⟨Z1750,(R (R Z5207 u86 86) u90 90),Z1750,Z1750⟩,⟨Z2443,(R Z5798 u107 107),Z2443,Z2443⟩,⟨Z3574,Z7062,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,Z7188,(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4937 u78 78) u90 90),Z7827,(R (R Z913 u84 84) u86 86)⟩,⟨Z1914,(R (R Z5373 u90 90) u107 107),Z1914,Z1914⟩,⟨Z2719,Z6772,Z2719,Z2719⟩⟩,⟨⟨Z269,(R Z4120 u78 78),Z7301,Z269⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),(R Z5052 u78 78),(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R u120 Z2068 120),Z5494,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3034 57),Z6870,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4306 u90 90),Z7474,(R u65 Z431 65)⟩,⟨(R u96 Z1584 96),(R (R Z5143 u20 20) u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u12 Z2261 12),Z5685,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3433,Z6973,Z3433,Z3433⟩⟩,⟨⟨Z653,Z4586,Z7649,Z653⟩,⟨Z1767,(R Z5248 u86 86),Z1767,Z1767⟩,⟨Z2487,Z5833,Z2487,Z2487⟩,⟨Z3641,Z7082,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,Z7217,(R u1 Z44 1)⟩,⟨Z1023,(R Z4956 u78 78),Z1023,Z1023⟩,⟨Z1951,(R Z5395 u90 90),Z1951,Z1951⟩,⟨Z2836,Z6793,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7354,(R u71 Z322 71)⟩,⟨Z1346,(R (R (R Z5072 u20 20) u84 84) u86 86),Z1346,Z1346⟩,⟨(R u121 Z2119 121),(R Z5531 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3221 64),Z6895,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4368,Z7524,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,Z7001,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z722 7),Z4636,Z7696,(R u7 Z722 7)⟩,⟨Z1818,(R Z5276 u86 86),Z1818,Z1818⟩,⟨(R u121 Z2547 121),Z6713,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z7107,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4052 u20 20) u78 78) u84 84),Z7250,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z4998 u78 78),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z5430 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2868,Z6814,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4186 u20 20) u84 84),Z7400,(R u7 Z339 7)⟩,⟨Z1378,(R (R Z5091 u20 20) u84 84),Z1378,Z1378⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5575 u93 93),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z550 12),Z4476,Z7575,(R u12 Z550 12)⟩,⟨(R u65 Z1700 65),(R (R Z5182 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2407,Z5766,Z2407,Z2407⟩,⟨Z3528,Z7044,Z3528,Z3528⟩⟩,⟨⟨Z773,Z4691,Z7747,Z773⟩,⟨(R u116 Z1847 116),(R Z5312 u86 86),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2629,Z6735,Z2629,Z2629⟩,⟨Z3715,Z7134,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,Z7167,(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R (R Z4917 u20 20) u78 78) u84 84),Z7782,(R u65 Z856 65)⟩,⟨Z1879,(R (R Z5339 u90 90) u93 93),Z1879,Z1879⟩,⟨Z2665,Z6756,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4091 u78 78),Z7280,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5029 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,(R Z5474 u107 107),Z2048,Z2048⟩,⟨(R u121 Z2963 121),Z6852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4258 u90 90) u93 93),Z7450,(R u1 Z396 1)⟩,⟨Z1461,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1461,Z1461⟩,⟨(R u12 Z2249 12),Z5671,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3380,Z6947,Z3380,Z3380⟩⟩,⟨⟨Z605,Z4552,Z7615,Z605⟩,⟨Z1755,(R (R Z5213 u86 86) u107 107),Z1755,Z1755⟩,⟨Z2451,(R Z5805 u107 107),Z2451,Z2451⟩,⟨Z3593,Z7068,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7192,(R u65 Z32 65)⟩,⟨Z917,(R (R Z4942 u78 78) u90 90),Z917,Z917⟩,⟨Z1922,(R Z5377 u90 90),Z1922,Z1922⟩,⟨(R (R Z2744 u54 54) u61 61),Z6776,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7308,(R (R Z294 u78 78) u86 86)⟩,⟨(R u57 Z1239 57),(R (R (R Z5058 u20 20) u84 84) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2072 120),Z5504,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3055 121),Z6880,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4314 u93 93),Z7480,(R u12 Z444 12)⟩,⟨(R u96 Z1589 96),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2282,Z5689,Z2282,Z2282⟩,⟨Z3446,Z6977,Z3446,Z3446⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4595 u107 107),Z7667,(R (R Z675 u30 30) u46 46)⟩,⟨Z1773,(R Z5253 u86 86),Z1773,Z1773⟩,⟨(R (R Z2503 u110 110) u128 128),Z5841,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3647,Z7088,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,Z7228,(R u65 Z64 65)⟩,⟨Z1032,(R Z4962 u78 78),Z1032,Z1032⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5401 u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2851,Z6798,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4162 u20 20) u84 84),Z7358,(R u71 Z327 71)⟩,⟨Z1358,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1358,Z1358⟩,⟨Z2136,(R Z5544 u93 93),Z2136,Z2136⟩,⟨Z3256,Z6900,Z3256,Z3256⟩⟩,⟨⟨(R u12 Z499 12),(R Z4391 u93 93),Z7528,(R u12 Z499 12)⟩,⟨(R u1 Z1663 1),(R (R Z5167 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2334,Z5736,Z2334,Z2334⟩,⟨Z3495,Z7012,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z736 71),Z4648,Z7718,(R u71 Z736 71)⟩,⟨Z1823,(R (R Z5283 u86 86) u107 107),Z1823,Z1823⟩,⟨Z2560,Z6717,Z2560,Z2560⟩,⟨Z3679,Z7113,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4059 u78 78) u90 90),Z7254,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5005 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z5446,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6826,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4199 u86 86) u93 93),Z7405,(R u7 Z343 7)⟩,⟨Z1385,(R (R Z5095 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2194,Z5653,Z2194,Z2194⟩,⟨Z3325,Z6922,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z554 12),Z4486,Z7589,(R u12 Z554 12)⟩,⟨Z1712,(R (R Z5188 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2413,Z5770,Z2413,Z2413⟩,⟨Z3545,Z7048,Z3545,Z3545⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4719,Z7751,(R (R Z806 u76 76) u78 78)⟩,⟨Z1851,(R Z5317 u90 90),Z1851,Z1851⟩,⟨(R Z2635 u52 52),Z6739,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3721,Z7142,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,Z7176,(R u65 Z19 65)⟩,⟨Z871,(R (R Z4922 u78 78) u86 86),Z7802,Z871⟩,⟨Z1897,(R Z5356 u90 90),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6760,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4098 u78 78),Z7289,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5036 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2055 u56 56),(R Z5480 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),Z6859,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4272 u90 90),Z7458,(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5133 u20 20) u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2253,(R Z5675 u107 107),Z2253,Z2253⟩,⟨Z3386,Z6955,Z3386,Z3386⟩⟩,⟨⟨Z621,Z4560,Z7633,Z621⟩,⟨Z1759,(R (R Z5223 u86 86) u93 93),Z1759,Z1759⟩,⟨Z2459,(R Z5810 u107 107),Z2459,Z2459⟩,⟨Z3608,Z7073,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,Z7197,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R Z4946 u78 78) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,(R (R Z5382 u90 90) u107 107),Z1928,Z1928⟩,⟨Z2761,Z6783,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4135 u20 20) u84 84) u93 93),Z7322,(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5063 u20 20) u84 84) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2076 120),(R Z5522 u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3071,Z6887,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z455 12),Z4330,Z7502,(R u12 Z455 12)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5152 u20 20) u84 84),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5694,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3454,Z6988,Z3454,Z3454⟩⟩,⟨⟨Z705,(R Z4614 u107 107),Z7674,Z705⟩,⟨Z1790,(R Z5266 u86 86),Z1790,Z1790⟩,⟨(R u57 Z2509 57),Z5846,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7092,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3903 u20 20) u84 84),Z7234,(R u65 Z68 65)⟩,⟨Z1049,(R (R Z4977 u78 78) u93 93),Z1049,Z1049⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5411 u90 90),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u120 Z2855 120),Z6802,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4167 u20 20) u84 84),Z7377,(R u71 Z331 71)⟩,⟨Z1369,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1369,Z1369⟩,⟨(R Z2160 u58 58),(R (R Z5553 u93 93) u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6905,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4414 u93 93),Z7540,(R Z540 u76 76)⟩,⟨(R u1 Z1674 1),(R (R Z5172 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5749,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3503,Z7026,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z745 71),Z4667,Z7737,(R u71 Z745 71)⟩,⟨Z1831,(R Z5294 u86 86),Z1831,Z1831⟩,⟨(R (R Z2585 u54 54) u58 58),Z6723,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3692,Z7122,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4068 u78 78) u93 93),Z7262,(R u12 Z159 12)⟩,⟨(R u7 Z1137 7),(R Z5013 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z5450,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2939 57),Z6839,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4221 u86 86),Z7413,(R u71 Z363 71)⟩,⟨Z1389,(R (R Z5101 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2207,Z5657,Z2207,Z2207⟩,⟨Z3339,Z6926,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z558 12),Z4514,Z7593,(R u12 Z558 12)⟩,⟨Z1729,(R (R Z5196 u86 86) u90 90),Z1729,Z1729⟩,⟨Z2425,Z5781,Z2425,Z2425⟩,⟨Z3550,Z7054,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),Z4732,Z7756,(R u1 Z823 1)⟩,⟨(R u116 Z1856 116),(R Z5322 u90 90),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2644 116),Z6743,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3735,Z7148,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,Z7154,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4909 u20 20) u78 78) u84 84),Z7765,(R u65 Z843 65)⟩,⟨(R u116 Z1861 116),(R (R Z5329 u90 90) u93 93),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2651,Z6749,Z2651,Z2651⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4082 u78 78),Z7268,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5019 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z5465,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6844,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4240 u86 86),Z7431,(R u71 Z368 71)⟩,⟨Z1394,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1394,Z1394⟩,⟨Z2242,(R Z5663 u107 107),Z2242,Z2242⟩,⟨Z3357,Z6936,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z563 12),Z4528,Z7602,(R u12 Z563 12)⟩,⟨Z1744,(R (R Z5201 u86 86) u90 90),Z1744,Z1744⟩,⟨Z2435,(R Z5794 u107 107),Z2435,Z2435⟩,⟨Z3569,Z7059,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,Z7183,(R u65 Z25 65)⟩,⟨Z889,(R (R Z4933 u78 78) u86 86),Z7818,Z889⟩,⟨Z1903,(R Z5367 u90 90),Z1903,Z1903⟩,⟨(R u116 Z2706 116),Z6767,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z266,(R Z4115 u78 78),Z7298,Z266⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5045 u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2062 120),Z5490,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3031 57),Z6866,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4283 u90 90),Z7470,(R u65 Z427 65)⟩,⟨(R Z1577 u32 32),(R (R (R Z5139 u20 20) u84 84) u107 107),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u12 Z2258 12),Z5681,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3427,Z6965,Z3427,Z3427⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4582,Z7645,(R (R Z649 u78 78) u93 93)⟩,⟨Z1764,(R (R Z5233 u86 86) u93 93),Z1764,Z1764⟩,⟨Z2472,Z5821,Z2472,Z2472⟩,⟨Z3620,Z7078,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7205,(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z4952 u78 78) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5389 u90 90) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6788,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4148 u20 20) u84 84),Z7337,(R u71 Z319 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5068 u20 20) u84 84) u86 86),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R Z5527 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6892,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4354,Z7514,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1640 96),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2310,Z5703,Z2310,Z2310⟩,⟨Z3471,Z6997,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z716 7),Z4623,Z7692,(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),(R Z5271 u86 86),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2541 121),Z5865,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3666,Z7101,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z88,Z3946,Z7244,Z88⟩,⟨Z1077,(R Z4995 u78 78),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R Z5424 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,Z6811,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4182 u20 20) u84 84),Z7387,(R u7 Z336 7)⟩,⟨Z1375,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1375,Z1375⟩,⟨Z2171,(R Z5571 u93 93),Z2171,Z2171⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z6912,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4420 u93 93),Z7568,(R u12 Z547 12)⟩,⟨(R u65 Z1694 65),(R (R Z5178 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2402,(R Z5757 u107 107),Z2402,Z2402⟩,⟨Z3522,Z7041,Z3522,Z3522⟩⟩,⟨⟨Z758,Z4687,Z7743,Z758⟩,⟨(R Z1843 u52 52),(R Z5306 u86 86),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6732,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3710,Z7131,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7162,(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4914 u20 20) u78 78) u84 84),Z7772,(R u65 Z851 65)⟩,⟨Z1866,(R (R Z5333 u90 90) u93 93),Z1866,Z1866⟩,⟨Z2657,Z6753,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4087 u78 78) u107 107),Z7275,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5025 u78 78) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z5471,Z2035,Z2035⟩,⟨(R u121 Z2957 121),Z6849,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R Z4252 u86 86),Z7446,Z387⟩,⟨(R u12 Z1410 12),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u12 Z2246 12),Z5667,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3375,Z6940,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z569 12),Z4546,Z7612,(R u12 Z569 12)⟩,⟨Z1751,(R (R Z5208 u86 86) u93 93),Z1751,Z1751⟩,⟨(R Z2448 u107 107),(R Z5800 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3579,Z7063,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,Z7189,(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4938 u78 78) u90 90) u93 93),Z7829,(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,(R Z5374 u90 90),Z1919,Z1919⟩,⟨Z2735,Z6773,Z2735,Z2735⟩⟩,⟨⟨Z270,(R (R (R Z4123 u20 20) u84 84) u86 86),Z7302,Z270⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5053 u78 78),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2069,Z5497,Z2069,Z2069⟩,⟨(R u121 Z3045 121),Z6871,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,(R Z4307 u90 90),Z7475,Z436⟩,⟨(R u96 Z1585 96),(R (R Z5144 u20 20) u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u12 Z2262 12),Z5686,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3437,Z6974,Z3437,Z3437⟩⟩,⟨⟨Z654,Z4588,Z7654,Z654⟩,⟨Z1768,(R (R Z5249 u86 86) u107 107),Z1768,Z1768⟩,⟨Z2489,Z5837,Z2489,Z2489⟩,⟨Z3642,Z7083,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,Z7221,(R u1 Z45 1)⟩,⟨Z1024,(R Z4958 u78 78),Z1024,Z1024⟩,⟨Z1954,(R Z5396 u90 90),Z1954,Z1954⟩,⟨(R Z2848 u56 56),Z6794,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7355,(R u71 Z324 71)⟩,⟨Z1347,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1347,Z1347⟩,⟨(R u121 Z2126 121),(R Z5536 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z6896,Z3231,Z3231⟩⟩,⟨⟨Z493,(R Z4374 u93 93),Z7525,Z493⟩,⟨(R u96 Z1649 96),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5716,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,Z7003,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),Z4642,Z7699,(R u7 Z723 7)⟩,⟨Z1819,(R (R Z5277 u86 86) u107 107),Z1819,Z1819⟩,⟨(R u121 Z2550 121),Z6714,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3674,Z7108,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4054 u78 78) u86 86),Z7251,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5000 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z5443,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2869,Z6818,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4187 u20 20) u84 84),Z7401,(R u7 Z340 7)⟩,⟨Z1379,(R (R Z5092 u20 20) u84 84),Z1379,Z1379⟩,⟨(R Z2186 u122 122),(R Z5579 u93 93),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z551 12),(R Z4478 u107 107),Z7578,(R u12 Z551 12)⟩,⟨(R u65 Z1701 65),(R (R Z5183 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2408,Z5767,Z2408,Z2408⟩,⟨Z3530,Z7045,Z3530,Z3530⟩⟩,⟨⟨(R Z782 u32 32),Z4702,Z7748,(R Z782 u32 32)⟩,⟨Z1848,(R (R Z5313 u90 90) u93 93),Z1848,Z1848⟩,⟨Z2632,Z6736,Z2632,Z2632⟩,⟨Z3716,Z7136,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,Z7173,(R u1 Z16 1)⟩,⟨Z859,(R (R (R Z4919 u20 20) u78 78) u84 84),Z7784,Z859⟩,⟨Z1893,(R Z5352 u90 90),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6757,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4092 u78 78),Z7282,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5030 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z5475 u107 107),Z2052,Z2052⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6856,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4259 u90 90) u93 93),Z7452,(R u1 Z398 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5130 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2250,(R Z5672 u107 107),Z2250,Z2250⟩,⟨Z3382,Z6949,Z3382,Z3382⟩⟩,⟨⟨Z609,(R Z4554 u107 107),Z7618,Z609⟩,⟨Z1756,(R Z5214 u86 86),Z1756,Z1756⟩,⟨(R Z2452 u107 107),(R Z5806 u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3594,Z7070,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,Z7194,(R u65 Z33 65)⟩,⟨Z932,(R (R (R Z4943 u78 78) u90 90) u107 107),Z932,Z932⟩,⟨Z1923,(R Z5378 u90 90),Z1923,Z1923⟩,⟨(R Z2745 u61 61),Z6779,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4128 u20 20) u84 84) u90 90),Z7309,(R Z295 u78 78)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5059 u20 20) u84 84) u86 86) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2073 120),Z5505,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3057 121),Z6884,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4315 u93 93),Z7487,(R u12 Z452 12)⟩,⟨Z1597,(R (R Z5149 u20 20) u84 84),Z1597,Z1597⟩,⟨Z2285,Z5691,Z2285,Z2285⟩,⟨Z3447,Z6978,Z3447,Z3447⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4596 u107 107),Z7669,(R (R Z676 u30 30) u46 46)⟩,⟨Z1777,(R Z5254 u86 86),Z1777,Z1777⟩,⟨(R (R Z2504 u110 110) u128 128),Z5842,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3649,Z7089,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,Z7229,(R u65 Z65 65)⟩,⟨Z1044,(R (R Z4967 u78 78) u93 93),Z1044,Z1044⟩,⟨(R Z1972 u110 110),(R Z5402 u90 90),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2852 120),Z6799,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4163 u20 20) u84 84),Z7359,(R u71 Z328 71)⟩,⟨Z1361,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1361,Z1361⟩,⟨Z2151,(R Z5549 u93 93),Z2151,Z2151⟩,⟨Z3257,Z6901,Z3257,Z3257⟩⟩,⟨⟨(R u12 Z500 12),(R Z4399 u93 93),Z7530,(R u12 Z500 12)⟩,⟨(R u1 Z1666 1),(R (R Z5168 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2336,Z5741,Z2336,Z2336⟩,⟨Z3498,Z7016,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z739 71),Z4651,Z7719,(R u71 Z739 71)⟩,⟨Z1825,(R (R Z5284 u86 86) u107 107),Z1825,Z1825⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6719,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3689,Z7114,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4060 u78 78) u90 90),Z7256,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5010 u78 78),Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5447,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2914 120),Z6829,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4216 u86 86),Z7406,(R u7 Z344 7)⟩,⟨Z1386,(R (R Z5096 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2196,(R Z5654 u107 107),Z2196,Z2196⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z555 12),Z4488,Z7590,(R u12 Z555 12)⟩,⟨Z1723,(R (R Z5189 u20 20) u84 84),Z1723,Z1723⟩,⟨Z2415,Z5772,Z2415,Z2415⟩,⟨Z3546,Z7049,Z3546,Z3546⟩⟩,⟨⟨Z811,Z4720,Z7753,Z811⟩,⟨(R u116 Z1852 116),(R (R Z5318 u90 90) u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2640 116),Z6740,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3722,Z7145,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,Z7178,(R u65 Z20 65)⟩,⟨Z873,(R (R Z4925 u78 78) u86 86),Z7804,Z873⟩,⟨Z1898,(R Z5357 u90 90),Z1898,Z1898⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6761,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z247,(R Z4100 u78 78),Z7293,Z247⟩,⟨(R u71 Z1175 71),(R Z5037 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,Z5481,Z2057,Z2057⟩,⟨(R u57 Z3021 57),Z6860,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4274 u90 90),Z7461,(R u65 Z418 65)⟩,⟨Z1553,(R (R Z5134 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2254,(R Z5676 u107 107),Z2254,Z2254⟩,⟨Z3388,Z6958,Z3388,Z3388⟩⟩,⟨⟨Z623,Z4564,Z7636,Z623⟩,⟨Z1760,(R (R Z5224 u86 86) u93 93),Z1760,Z1760⟩,⟨Z2461,(R Z5812 u107 107),Z2461,Z2461⟩,⟨Z3609,Z7074,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,Z7198,(R u1 Z37 1)⟩,⟨(R Z942 u20 20),(R (R Z4947 u78 78) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,(R (R Z5383 u90 90) u107 107),Z1931,Z1931⟩,⟨Z2764,Z6784,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4136 u20 20) u84 84) u93 93),Z7326,(R u7 Z306 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R (R Z5064 u20 20) u84 84) u86 86) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2078,(R (R Z5523 u93 93) u107 107),Z2078,Z2078⟩,⟨(R u64 Z3090 64),Z6888,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4335 u107 107),Z7504,(R u12 Z456 12)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R (R Z5155 u20 20) u84 84),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5696,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3456,Z6993,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R Z4616 u107 107),Z7675,(R u7 Z707 7)⟩,⟨Z1791,(R Z5267 u86 86),Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z5848,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z7095,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3911 u90 90),Z7235,(R u65 Z69 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4978 u78 78) u93 93),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5413 u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u120 Z2856 120),Z6803,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4168 u20 20) u84 84),Z7379,(R u71 Z332 71)⟩,⟨Z1370,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1370,Z1370⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5555 u93 93) u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6906,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4415 u93 93),Z7541,(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1675 1),(R (R Z5173 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5752,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3505,Z7037,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z746 71),Z4671,Z7738,(R u71 Z746 71)⟩,⟨Z1833,(R Z5296 u86 86),Z1833,Z1833⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6725,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3694,Z7123,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4074 u78 78),Z7264,(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R Z5014 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5452,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2940 57),Z6840,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4224 u86 86),Z7417,(R u71 Z364 71)⟩,⟨Z1390,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1390,Z1390⟩,⟨Z2209,Z5658,Z2209,Z2209⟩,⟨Z3341,Z6927,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z559 12),Z4516,Z7594,(R u12 Z559 12)⟩,⟨Z1734,(R (R Z5197 u86 86) u90 90),Z1734,Z1734⟩,⟨Z2426,Z5784,Z2426,Z2426⟩,⟨Z3563,Z7055,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z4904 u20 20) u78 78) u84 84) u86 86),Z7759,(R u1 Z825 1)⟩,⟨Z1857,(R Z5323 u90 90),Z1857,Z1857⟩,⟨(R u116 Z2645 116),Z6744,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3737,Z7149,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7155,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4911 u20 20) u78 78) u84 84),Z7767,(R u65 Z845 65)⟩,⟨Z1862,(R (R Z5330 u90 90) u93 93),Z1862,Z1862⟩,⟨Z2652,Z6750,Z2652,Z2652⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4083 u78 78),Z7271,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5020 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z5466,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6845,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4246 u86 86),Z7438,(R u71 Z369 71)⟩,⟨(R u12 Z1397 12),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2243,Z5664,Z2243,Z2243⟩,⟨Z3359,Z6937,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z564 12),Z4534,Z7604,(R u12 Z564 12)⟩,⟨Z1746,(R (R Z5202 u86 86) u90 90),Z1746,Z1746⟩,⟨Z2437,(R Z5796 u107 107),Z2437,Z2437⟩,⟨Z3570,Z7060,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,Z7184,(R u65 Z26 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4935 u78 78) u86 86),Z7820,(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1905,(R Z5371 u90 90),Z1905,Z1905⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6769,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z267,(R Z4116 u78 78),Z7299,Z267⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5047 u78 78),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u120 Z2064 120),Z5492,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3032 57),Z6868,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4288 u90 90),Z7471,(R u65 Z428 65)⟩,⟨(R Z1578 u32 32),(R (R Z5141 u20 20) u84 84),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2259,Z5682,Z2259,Z2259⟩,⟨Z3428,Z6968,Z3428,Z3428⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4583,Z7646,(R (R Z650 u78 78) u93 93)⟩,⟨Z1765,(R (R Z5234 u86 86) u93 93),Z1765,Z1765⟩,⟨(R u64 Z2474 64),Z5826,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3633,Z7079,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,Z7211,(R u1 Z42 1)⟩,⟨(R Z968 u84 84),(R Z4954 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5390 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z6789,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4150 u20 20) u84 84),Z7340,(R u71 Z320 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R (R Z5069 u20 20) u84 84) u86 86),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z5528 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z6893,Z3211,Z3211⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4356,Z7516,(R (R Z490 u76 76) u90 90)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2313,Z5704,Z2313,Z2313⟩,⟨Z3472,Z6998,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z719 7),Z4624,Z7693,(R u7 Z719 7)⟩,⟨(R Z1816 u107 107),(R Z5272 u86 86),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2542 121),Z5868,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,Z7102,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4049 u20 20) u78 78) u84 84),Z7245,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z4996 u78 78),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5427 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2865,Z6812,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4183 u20 20) u84 84),Z7398,(R u7 Z337 7)⟩,⟨Z1376,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1376,Z1376⟩,⟨Z2177,(R Z5572 u93 93),Z2177,Z2177⟩,⟨Z3317,Z6913,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z548 12),Z4472,Z7569,(R u12 Z548 12)⟩,⟨(R u65 Z1695 65),(R (R Z5179 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2404,(R Z5759 u107 107),Z2404,Z2404⟩,⟨Z3524,Z7042,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z759 12),Z4688,Z7744,(R u12 Z759 12)⟩,⟨Z1845,(R Z5308 u86 86),Z1845,Z1845⟩,⟨Z2613,Z6733,Z2613,Z2613⟩,⟨Z3712,Z7132,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,Z7163,(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4915 u20 20) u78 78) u84 84),Z7776,(R u65 Z853 65)⟩,⟨Z1871,(R (R Z5334 u90 90) u93 93),Z1871,Z1871⟩,⟨Z2658,Z6754,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4088 u78 78) u107 107),Z7277,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5027 u78 78) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,Z5472,Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z6850,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4254 u90 90),Z7447,(R u1 Z389 1)⟩,⟨(R u96 Z1427 96),(R (R Z5127 u20 20) u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2247,Z5668,Z2247,Z2247⟩,⟨Z3376,Z6941,Z3376,Z3376⟩⟩,⟨⟨(R u12 Z571 12),Z4547,Z7613,(R u12 Z571 12)⟩,⟨Z1752,(R Z5210 u86 86),Z1752,Z1752⟩,⟨(R Z2449 u107 107),(R Z5801 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3589,Z7064,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z7190,(R u65 Z30 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4940 u78 78) u90 90),Z7831,(R (R Z915 u86 86) u90 90)⟩,⟨Z1920,(R Z5375 u90 90),Z1920,Z1920⟩,⟨(R (R Z2740 u54 54) u61 61),Z6774,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R (R (R Z4124 u20 20) u84 84) u86 86),Z7303,Z271⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5056 u78 78),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u120 Z2070 120),Z5499,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3046 121),Z6874,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R Z4310 u90 90),Z7476,Z440⟩,⟨(R u96 Z1586 96),(R (R Z5146 u20 20) u84 84),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2279,Z5687,Z2279,Z2279⟩,⟨Z3441,Z6975,Z3441,Z3441⟩⟩,⟨⟨Z657,(R Z4592 u107 107),Z7661,Z657⟩,⟨Z1770,(R Z5250 u86 86),Z1770,Z1770⟩,⟨Z2498,Z5838,Z2498,Z2498⟩,⟨Z3644,Z7084,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,Z7223,(R u65 Z62 65)⟩,⟨Z1025,(R Z4959 u78 78),Z1025,Z1025⟩,⟨Z1957,(R Z5397 u90 90),Z1957,Z1957⟩,⟨(R Z2849 u56 56),Z6795,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4158 u20 20) u84 84),Z7356,(R u71 Z325 71)⟩,⟨Z1349,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1349,Z1349⟩,⟨(R u121 Z2128 121),(R Z5540 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3254,Z6897,Z3254,Z3254⟩⟩,⟨⟨(R u12 Z496 12),(R Z4383 u93 93),Z7526,(R u12 Z496 12)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z5165 u20 20) u84 84),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5723 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,Z7010,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z725 7),Z4643,Z7706,(R u7 Z725 7)⟩,⟨Z1820,(R (R Z5278 u86 86) u107 107),Z1820,Z1820⟩,⟨(R u121 Z2551 121),Z6715,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3675,Z7110,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4056 u78 78) u86 86),Z7252,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5001 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5444,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2877,Z6819,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4188 u20 20) u84 84),Z7403,(R u7 Z341 7)⟩,⟨Z1381,(R (R (R Z5093 u20 20) u84 84) u107 107),Z1381,Z1381⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5582 u93 93),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3322,Z6920,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z552 12),(R Z4480 u107 107),Z7582,(R u12 Z552 12)⟩,⟨(R u65 Z1703 65),(R (R Z5185 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2411,Z5768,Z2411,Z2411⟩,⟨Z3531,Z7046,Z3531,Z3531⟩⟩,⟨⟨(R u96 Z794 96),Z4706,Z7749,(R u96 Z794 96)⟩,⟨Z1849,(R Z5315 u90 90),Z1849,Z1849⟩,⟨Z2633,Z6737,Z2633,Z2633⟩,⟨Z3718,Z7139,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,Z7174,(R u1 Z17 1)⟩,⟨Z864,(R (R (R Z4920 u20 20) u78 78) u84 84),Z7798,Z864⟩,⟨Z1894,(R (R Z5354 u90 90) u107 107),Z1894,Z1894⟩,⟨(R u116 Z2694 116),Z6758,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4094 u78 78),Z7283,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5032 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),(R Z5477 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z401 1),(R Z4266 u90 90),Z7455,(R u1 Z401 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5131 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u12 Z2251 12),(R Z5673 u107 107),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3384,Z6951,Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4556 u107 107),Z7619,Z615⟩,⟨Z1757,(R Z5220 u86 86),Z1757,Z1757⟩,⟨(R Z2453 u107 107),(R Z5807 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3595,Z7071,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7195,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R (R Z4944 u78 78) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,(R Z5380 u90 90),Z1924,Z1924⟩,⟨Z2757,Z6780,Z2757,Z2757⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4130 u20 20) u84 84),Z7314,(R (R Z297 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R (R (R Z5061 u20 20) u84 84) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,Z5508,Z2074,Z2074⟩,⟨(R u121 Z3059 121),Z6885,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4322,Z7491,(R u12 Z453 12)⟩,⟨Z1598,(R (R Z5150 u20 20) u84 84),Z1598,Z1598⟩,⟨(R Z2289 u107 107),Z5692,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3449,Z6982,Z3449,Z3449⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4602 u107 107),Z7672,(R (R Z677 u30 30) u46 46)⟩,⟨Z1787,(R Z5256 u86 86),Z1787,Z1787⟩,⟨(R (R Z2506 u110 110) u128 128),Z5843,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3651,Z7090,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z7231,(R u65 Z66 65)⟩,⟨Z1046,(R (R Z4972 u78 78) u93 93),Z1046,Z1046⟩,⟨(R Z1973 u118 118),(R Z5403 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2853 120),Z6800,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4164 u20 20) u84 84),Z7364,(R u71 Z329 71)⟩,⟨Z1364,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1364,Z1364⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5550 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6902,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4407 u93 93),Z7533,(R u12 Z503 12)⟩,⟨(R u1 Z1669 1),(R (R Z5170 u20 20) u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2339,Z5745,Z2339,Z2339⟩,⟨Z3500,Z7018,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z740 71),Z4659,Z7734,(R u71 Z740 71)⟩,⟨Z1827,(R Z5285 u86 86),Z1827,Z1827⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6720,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3690,Z7118,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R Z4064 u78 78),Z7259,Z141⟩,⟨(R u7 Z1132 7),(R Z5011 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5448,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6833,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4218 u86 86) u107 107),Z7407,(R u71 Z361 71)⟩,⟨Z1387,(R (R Z5097 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2198,Z5655,Z2198,Z2198⟩,⟨Z3333,Z6924,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z556 12),Z4506,Z7591,(R u12 Z556 12)⟩,⟨Z1724,(R (R Z5192 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2418,Z5773,Z2418,Z2418⟩,⟨Z3547,Z7050,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),Z4730,Z7754,(R u1 Z814 1)⟩,⟨Z1853,(R Z5320 u90 90),Z1853,Z1853⟩,⟨(R u116 Z2642 116),Z6741,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3724,Z7146,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,Z7180,(R u65 Z21 65)⟩,⟨Z882,(R (R Z4926 u78 78) u86 86),Z7808,Z882⟩,⟨Z1899,(R Z5358 u90 90),Z1899,Z1899⟩,⟨(R u116 Z2700 116),Z6763,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z261,(R Z4108 u78 78),Z7294,Z261⟩,⟨Z1177,(R Z5038 u78 78),Z1177,Z1177⟩,⟨Z2058,Z5482,Z2058,Z2058⟩,⟨(R u57 Z3022 57),Z6863,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4275 u90 90),Z7463,(R u65 Z421 65)⟩,⟨Z1566,(R (R Z5136 u20 20) u84 84),Z1566,Z1566⟩,⟨(R u12 Z2255 12),(R Z5678 u107 107),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3390,Z6959,Z3390,Z3390⟩⟩,⟨⟨Z625,Z4566,Z7637,Z625⟩,⟨Z1761,(R (R Z5225 u86 86) u93 93),Z1761,Z1761⟩,⟨(R u64 Z2462 64),(R Z5813 u107 107),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3610,Z7075,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,Z7199,(R u1 Z38 1)⟩,⟨Z943,(R (R Z4948 u78 78) u90 90),Z943,Z943⟩,⟨Z1937,(R (R Z5384 u90 90) u107 107),Z1937,Z1937⟩,⟨(R (R Z2766 u118 118) u125 125),Z6785,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4142 u20 20) u84 84),Z7329,(R u7 Z309 7)⟩,⟨Z1302,(R (R (R Z5065 u20 20) u84 84) u86 86),Z1302,Z1302⟩,⟨Z2083,(R Z5524 u93 93),Z2083,Z2083⟩,⟨(R (R Z3095 u52 52) u58 58),Z6889,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨Z459,Z4340,Z7506,Z459⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5156 u20 20) u84 84),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5698,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3458,Z6994,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R Z4618 u107 107),Z7677,(R u7 Z710 7)⟩,⟨Z1797,(R (R Z5268 u86 86) u107 107),Z1797,Z1797⟩,⟨(R u57 Z2518 57),Z5852,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7096,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3931,Z7238,(R u65 Z70 65)⟩,⟨(R Z1072 u86 86),(R Z4991 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,(R Z5417 u90 90),Z1977,Z1977⟩,⟨(R u120 Z2858 120),Z6806,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4170 u20 20) u84 84),Z7383,(R u71 Z333 71)⟩,⟨Z1372,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1372,Z1372⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5557 u93 93) u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6907,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4416 u93 93),Z7546,(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1678 1),(R (R Z5174 u20 20) u84 84),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5753 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3506,Z7038,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z748 71),Z4672,Z7740,(R u71 Z748 71)⟩,⟨Z1836,(R Z5297 u86 86),Z1836,Z1836⟩,⟨(R u116 Z2589 116),Z6726,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3696,Z7124,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4076 u78 78),Z7265,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R Z5015 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5462,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6841,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4228 u86 86),Z7419,(R u71 Z365 71)⟩,⟨Z1391,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1391,Z1391⟩,⟨Z2210,Z5659,Z2210,Z2210⟩,⟨Z3351,Z6928,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z560 12),(R Z4518 u107 107),Z7596,(R u12 Z560 12)⟩,⟨Z1735,(R (R Z5198 u86 86) u90 90),Z1735,Z1735⟩,⟨Z2429,Z5788,Z2429,Z2429⟩,⟨Z3564,Z7056,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R (R Z4905 u20 20) u78 78) u84 84) u90 90),Z7760,(R u1 Z827 1)⟩,⟨(R u116 Z1858 116),(R Z5325 u90 90),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2646 116),Z6745,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3738,Z7151,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7158,(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R (R (R Z4912 u20 20) u78 78) u84 84) u107 107),Z7769,(R u65 Z847 65)⟩,⟨(R u116 Z1863 116),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2655,Z6751,Z2655,Z2655⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4084 u78 78),Z7273,(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5021 u78 78) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z5468,Z2030,Z2030⟩,⟨(R u121 Z2955 121),Z6847,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4247 u86 86),Z7440,(R u71 Z370 71)⟩,⟨Z1398,(R (R (R Z5111 u20 20) u84 84) u93 93),Z1398,Z1398⟩,⟨Z2244,Z5665,Z2244,Z2244⟩,⟨Z3372,Z6938,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z565 12),Z4540,Z7605,(R u12 Z565 12)⟩,⟨Z1749,(R (R Z5206 u86 86) u90 90),Z1749,Z1749⟩,⟨Z2441,(R Z5797 u107 107),Z2441,Z2441⟩,⟨Z3572,Z7061,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,Z7185,(R u65 Z27 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4936 u78 78) u86 86),Z7823,(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1911,(R Z5372 u90 90),Z1911,Z1911⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6770,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z268,(R Z4118 u78 78),Z7300,Z268⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5050 u78 78),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨Z2067,Z5493,Z2067,Z2067⟩,⟨(R u57 Z3033 57),Z6869,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u90 90),Z7473,(R u65 Z430 65)⟩,⟨Z1579,(R (R Z5142 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u12 Z2260 12),Z5683,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3430,Z6972,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),Z4584,Z7648,(R Z651 u93 93)⟩,⟨Z1766,(R Z5247 u86 86),Z1766,Z1766⟩,⟨Z2485,Z5828,Z2485,Z2485⟩,⟨Z3635,Z7081,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,Z7212,(R u1 Z43 1)⟩,⟨Z969,(R Z4955 u78 78),Z969,Z969⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5391 u90 90),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2825,Z6790,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4152 u20 20) u84 84),Z7347,(R u71 Z321 71)⟩,⟨Z1341,(R (R (R Z5071 u20 20) u84 84) u86 86),Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z5530 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3220 64),Z6894,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4362,Z7518,(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5707,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3473,Z7000,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z720 7),Z4627,Z7694,(R u7 Z720 7)⟩,⟨(R Z1817 u107 107),(R Z5275 u86 86),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2544 121),Z5871,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,Z7106,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4051 u20 20) u78 78) u84 84),Z7249,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z4997 u78 78),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5429 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2866,Z6813,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4184 u20 20) u84 84),Z7399,(R u7 Z338 7)⟩,⟨Z1377,(R (R Z5090 u20 20) u84 84),Z1377,Z1377⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5573 u93 93),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3318,Z6914,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z549 12),Z4474,Z7572,(R u12 Z549 12)⟩,⟨(R u65 Z1698 65),(R (R Z5181 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2406,(R Z5760 u107 107),Z2406,Z2406⟩,⟨Z3527,Z7043,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z771 12),Z4690,Z7745,(R u12 Z771 12)⟩,⟨Z1846,(R Z5309 u86 86),Z1846,Z1846⟩,⟨Z2626,Z6734,Z2626,Z2626⟩,⟨Z3713,Z7133,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,Z7164,(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4916 u20 20) u78 78) u84 84),Z7778,(R u65 Z854 65)⟩,⟨Z1873,(R (R Z5338 u90 90) u93 93),Z1873,Z1873⟩,⟨Z2659,Z6755,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4090 u78 78),Z7278,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5028 u78 78) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2043,(R Z5473 u107 107),Z2043,Z2043⟩,⟨(R u121 Z2962 121),Z6851,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4255 u90 90),Z7449,(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5128 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2248,Z5670,Z2248,Z2248⟩,⟨Z3378,Z6942,Z3378,Z3378⟩⟩,⟨⟨Z599,Z4548,Z7614,Z599⟩,⟨Z1753,(R Z5212 u86 86),Z1753,Z1753⟩,⟨(R Z2450 u107 107),(R Z5802 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3591,Z7065,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z7191,(R u65 Z31 65)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R (R Z4941 u78 78) u90 90),Z7834,(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1921,(R Z5376 u90 90),Z1921,Z1921⟩,⟨(R (R Z2741 u54 54) u61 61),Z6775,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z286,(R (R (R Z4126 u20 20) u84 84) u90 90),Z7304,Z286⟩,⟨Z1235,(R (R (R (R Z5057 u20 20) u84 84) u86 86) u90 90),Z1235,Z1235⟩,⟨Z2071,Z5501,Z2071,Z2071⟩,⟨(R u121 Z3048 121),Z6878,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4311 u90 90),Z7479,(R u12 Z443 12)⟩,⟨(R u96 Z1588 96),(R (R Z5147 u20 20) u84 84),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2280,Z5688,Z2280,Z2280⟩,⟨Z3443,Z6976,Z3443,Z3443⟩⟩,⟨⟨Z663,(R Z4594 u107 107),Z7662,Z663⟩,⟨Z1771,(R Z5251 u86 86),Z1771,Z1771⟩,⟨(R (R Z2501 u110 110) u128 128),Z5839,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3645,Z7085,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7227,(R u65 Z63 65)⟩,⟨Z1028,(R Z4961 u78 78),Z1028,Z1028⟩,⟨Z1963,(R Z5398 u90 90),Z1963,Z1963⟩,⟨(R Z2850 u56 56),Z6796,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4160 u20 20) u84 84),Z7357,(R u71 Z326 71)⟩,⟨Z1355,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1355,Z1355⟩,⟨(R Z2131 u107 107),(R (R Z5542 u93 93) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3255,Z6898,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4388 u93 93) u107 107),Z7527,(R u12 Z497 12)⟩,⟨Z1659,(R (R Z5166 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2332,(R Z5724 u107 107),Z2332,Z2332⟩,⟨Z3491,Z7011,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z733 71),Z4644,Z7717,(R u71 Z733 71)⟩,⟨Z1822,(R (R Z5280 u86 86) u107 107),Z1822,Z1822⟩,⟨Z2556,Z6716,Z2556,Z2556⟩,⟨Z3677,Z7112,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4058 u78 78) u90 90),Z7253,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5003 u78 78) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z5445 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6823,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4191 u86 86) u90 90),Z7404,(R u7 Z342 7)⟩,⟨Z1384,(R (R Z5094 u20 20) u84 84),Z1384,Z1384⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5586 u93 93),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3323,Z6921,Z3323,Z3323⟩⟩,⟨⟨(R u12 Z553 12),Z4482,Z7588,(R u12 Z553 12)⟩,⟨(R u65 Z1704 65),(R (R Z5186 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2412,Z5769,Z2412,Z2412⟩,⟨Z3534,Z7047,Z3534,Z3534⟩⟩,⟨⟨(R u96 Z804 96),Z4716,Z7750,(R u96 Z804 96)⟩,⟨(R u116 Z1850 116),(R Z5316 u90 90),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R Z2634 u52 52),Z6738,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3719,Z7141,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3783,Z7175,(R u1 Z18 1)⟩,⟨Z869,(R (R (R Z4921 u78 78) u86 86) u90 90),Z7799,Z869⟩,⟨Z1895,(R Z5355 u90 90),Z1895,Z1895⟩,⟨(R u116 Z2695 116),Z6759,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4096 u78 78),Z7287,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5034 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u56 56),(R Z5479 u107 107),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3019 57),Z6858,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4267 u90 90),Z7457,(R u1 Z402 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5132 u20 20) u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u12 Z2252 12),(R Z5674 u107 107),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3385,Z6953,Z3385,Z3385⟩⟩,⟨⟨Z620,Z4558,Z7620,Z620⟩,⟨Z1758,(R Z5221 u86 86),Z1758,Z1758⟩,⟨Z2454,(R Z5809 u107 107),Z2454,Z2454⟩,⟨Z3596,Z7072,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3837,Z7196,Z35⟩,⟨(R Z940 u20 20),(R (R Z4945 u78 78) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,(R Z5381 u90 90),Z1925,Z1925⟩,⟨Z2758,Z6782,Z2758,Z2758⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4132 u20 20) u84 84),Z7320,(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),(R (R (R Z5062 u20 20) u84 84) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2075 120),(R Z5521 u93 93),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R Z3069 u107 107),Z6886,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u12 Z454 12),Z4328,Z7495,(R u12 Z454 12)⟩,⟨(R Z1605 u93 93),(R (R Z5151 u20 20) u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5693,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3451,Z6986,Z3451,Z3451⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4608 u107 107),Z7673,(R (R Z678 u30 30) u46 46)⟩,⟨Z1788,(R Z5257 u86 86),Z1788,Z1788⟩,⟨Z2507,Z5845,Z2507,Z2507⟩,⟨Z3653,Z7091,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3887,Z7232,(R u65 Z67 65)⟩,⟨Z1047,(R (R Z4975 u78 78) u93 93),Z1047,Z1047⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5406 u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u120 Z2854 120),Z6801,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4166 u20 20) u84 84),Z7372,(R u71 Z330 71)⟩,⟨Z1365,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1365,Z1365⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5552 u93 93) u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6903,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z519,(R Z4408 u93 93),Z7539,Z519⟩,⟨(R u1 Z1672 1),(R (R Z5171 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5746,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3501,Z7022,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z742 71),Z4660,Z7735,(R u71 Z742 71)⟩,⟨Z1829,(R Z5292 u86 86),Z1829,Z1829⟩,⟨(R (R Z2584 u52 52) u58 58),Z6721,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3691,Z7120,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4067 u78 78) u93 93),Z7261,(R u12 Z156 12)⟩,⟨(R u7 Z1135 7),(R (R Z5012 u78 78) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5449,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6835,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4220 u86 86) u107 107),Z7408,(R u71 Z362 71)⟩,⟨Z1388,(R (R Z5100 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2204,Z5656,Z2204,Z2204⟩,⟨Z3337,Z6925,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z557 12),Z4510,Z7592,(R u12 Z557 12)⟩,⟨Z1726,(R (R (R Z5194 u86 86) u90 90) u93 93),Z1726,Z1726⟩,⟨Z2423,Z5777,Z2423,Z2423⟩,⟨Z3548,Z7052,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z817 1),Z4731,Z7755,(R u1 Z817 1)⟩,⟨(R u116 Z1854 116),(R Z5321 u90 90),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2643 116),Z6742,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3733,Z7147,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3791,Z7181,(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R (R Z4927 u78 78) u86 86),Z7812,(R Z885 u20 20)⟩,⟨Z1900,(R Z5361 u90 90),Z1900,Z1900⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6764,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z263,(R Z4113 u78 78),Z7295,Z263⟩,⟨Z1182,(R Z5040 u78 78),Z1182,Z1182⟩,⟨(R u120 Z2059 120),Z5484,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3029 57),Z6864,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4276 u90 90),Z7468,(R u65 Z422 65)⟩,⟨Z1568,(R (R Z5137 u20 20) u84 84),Z1568,Z1568⟩,⟨Z2256,(R Z5679 u107 107),Z2256,Z2256⟩,⟨Z3424,Z6961,Z3424,Z3424⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4568,Z7639,(R (R Z646 u78 78) u93 93)⟩,⟨Z1762,(R (R Z5227 u86 86) u93 93),Z1762,Z1762⟩,⟨Z2463,(R Z5816 u107 107),Z2463,Z2463⟩,⟨Z3611,Z7076,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7203,(R u1 Z39 1)⟩,⟨(R Z964 u84 84),(R (R Z4950 u78 78) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5385 u90 90) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6786,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4143 u20 20) u84 84),Z7333,(R u7 Z317 7)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5066 u20 20) u84 84) u86 86),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R Z5525 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3105 116),Z6890,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4344,Z7508,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u96 Z1637 96),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2294 u76 76),Z5700,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3469,Z6995,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R Z4619 u107 107),Z7690,(R u7 Z713 7)⟩,⟨(R Z1813 u107 107),(R Z5269 u86 86),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2535 121),Z5858,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,Z7097,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3939 u107 107),Z7241,(R u65 Z71 65)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4993 u78 78) u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u7 Z1981 7),(R Z5419 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2859 120),Z6808,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z334,(R (R Z4171 u20 20) u84 84),Z7384,Z334⟩,⟨Z1373,(R (R (R Z5084 u20 20) u84 84) u90 90),Z1373,Z1373⟩,⟨Z2164,(R Z5560 u93 93),Z2164,Z2164⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6909,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4418 u93 93),Z7547,(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1689 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2347 u125 125),(R Z5754 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3519,Z7039,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),Z4679,Z7741,(R u71 Z749 71)⟩,⟨(R Z1839 u52 52),(R Z5301 u86 86),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2590 116),Z6727,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3707,Z7129,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4078 u78 78),Z7266,(R Z189 u76 76)⟩,⟨(R u7 Z1143 7),(R Z5016 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5463,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6842,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4236 u86 86),Z7420,(R u71 Z366 71)⟩,⟨Z1392,(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),Z1392,Z1392⟩,⟨Z2212,Z5661,Z2212,Z2212⟩,⟨Z3352,Z6932,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z561 12),(R Z4520 u107 107),Z7599,(R u12 Z561 12)⟩,⟨Z1740,(R (R (R Z5199 u86 86) u90 90) u107 107),Z1740,Z1740⟩,⟨Z2430,(R Z5789 u107 107),Z2430,Z2430⟩,⟨Z3566,Z7057,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4906 u20 20) u78 78) u84 84),Z7762,(R u1 Z830 1)⟩,⟨Z1859,(R Z5326 u90 90),Z1859,Z1859⟩,⟨(R u116 Z2647 116),Z6747,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3739,Z7152,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34791 ok34791)
