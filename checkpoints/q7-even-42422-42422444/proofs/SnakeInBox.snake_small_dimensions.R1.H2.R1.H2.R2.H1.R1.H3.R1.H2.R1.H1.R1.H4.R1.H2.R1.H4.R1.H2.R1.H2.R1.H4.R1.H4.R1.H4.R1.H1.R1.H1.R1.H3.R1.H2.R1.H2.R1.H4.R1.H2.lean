import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s29813 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 94565516804140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691389105) (lf 134704133701640) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826572574823) (lf 999900283352629284) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 1026919680147488820) (lf 1155085) (lf 1155085)) (node (lf 3020251173) (lf 1035926877858742324) (lf 3020251173) (lf 3020251173)) (node (lf 13893198019) (lf 1103478677137915946) (lf 13893198019) (lf 13893198019)) (lf 25233924214)) (node (node (lf 14161207443) (lf 9060614220) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 981886981401952314) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 936857579513495560) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 88521223397525) (lf 8043591149838238384156) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 126451354222676) (lf 105015911276715) (lf 105015911276715)) (node (lf 125909316706469) (lf 5903651740395191353366) (lf 125909316706469) (lf 125909316706469)) (lf 3342663))) (node (node (node (lf 1204359) (lf 774704900767711243) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 1026915279752134700) (lf 99517413499013) (lf 99517413499013)) (node (lf 5570601027) (lf 1103478675661520916) (lf 5570601027) (lf 5570601027)) (node (lf 1144045712428351662) (lf 8191246172719034187814) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 385055) (lf 100061329932299) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 100061330112566) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 134705074077790) (lf 7449747535) (lf 7449747535)) (lf 141304358887615)) (node (node (lf 12147925125) (lf 9060483158) (lf 12147925125) (lf 12147925125)) (node (lf 9002839869819446395028) (lf 1026926274868314176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999919527894007962) (lf 7674512144379207122956) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162407)) (node (node (lf 2080595991) (lf 85769423781916) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 126451891093590) (lf 12685058221) (lf 12685058221)) (node (lf 61029808136231) (lf 8560036930209727168534) (lf 61029808136231) (lf 61029808136231)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 810742499986800684) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 8043618184630142189620) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 1103473178505953306) (lf 55531042086981) (lf 55531042086981)) (node (lf 679987) (lf 999907981276201030) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 981886979388424203) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1144014369366736950) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 1103509466953613406) (lf 16040845519) (lf 16040845519)) (lf 3227907)) (node (node (lf 1515671) (lf 125353386082400) (lf 1515671) (lf 1515671)) (node (lf 101717107957927) (lf 1144019866925072448) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612319) (lf 7453178237092054122508) (lf 140202699612319) (lf 140202699612319)) (lf 3375413)) (node (node (lf 8191210140627843104918) (lf 8043591158634331406380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608856825886) (lf 1144034160576233562) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8781695141208057757862) (lf 7010483408616565243930) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539297))) (node (node (node (lf 1368199) (lf 94567060602924) (lf 1368199) (lf 1368199)) (node (lf 127555698294948) (lf 1026919677798563892) (lf 127555698294948) (lf 127555698294948)) (node (lf 14027382981) (lf 134702523777060) (lf 14027382981) (lf 14027382981)) (lf 8523817079)) (node (node (lf 14026940557) (lf 1026926277217255488) (lf 14026940557) (lf 14026940557)) (node (lf 12953460909) (lf 102260219150394) (lf 12953460909) (lf 12953460909)) (node (lf 6107586579) (lf 855771894291628040) (lf 6107586579) (lf 6107586579)) (lf 3244301)) (node (node (lf 120409073901723) (lf 126452897808486) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288719541) (lf 125352379449420) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876195) (lf 999900281742016524) (lf 1876195) (lf 1876195)) (lf 3309887)) (node (node (lf 12953329809) (lf 837764094328520748) (lf 12953329809) (lf 12953329809)) (node (lf 140200551866527) (lf 1144040757646000230) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040878283) (lf 891813892027105312) (lf 16040878283) (lf 16040878283)) (lf 3473779)))) (node (node (node (node (lf 155659) (lf 85770966892555) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 1026915279752036396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557105825) (lf 1103463281961631756) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438291503) (lf 8781442903887011250214) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95117487743109) (lf 98963563118603) (lf 95117487743109) (lf 95117487743109)) (node (lf 3020201997) (lf 837769591886659638) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921925) (lf 134702523875376) (lf 44535388921925) (lf 44535388921925)) (lf 2105533)) (node (node (lf 1220629) (lf 8053686283) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 8486529196882861523002) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1558295504352788506) (lf 5534689831825006821388) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277083)) (node (node (lf 121506840682637) (lf 8043600157037493141532) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844221098) (lf 1035947767908483158) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9003056068993060733092) (lf 6493974572352735019030) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342667))) (node (node (node (lf 1335435) (lf 837755296490422283) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1026915280557473836) (lf 1368103) (lf 1368103)) (node (lf 6644359235) (lf 1103503964429336596) (lf 6644359235) (lf 6644359235)) (node (lf 62129856913489) (lf 936849889374634032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187979) (lf 1026920779659116598) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 100063074943030) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 1103509464806129726) (lf 6375989319) (lf 6375989319)) (lf 140204310257855)) (node (node (lf 47832446984211) (lf 9060614230) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307680295) (lf 105561170034752) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690034775) (lf 5682272791614206427148) (lf 53332690034775) (lf 53332690034775)) (lf 3309863)) (node (node (lf 6375596055) (lf 981870488190664732) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 139646433427542) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777095) (lf 909828289865531414) (lf 131407277777095) (lf 131407277777095)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 837764092583575563) (lf 10000375941) (lf 10000375941)) (node (lf 15637733541) (lf 98961684267060) (lf 15637733541) (lf 15637733541)) (node (lf 15369543813) (lf 1103472079396962336) (lf 15369543813) (lf 15369543813)) (node (lf 2007251) (lf 999910180299456586) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 1035930177937129530) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 9371972910223507357750) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395921) (lf 720658405899026440) (lf 53331750395921) (lf 53331750395921)) (lf 3449251)) (node (node (lf 101165808402580) (lf 9060679776) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802102669479) (lf 139646433132620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1144036915530023070) (lf 6272613637970259607564) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522869)) (node (node (lf 53328528777233) (lf 810742498980167724) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405487) (lf 1144039658134208608) (lf 106115691405487) (lf 106115691405487)) (node (lf 1908841) (lf 8191102050933888303130) (lf 1908841) (lf 1908841)) (lf 3228009))) (node (node (node (lf 1188959098322862084) (lf 819754091852234763) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994520702000933650442) (lf 981883681256456244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15638077639) (lf 1103503965503078436) (lf 15638077639) (lf 15638077639)) (lf 8523800679)) (node (node (lf 936845490254913676) (lf 105562176946240) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 864788446912544912) (lf 1026922976333365306) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 186922681647172) (lf 891803990382395400) (lf 186922681647172) (lf 186922681647172)) (lf 3244303)) (node (node (lf 8043618172539944263818) (lf 126453166309478) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526455) (lf 8053981260) (lf 12953526455) (lf 12953526455)) (node (lf 15504007363) (lf 6124994653782087483412) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 2885984291) (lf 837764096744439852) (lf 2885984291) (lf 2885984291)) (node (lf 9371810785588751548574) (lf 134700240912392) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15973761226) (lf 1044936279357980704) (lf 15973761226) (lf 15973761226)) (lf 3375481)))) (node (node (node (node (lf 548883) (lf 105562176487435) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 1035922479141011500) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595545776) (lf 134702523580428) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110621361578709332299202606) (lf 909828290939273254) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 702640716170477700) (lf 837769595309211702) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 97318390243469) (lf 837769594302578742) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1103496269726875696) (lf 42336231399437) (lf 42336231399437)) (lf 140753864720572)) (node (node (lf 46732801122309) (lf 125353386082388) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 1035930176393625658) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510733373595) (lf 6124985642184786214924) (lf 121510733373595) (lf 121510733373595)) (lf 3522845)) (node (node (lf 8117414157133615939724) (lf 8043618171436002656284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 855786745484361882) (lf 126450683084886) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731273482311) (lf 7453205264187376533526) (lf 57731273482311) (lf 57731273482311)) (lf 3293521))) (node (node (node (lf 7158066364012550996100) (lf 85770967367708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 94566053969964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15235326147) (lf 1103472078725873686) (lf 15235326147) (lf 15235326147)) (node (lf 7584161841) (lf 8191291214212866113584) (lf 7584161841) (lf 7584161841))) (node (node (lf 1695889) (lf 100063074762763) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 1026920777310191670) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 1103503967784779846) (lf 14027448519) (lf 14027448519)) (lf 1153061708849987774)) (node (node (lf 84023517546408279781031942) (lf 119855827910746) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65425170161687) (lf 1026926274868412480) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690001951) (lf 7010438364923710062604) (lf 53332690001951) (lf 53332690001951)) (lf 3244331)) (node (node (lf 12819112095) (lf 8486529180390187106332) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211743) (lf 119854821277786) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407143526567) (lf 7453340372176197894166) (lf 131407143526567) (lf 131407143526567)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 94563637493771) (lf 13221666949) (lf 13221666949)) (node (lf 12416589989) (lf 1026919677798481972) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 1103486373048336416) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 1044957171689521246) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 1144016568994218042) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 100063612108854) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716473473078771728) (lf 101165136265224) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3178761)) (node (node (lf 85232590831888008332066826) (lf 125351842578439) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 119853210615884) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818512) (lf 7453205258689818394636) (lf 193520556818512) (lf 193520556818512)) (lf 3522871)) (node (node (lf 10625756950164884652048) (lf 819749695819005996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372703) (lf 139646433427552) (lf 106115691372703) (lf 106115691372703)) (node (lf 66528037642341) (lf 828753601639006240) (lf 66528037642341) (lf 66528037642341)) (lf 3244399))) (node (node (node (lf 106507) (lf 98965106819124) (lf 106507) (lf 106507)) (node (lf 12550791339) (lf 9371927873127721943092) (lf 12550791339) (lf 12550791339)) (node (lf 1908933) (lf 134702523793446) (lf 1908933) (lf 1908933)) (lf 7986798647)) (node (node (lf 1812127763) (lf 9060401228) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 1026922976333430842) (lf 3557187619) (lf 3557187619)) (node (lf 52232641470535) (lf 108863999754248) (lf 52232641470535) (lf 52232641470535)) (lf 3178773)) (node (node (lf 18143888236565) (lf 8053981195) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515701) (lf 1026940568519524436) (lf 1515701) (lf 1515701)) (node (lf 1876069) (lf 8191075026037589147668) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 6644097059) (lf 864785693971841068) (lf 6644097059) (lf 6644097059)) (node (lf 1581121) (lf 134701314785288) (lf 1581121) (lf 1581121)) (node (lf 130857051963562) (lf 7674701306558673305632) (lf 130857051963562) (lf 130857051963562)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 119855827861515) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 8486484153190006341676) (lf 15369347237) (lf 15369347237)) (node (lf 9445602263833815416992) (lf 1103509461450686476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 17114718415) (lf 1071957877524906022) (lf 17114718415) (lf 17114718415))) (node (node (lf 253969) (lf 100060658843659) (lf 253969) (lf 253969)) (node (lf 846771849111306380) (lf 8412580088802280210486) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 134703329247300) (lf 1695823) (lf 1695823)) (lf 1720444884563640382)) (node (node (lf 12147925139) (lf 9060679764) (lf 12147925139) (lf 12147925139)) (node (lf 99517816152213) (lf 105558888251456) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253867210) (lf 7010429357724455305228) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326241)) (node (node (lf 2214846491) (lf 85767544733724) (lf 2214846491) (lf 2214846491)) (node (lf 12685107357) (lf 125351842578518) (lf 12685107357) (lf 12685107357)) (node (lf 57731273252903) (lf 828753600967917590) (lf 57731273252903) (lf 57731273252903)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 1035913685262712860) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 819754093328646196) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 1103489670912180246) (lf 14161633475) (lf 14161633475)) (node (lf 974931) (lf 1044939579503476798) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 102263641767994) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1144014369366655030) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 1103509465611436106) (lf 14966972619) (lf 14966972619)) (lf 17249059008)) (node (node (lf 819742003734659206) (lf 119854284357639) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 1026926276210622528) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 5903651734897633214476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244337)) (node (node (lf 14966579355) (lf 1035913683719208988) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148527) (lf 9371972930014716657754) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 8191246163922941165590) (lf 131407143297191) (lf 131407143297191)) (lf 3408225))) (node (node (node (lf 188423) (lf 94567060471852) (lf 188423) (lf 188423)) (node (lf 101166882275492) (lf 1026919677798547508) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768159698950) (lf 1103509462792863776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108019663920054450)) (node (node (lf 5436088337) (lf 105562176651328) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333661712) (lf 864793389479493690) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107603027) (lf 999881586956746760) (lf 6107603027) (lf 6107603027)) (lf 3293449)) (node (node (lf 102814874558611) (lf 125353386246244) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 125351037239372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 828753600296828940) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 12953329823) (lf 819749698234925100) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309487) (lf 1144039658134306916) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638257893) (lf 8191102054232423186464) (lf 15638257893) (lf 15638257893)) (lf 3482023))) (node (node (node (lf 1155211) (lf 98965106901044) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 8486529193584326639668) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 1103496269055787046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577781943)) (node (node (lf 12013707411) (lf 125351037075467) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 102262098280506) (lf 12550840499) (lf 12550840499)) (node (lf 65426780905495) (lf 127555697704968) (lf 65426780905495) (lf 65426780905495)) (lf 3211543)) (node (node (lf 1279039888305635348) (lf 8043555121041219354652) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629418) (lf 1035953265466703956) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7047258181) (lf 8191210134026410508308) (lf 7047258181) (lf 7047258181)) (lf 3211591)) (node (node (lf 15235063971) (lf 981879282807177260) (lf 15235063971) (lf 15235063971)) (node (lf 1441187619047604256) (lf 134702925594632) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 827469) (lf 8191246169420499304480) (lf 827469) (lf 827469)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 94566053675052) (lf 1351717) (lf 1351717)) (node (lf 106115691389089) (lf 134705073340424) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856897071) (lf 828755801064947750) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 80999653353768227677749252) (lf 1026919677798285323) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1035926878395613236) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698537163) (lf 134702523826218) (lf 14698537163) (lf 14698537163)) (lf 25233924200)) (node (node (lf 12013756563) (lf 7516815371) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 1026922976333529146) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 999907975236206600) (lf 52232909840411) (lf 52232909840411)) (lf 3162395)) (node (node (lf 88521223397517) (lf 8412526031313100505116) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 126451891093588) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108474179749) (lf 828747003898052630) (lf 128108474179749) (lf 128108474179749)) (lf 3162443))) (node (node (node (lf 1335431) (lf 810733703893778460) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 94565516967980) (lf 125906229502117) (lf 125906229502117)) (node (lf 6644342851) (lf 134702523645972) (lf 6644342851) (lf 6644342851)) (node (lf 7584211049) (lf 8191291208715307974694) (lf 7584211049) (lf 7584211049))) (node (node (lf 647199) (lf 981884783385329718) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 981884780365316150) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 134705745166440) (lf 5302214727) (lf 5302214727)) (lf 141304358756543)) (node (node (lf 99516339626117) (lf 125353386082390) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 105560633147456) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853149) (lf 8191020978444014092300) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 4228112411) (lf 1026906483659030556) (lf 4228112411) (lf 4228112411)) (node (lf 12685058205) (lf 1144040757645852758) (lf 12685058205) (lf 12685058205)) (node (lf 108203214782563847118798918) (lf 7674638250666331865110) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 810742494416699403) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 8412553066105004310580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 134702523695130) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1666396739890462770) (lf 1044943977549987910) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695919) (lf 102263641866298) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8486529194683838267446) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1103512766159634536) (lf 1712209) (lf 1712209)) (lf 3252619)) (node (node (lf 1319061) (lf 125353654517856) (lf 1319061) (lf 1319061)) (node (lf 105015777091751) (lf 6443139148) (lf 105015777091751) (lf 105015777091751)) (node (lf 139652943790286) (lf 8559982881516640485388) (lf 139652943790286) (lf 139652943790286)) (lf 3391797)) (node (node (lf 1318945) (lf 8412526040109193527340) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608588390430) (lf 1035953265466703968) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9076843046387410583718) (lf 7674566195271317061658) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359079))) (node (node (node (lf 1630343) (lf 94565516541963) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 98963563397172) (lf 1400875) (lf 1400875)) (node (lf 1630405) (lf 1103486373316771876) (lf 1630405) (lf 1630405)) (lf 8121147495)) (node (node (lf 11879587985) (lf 1035933476472012864) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 102260353368122) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 999887084514967560) (lf 14698569923) (lf 14698569923)) (lf 3326221)) (node (node (lf 120409073868947) (lf 126451354222603) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639157) (lf 1144039658134208588) (lf 12416639157) (lf 12416639157)) (node (lf 15369789635) (lf 1044936278015803404) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 864779649745649808) (lf 8043618180232095678508) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200551833759) (lf 139646433427568) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040878251) (lf 909828290536620064) (lf 16040878251) (lf 16040878251)) (lf 3506547)))) (node (node (node (node (lf 286731) (lf 98965106622475) (lf 286731) (lf 286731)) (node (lf 10773348927598900822020) (lf 94565516869676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115288670369) (lf 1103472078054785036) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503584177088541540430) (lf 855785095410728998) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 95118293082253) (lf 98965107179572) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 837769592691966006) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448843) (lf 1103486374122078256) (lf 5436448843) (lf 5436448843)) (lf 2007261)) (node (node (lf 46732801122323) (lf 9060401236) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 1026922977138868282) (lf 1482805) (lf 1482805)) (node (lf 12765570287405265141786) (lf 5682263784414951669772) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326235)) (node (node (lf 6936696433977169445004) (lf 8412535038512355262492) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221082) (lf 119854284357718) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1099004218327990436) (lf 828750302432985110) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178833))) (node (node (node (lf 1335443) (lf 85770967285788) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 1026915281094344748) (lf 56628540137507) (lf 56628540137507)) (node (lf 13356277955) (lf 1103509461987557396) (lf 13356277955) (lf 13356277955)) (node (lf 62129856913457) (lf 999900284157935664) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187975) (lf 1026920777309929483) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1144014369366573110) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 1103490773510832196) (lf 7449731143) (lf 7449731143)) (lf 140203773386943)) (node (node (lf 47832447049751) (lf 9060679766) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307680279) (lf 8412697187890150195264) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701915) (lf 5903633720499123699724) (lf 69825498701915) (lf 69825498701915)) (lf 3326247)) (node (node (lf 6375858207) (lf 981870488727535644) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244527) (lf 1026940568519573594) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777063) (lf 936849887629803542) (lf 131407277777063) (lf 131407277777063)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 94563100622859) (lf 11074117765) (lf 11074117765)) (node (lf 12416589991) (lf 98961818484788) (lf 12416589991) (lf 12416589991)) (node (lf 125357547602052) (lf 1103473178908606496) (lf 125357547602052) (lf 125357547602052)) (node (lf 2007219) (lf 1044946176573243466) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 102263641997370) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 1035927977370370102) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192721) (lf 738672804676943880) (lf 62128917192721) (lf 62128917192721)) (lf 3514795)) (node (node (lf 1269787) (lf 139647037456480) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 125351037157452) (lf 105015642841255) (lf 105015642841255)) (node (lf 139652943691934) (lf 828750301761896460) (lf 139652943691934) (lf 139652943691934)) (lf 3359031)) (node (node (lf 53330676293661) (lf 6863008545114027376684) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405471) (lf 1144040757645852768) (lf 106115691405471) (lf 106115691405471)) (node (lf 62129454243941) (lf 891813891624452122) (lf 62129454243941) (lf 62129454243941)) (lf 3309929))) (node (node (node (lf 145136138895364) (lf 837768495797583924) (lf 145136138895364) (lf 145136138895364)) (node (lf 11745468587) (lf 8412697181293080428596) (lf 11745468587) (lf 11745468587)) (node (lf 1908935) (lf 1103509463061299236) (lf 1908935) (lf 1908935)) (lf 8523800663)) (node (node (lf 1204243) (lf 1144019867529101376) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 102262098198586) (lf 1466419) (lf 1466419)) (node (lf 186922681647124) (lf 999890383049900040) (lf 186922681647124) (lf 186922681647124)) (lf 3260687)) (node (node (lf 8043618171440365453450) (lf 1144040758250029158) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515703) (lf 139646433361996) (lf 1515703) (lf 1515703)) (node (lf 15504007331) (lf 828744804740546580) (lf 15504007331) (lf 15504007331)) (lf 3506497)) (node (node (lf 6644080675) (lf 9371783753541599313964) (lf 6644080675) (lf 6644080675)) (node (lf 9371810785588751483038) (lf 134700509380616) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15973761194) (lf 1071957877122252832) (lf 15973761194) (lf 15973761194)) (lf 3408249)))) (node (node (node (node (lf 548899) (lf 9060319243) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 94565516886060) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545760) (lf 1103486371706159116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114718439) (lf 936849888703545382) (lf 17114718439) (lf 17114718439))) (node (node (lf 774698310208405636) (lf 837769590141796363) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580123812) (lf 864791189114060854) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436448837) (lf 1103503966308384816) (lf 5436448837) (lf 5436448837)) (lf 2089087)) (node (node (lf 10182836931262867980292) (lf 125351037141003) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347742228) (lf 102262635364410) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066955) (lf 6272559594774731063308) (lf 122610245066955) (lf 122610245066955)) (lf 3178785)) (node (node (lf 8117414155484147122316) (lf 8412553052910864777244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559227) (lf 7516979286) (lf 12953559227) (lf 12953559227)) (node (lf 57731273482279) (lf 7674566193072293806102) (lf 57731273482279) (lf 57731273482279)) (lf 3342673))) (node (node (node (lf 1089541) (lf 981870489734168604) (lf 1089541) (lf 1089541)) (node (lf 10847144912192639614982) (lf 1144008871808729132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13624729795) (lf 1103473178237517846) (lf 13624729795) (lf 13624729795)) (node (lf 7583965233) (lf 891817192172601406) (lf 7583965233) (lf 7583965233))) (node (node (lf 1302667) (lf 100064618807350) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1035927976699150390) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 1103509465343000646) (lf 14966989007) (lf 14966989007)) (lf 1153061708313116862)) (node (node (lf 10671546515) (lf 1026940570868416602) (lf 10671546515) (lf 10671546515)) (node (lf 65424633159703) (lf 1144019866924875840) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701855) (lf 7305586270103599759372) (lf 69825498701855) (lf 69825498701855)) (lf 3309867)) (node (node (lf 14966595743) (lf 1026906484464451612) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956087) (lf 8486529214475047567450) (lf 69823350956087) (lf 69823350956087)) (node (lf 127008828350631) (lf 7674701301061115166742) (lf 127008828350631) (lf 127008828350631)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 94567060389932) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 1035926877187440692) (lf 15637815461) (lf 15637815461)) (node (lf 12027664488512300269574) (lf 1103490771094913056) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859795) (lf 1071984267011932264) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 1144016568389681163) (lf 3288473609) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 1144014369366868022) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473473078755344) (lf 855766396733407240) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 3211529)) (node (node (lf 85232590957989897410068490) (lf 125353386180708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 1026940568519524428) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556818464) (lf 7674566187574735667212) (lf 193520556818464) (lf 193520556818464)) (lf 3359035)) (node (node (lf 87046201075363972919820304) (lf 8043600165833586163756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200686117047) (lf 1035953266137808996) (lf 140200686117047) (lf 140200686117047)) (node (lf 1621357445551800420) (lf 7010510433512864399392) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3285391))) (node (node (node (lf 221195) (lf 98961147199499) (lf 221195) (lf 221195)) (node (lf 12550758563) (lf 1026919677798645812) (lf 12550758563) (lf 12550758563)) (node (lf 1908945) (lf 1103486373450989606) (lf 1908945) (lf 1908945)) (lf 7986667575)) (node (node (lf 5570224147) (lf 119852807847947) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 102262098264122) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 111063023042568) (lf 52232641470487) (lf 52232641470487)) (lf 3195157)) (node (node (lf 18143888236557) (lf 9329115248) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581241) (lf 119854284357716) (lf 1581241) (lf 1581241)) (node (lf 57731139264581) (lf 828753600833699860) (lf 57731139264581) (lf 57731139264581)) (lf 3195205)) (node (node (lf 11208532131) (lf 9371810775139363586092) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 134701583253512) (lf 35738356162593) (lf 35738356162593)) (node (lf 925797) (lf 8191210140623480274976) (lf 925797) (lf 925797)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 9060483083) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 981879284283686956) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 1103464382010146836) (lf 1597507) (lf 1597507)) (node (lf 17114718383) (lf 7305766428382346068006) (lf 17114718383) (lf 17114718383))) (node (node (lf 385041) (lf 100064618512438) (lf 385041) (lf 385041)) (node (lf 846773498580074636) (lf 864791191529979958) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 134703463465030) (lf 5436465227) (lf 5436465227)) (lf 1720444884563509310)) (node (node (lf 99516339626131) (lf 139647037456468) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 981890277923455040) (lf 103915996881045) (lf 103915996881045)) (node (lf 999920078253867162) (lf 7231790286609372577804) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195173)) (node (node (lf 2214846487) (lf 85767678951452) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 125352379449430) (lf 12953559221) (lf 12953559221)) (node (lf 61029808365639) (lf 7305658333195195957270) (lf 61029808365639) (lf 61029808365639)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 85770967580700) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 819754093999734836) (lf 15503515811) (lf 15503515811)) (node (lf 15235375299) (lf 1103490770423824406) (lf 15235375299) (lf 15235375299)) (node (lf 974899) (lf 909834889216999492) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 102260219002891) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 8412697182392592056374) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1103503968455868496) (lf 16040714443) (lf 16040714443)) (lf 3162371)) (node (node (lf 1237141) (lf 119855828107354) (lf 1237141) (lf 1237141)) (node (lf 11437512780695877238806) (lf 9371972915721065496640) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105785658228184424664121374) (lf 6125012663782550487052) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260721)) (node (node (lf 12819095703) (lf 85769960947740) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 9371981937213971415130) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 8560181045397803286550) (lf 135805189808295) (lf 135805189808295)) (lf 3440993))) (node (node (node (lf 319495) (lf 1026915282100977708) (lf 319495) (lf 319495)) (node (lf 127555161342116) (lf 98963563380788) (lf 127555161342116) (lf 127555161342116)) (node (lf 15503777987) (lf 1103473179177041956) (lf 15503777987) (lf 15503777987)) (lf 2007269)) (node (node (lf 5436219409) (lf 105562176667712) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 8412580091001303466042) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 1044917583901540360) (lf 6107619411) (lf 6107619411)) (lf 3326217)) (node (node (lf 120407060603027) (lf 125353654681700) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 7516979276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024067) (lf 882806691430170636) (lf 6913024067) (lf 6913024067)) (lf 3162431)) (node (node (lf 10805813393) (lf 9371765739143089799212) (lf 10805813393) (lf 10805813393)) (node (lf 105015911309471) (lf 1144039658134372452) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257893) (lf 7674611234566125731872) (lf 15638257893) (lf 15638257893)) (lf 3359091))) (node (node (node (lf 1269899) (lf 981883683873701940) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1026919678603984948) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175202411205714526218) (lf 1103503965637296166) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 139654554501302)) (node (node (lf 14161191059) (lf 125353654517836) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 102262635151418) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672326) (lf 130854232637448) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227927)) (node (node (lf 1279039888305635340) (lf 8412490002516081475612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814629402) (lf 125351842578516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7047258149) (lf 8191237155624174780436) (lf 7047258149) (lf 7047258149)) (lf 3227975)) (node (node (lf 11476983971) (lf 94564443062316) (lf 11476983971) (lf 11476983971)) (node (lf 1441187619047604256) (lf 134703328296968) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 827437) (lf 8781559994178788212768) (lf 827437) (lf 827437)) (lf 3416479))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 1144008871808434220) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 134705744510984) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826572574767) (lf 828759099599880230) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000833945388945089052676) (lf 1035926879402246196) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288703013) (lf 98964100481076) (lf 3288703013) (lf 3288703013)) (node (lf 14698504387) (lf 1103496269324222506) (lf 14698504387) (lf 14698504387)) (lf 2105589)) (node (node (lf 14161240211) (lf 9329049676) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 102262098362426) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 1044943972181000200) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195163)) (node (node (lf 86322065875085) (lf 6863008536317934354460) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 8053981268) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099005867797004484) (lf 7010456384819777716246) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3195211))) (node (node (node (lf 1597575) (lf 819740903148535836) (lf 1597575) (lf 1597575)) (node (lf 125905692565637) (lf 94566053838892) (lf 125905692565637) (lf 125905692565637)) (node (lf 5033746499) (lf 1103486372243030036) (lf 5033746499) (lf 5033746499)) (node (lf 7584211025) (lf 8560289140584953397286) (lf 7584211025) (lf 7584211025))) (node (node (lf 647215) (lf 981884780365135883) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 100062001201206) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 134706147819630) (lf 6375989323) (lf 6375989323)) (lf 140204310388959)) (node (node (lf 810733704834072708) (lf 125351037157387) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424645268) (lf 1026926274868330560) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832844956) (lf 8559955859918876213260) (lf 14832844956) (lf 14832844956)) (lf 3227943)) (node (node (lf 6375596059) (lf 85769960734748) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 8053981270) (lf 12684992669) (lf 12684992669)) (node (lf 108203214782563847118798886) (lf 855785094336987158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 819749699241558060) (lf 4630683653) (lf 4630683653)) (node (lf 11879637157) (lf 8043645206227906461748) (lf 11879637157) (lf 11879637157)) (node (lf 11953940565910645915652) (lf 1103486372645683226) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2023669) (lf 1071965575314260038) (lf 2023669) (lf 2023669))) (node (node (lf 7600842271574581133446) (lf 1026922978682372154) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 1026920778115612726) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192783) (lf 666609712007053320) (lf 62128917192783) (lf 62128917192783)) (lf 3260675)) (node (node (lf 1515669) (lf 126452897726560) (lf 1515669) (lf 1515669)) (node (lf 135802505339063) (lf 125351037141068) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610177917086) (lf 8781343810401557757964) (lf 122610177917086) (lf 122610177917086)) (lf 3424565)) (node (node (lf 53328528793629) (lf 8486313016404165951532) (lf 53328528793629) (lf 53328528793629)) (node (lf 96114251522628260181950494) (lf 125351842578528) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9076870068535266164902) (lf 828752501724708890) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457383))) (node (node (node (lf 1188959098322862084) (lf 94567060668460) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 98964100268084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15637995717) (lf 1103489671851704356) (lf 15637995717) (lf 15637995717)) (lf 8121147479)) (node (node (lf 14027071633) (lf 105562176880704) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 981886979388571706) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 792724797103849480) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 6862900449933387776138) (lf 126453166243942) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 126451354222668) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 8191210129628363997196) (lf 15369789603) (lf 15369789603)) (lf 3375425)) (node (node (lf 1335331) (lf 8412553061706957799468) (lf 1335331) (lf 1335331)) (node (lf 7084410014100092207262) (lf 134699569741832) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040681643) (lf 936849888300892192) (lf 16040681643) (lf 16040681643)) (lf 3539315)))) (node (node (node (node (lf 548875) (lf 100064618266635) (lf 548875) (lf 548875)) (node (lf 11611185315) (lf 94566053740588) (lf 11611185315) (lf 11611185315)) (node (lf 141300197630113) (lf 1103475376589717516) (lf 141300197630113) (lf 141300197630113)) (node (lf 13503521126143398363182) (lf 882806693175001126) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293049477) (lf 1144013270459334708) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 8412553067204515938358) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1103489672657010736) (lf 44535388921869) (lf 44535388921869)) (lf 2007229)) (node (node (lf 29139004465157) (lf 119855827861588) (lf 29139004465157) (lf 29139004465157)) (node (lf 169328347856932) (lf 1026922977675739194) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610379350219) (lf 5903624713299868942348) (lf 122610379350219) (lf 122610379350219)) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 8486322014807327686684) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855787295844155546) (lf 119854821228630) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1099005867796758692) (lf 7010483406417541988374) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3211601))) (node (node (node (lf 1597587) (lf 85767007469579) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 9371972904725949218860) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 1103512760522489876) (lf 13624713411) (lf 13624713411)) (node (lf 62129856716849) (lf 1044936280431722544) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 1035927978913873974) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 1035927976699134006) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 1103509465208782916) (lf 7449862223) (lf 7449862223)) (lf 1153061708850118878)) (node (node (lf 10256632915856606773254) (lf 139647037456470) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 981890279399964736) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690001999) (lf 6124994649384040972300) (lf 53332690001999) (lf 53332690001999)) (lf 3162411)) (node (node (lf 10805829787) (lf 1026906483659112476) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956091) (lf 1035947767908532314) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608413863) (lf 999900282413105174) (lf 128108608413863) (lf 128108608413863)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 94567328743468) (lf 13221601413) (lf 13221601413)) (node (lf 15637815463) (lf 981883680853688372) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 1103478676466827296) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 1071967774337515594) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 102262098051083) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 1035927977907241014) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502292496) (lf 747680004065902600) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3547567)) (node (node (lf 50031738724379) (lf 1035953267681312868) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841239) (lf 7516897356) (lf 105015642841239) (lf 105015642841239)) (node (lf 1144036915530023070) (lf 7010483400919983849484) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408183)) (node (node (lf 53330676293649) (lf 7084369473998944649260) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200686117051) (lf 8053981280) (lf 140200686117051) (lf 140200686117051)) (node (lf 66527500755045) (lf 909828290133966874) (lf 66527500755045) (lf 66527500755045)) (lf 3342697))) (node (node (node (lf 145136608681990) (lf 837768490630152203) (lf 145136608681990) (lf 145136608681990)) (node (lf 11611234467) (lf 8486484157588052852788) (lf 11611234467) (lf 11611234467)) (node (lf 1712325) (lf 1103512761596231716) (lf 1712325) (lf 1712325)) (lf 8523800631)) (node (node (lf 1543675923) (lf 9060384844) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1144016568389828666) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 891809487940616200) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293455)) (node (node (lf 8043618172539877081226) (lf 8053981191) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 7516897364) (lf 12953526453) (lf 12953526453)) (node (lf 1859779) (lf 8559964871516177481748) (lf 1859779) (lf 1859779)) (lf 3522881)) (node (node (lf 2886000675) (lf 8043645201829859950636) (lf 2886000675) (lf 2886000675)) (node (lf 9371810785588483047582) (lf 134700912082952) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15973564586) (lf 7305766425083811184672) (lf 15973564586) (lf 15973564586)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060384779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 981879283209945132) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595480224) (lf 1103496267310956556) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040911055) (lf 999900283486847014) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523466) (lf 864791193073483830) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 792728653582860428) (lf 864791189785149494) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 1103509463866605616) (lf 44535388872717) (lf 44535388872717)) (lf 69826438225983)) (node (node (lf 10182981046450943836164) (lf 126452897726548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973740181) (lf 1144016568390189114) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245066907) (lf 6493920523659648335884) (lf 122610245066907) (lf 122610245066907)) (lf 3244321)) (node (node (lf 8117414157133615890572) (lf 8412580074508629049372) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685107381) (lf 8053850198) (lf 12685107381) (lf 12685107381)) (node (lf 61029942616135) (lf 8191075027137100775446) (lf 61029942616135) (lf 61029942616135)) (lf 3375445))) (node (node (node (lf 872488965) (lf 1026906486007955484) (lf 872488965) (lf 872488965)) (node (lf 10847144912193109417990) (lf 1144008871808794668) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161600707) (lf 1103478675795738646) (lf 14161600707) (lf 14161600707)) (node (lf 62129454063665) (lf 909831590682116158) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1433739) (lf 1144014369970962486) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 100063075024950) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 1103496271471706186) (lf 16040730831) (lf 16040730831)) (lf 1148553160883421374)) (node (node (lf 12282159251) (lf 1026940568519524363) (lf 12282159251) (lf 12282159251)) (node (lf 11437260579116744491030) (lf 8486529200181396406336) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909938767) (lf 8559964867118130970636) (lf 52232909938767) (lf 52232909938767)) (lf 3178801)) (node (node (lf 10671579287) (lf 1026906485001322524) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956079) (lf 1026940569324912730) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805726941383) (lf 8191210135125922136086) (lf 135805726941383) (lf 135805726941383)) (lf 3342687))) (node (node (node (lf 1105927) (lf 981879282806915083) (lf 1105927) (lf 1105927)) (node (lf 15637880997) (lf 98963563315252) (lf 15637880997) (lf 15637880997)) (node (lf 12027736546106338197510) (lf 1103496268653133856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859763) (lf 8191246185913173721150) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 105562176585792) (lf 5435957257) (lf 5435957257)) (node (lf 91882494649641645491191824) (lf 1144014369366933558) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027440272) (lf 882787994900283400) (lf 14027440272) (lf 14027440272)) (lf 3227913)) (node (node (lf 102815008792731) (lf 125351842578443) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010591510958326464662) (lf 119854284357708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457250336) (lf 8560009903114404757516) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391803)) (node (node (lf 10625756967207516225552) (lf 8412535047308448284716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 140200686117039) (lf 9371981942711529554020) (lf 140200686117039) (lf 140200686117039)) (node (lf 1621361844068098150) (lf 7305658338692754096160) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3309935))) (node (node (node (lf 352267) (lf 98965106884660) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 98963563479092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127557309087940) (lf 1103489671985922086) (lf 127557309087940) (lf 127557309087940)) (lf 17114783975)) (node (node (lf 10134659219) (lf 125351037075463) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 981886979388653626) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 114361557975048) (lf 47834326425623) (lf 47834326425623)) (lf 3227925)) (node (node (lf 15944730714125) (lf 139646433361931) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 125351037239380) (lf 1531963) (lf 1531963)) (node (lf 6778806309) (lf 7305658332095684329492) (lf 6778806309) (lf 6778806309)) (lf 3227973)) (node (node (lf 11476967587) (lf 94563637755948) (lf 11476967587) (lf 11476967587)) (node (lf 175926223028272) (lf 134701985955848) (lf 175926223028272) (lf 175926223028272)) (node (lf 925773) (lf 8560145022098342395936) (lf 925773) (lf 925773)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 9060614155) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 981879284820557868) (lf 15369412773) (lf 15369412773)) (node (lf 4765294659) (lf 1103473178103300116) (lf 4765294659) (lf 4765294659)) (node (lf 140203773452495) (lf 8191210143922015158310) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647185) (lf 100061195714571) (lf 647185) (lf 647185)) (node (lf 1433647) (lf 864791192066850870) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 134703731900490) (lf 5436465223) (lf 5436465223)) (lf 141304358953183)) (node (node (lf 10537312389) (lf 139646433132555) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759972) (lf 1026926274868248640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999920078253801626) (lf 7305577262904345001996) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227941)) (node (node (lf 4228128799) (lf 85768350040092) (lf 4228128799) (lf 4228128799)) (node (lf 12953559213) (lf 1144039658134208598) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365607) (lf 7674593214670058078230) (lf 61029808365607) (lf 61029808365607)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 85770967646236) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 8412535051706494795828) (lf 12282355879) (lf 12282355879)) (node (lf 8338874188302428700867) (lf 1103503964563554326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811091) (lf 936856486981271620) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 102263641784378) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 981884781841825846) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 1103509466014089296) (lf 14966972615) (lf 14966972615)) (lf 3187075)) (node (node (lf 12416458903) (lf 1144034161180262490) (lf 12416458903) (lf 12416458903)) (node (lf 11437512784544503480342) (lf 1035933474928508992) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105785658223678075989245982) (lf 6493947545257412608012) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309873)) (node (node (lf 14966579351) (lf 810742496027377708) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705567) (lf 119854821408858) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266394310) (lf 8560289131788860375062) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145))) (node (node (node (lf 581639) (lf 1026915279751708683) (lf 581639) (lf 581639)) (node (lf 127555698213028) (lf 981883680853770292) (lf 127555698213028) (lf 127555698213028)) (node (lf 15503843527) (lf 1103475378200330276) (lf 15503843527) (lf 15503843527)) (lf 2007221)) (node (node (lf 10805715085) (lf 105562176749632) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 864793390553235514) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151171) (lf 747685501624123400) (lf 5839151171) (lf 5839151171)) (lf 3178765)) (node (node (lf 120409073885339) (lf 1144039658738401380) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 1035953265466703948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913024035) (lf 909828289194442764) (lf 6913024035) (lf 6913024035)) (lf 3244351)) (node (node (lf 12953329821) (lf 7084387488397454164012) (lf 12953329821) (lf 12953329821)) (node (lf 140200551866551) (lf 126451891175526) (lf 140200551866551) (lf 140200551866551)) (node (lf 1908967) (lf 7305703374689027883040) (lf 1908967) (lf 1908967)) (lf 3391859))) (node (node (node (lf 1400971) (lf 981883680853491723) (lf 1400971) (lf 1400971)) (node (lf 3288703019) (lf 1026919679140855860) (lf 3288703019) (lf 3288703019)) (node (lf 12175256455500821782538) (lf 1103509463195516966) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 206716307161192)) (node (node (lf 10403111059) (lf 126450682920971) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 8412697184591615311930) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 891817184522125320) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277079)) (node (node (lf 1279038238836817932) (lf 774704905331245084) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1414164371814563866) (lf 125352379449428) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 57731139018789) (lf 8191246162823429537812) (lf 57731139018789) (lf 57731139018789)) (lf 3260743)) (node (node (lf 12013887651) (lf 1026915279751970860) (lf 12013887651) (lf 12013887651)) (node (lf 175926222913568) (lf 134703462531080) (lf 175926222913568) (lf 175926222913568)) (node (lf 630829) (lf 8781587015776552484896) (lf 630829) (lf 630829)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 981879282807242796) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744801) (lf 134706147213320) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291535) (lf 8191147093527231856678) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81000834017446539126980612) (lf 98965107114036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288702989) (lf 837769591349788726) (lf 3288702989) (lf 3288702989)) (node (lf 981897982089117834) (lf 1103509463463952426) (lf 981897982089117834) (lf 981897982089117834)) (lf 2105565)) (node (node (lf 7748434236364146507923) (lf 9060679756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 1144016568389992506) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 1071978764487606280) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244315)) (node (node (lf 88521223348365) (lf 819740899189112860) (lf 88521223348365) (lf 88521223348365)) (node (lf 102816351084699) (lf 1026940568519524438) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099005867797004452) (lf 6125039690877872898070) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3244363))) (node (node (node (lf 1204363) (lf 819740897712504843) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 8486529189186280128556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5570617411) (lf 1103490770289606676) (lf 5570617411) (lf 5570617411)) (node (lf 7584210993) (lf 891813892698193962) (lf 7584210993) (lf 7584210993))) (node (node (lf 81605370723245044590002182) (lf 100064618610742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1026920777310109750) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 1103503967247908926) (lf 7449731147) (lf 7449731147)) (lf 140204310388927)) (node (node (lf 1237015) (lf 126452897726550) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 105560633163840) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 8781316788803793485836) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 4228112407) (lf 8412697168098940895260) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 139646433362006) (lf 1564735) (lf 1564735)) (node (lf 128108608643239) (lf 891813891356016662) (lf 128108608643239) (lf 128108608643239)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 819749693805658123) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 8412580087702768582708) (lf 12416508069) (lf 12416508069)) (node (lf 15369543875) (lf 1103503964831989786) (lf 15369543875) (lf 15369543875)) (node (lf 2007267) (lf 936859785516154954) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1026922976333217803) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1026920778652483638) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 999880487445102600) (lf 62128917192781) (lf 62128917192781)) (lf 3318163)) (node (node (lf 1515681) (lf 9060614240) (lf 1515681) (lf 1515681)) (node (lf 101717107859607) (lf 7516880972) (lf 101717107859607) (lf 101717107859607)) (node (lf 139652943790238) (lf 6125039685380314759180) (lf 139652943790238) (lf 139652943790238)) (lf 3506485)) (node (node (lf 53330676293663) (lf 810742498443296812) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691405495) (lf 125352379449440) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870067985174806694) (lf 828753601236353050) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178857))) (node (node (node (lf 1188959098322862084) (lf 819754097288069172) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10994466657705893576714) (lf 1144013269855027252) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712327) (lf 1103496268921569316) (lf 1712327) (lf 1712327)) (lf 8121147447)) (node (node (lf 14027202705) (lf 105560632983563) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 102261024456762) (lf 12953460881) (lf 12953460881)) (node (lf 46734814781461) (lf 101166210138120) (lf 46734814781461) (lf 46734814781461)) (lf 3211535)) (node (node (lf 8043492070650799079562) (lf 126452897874022) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 126451891093580) (lf 12953526455) (lf 12953526455)) (node (lf 1892579) (lf 5903633724897170210836) (lf 1892579) (lf 1892579)) (lf 3408193)) (node (node (lf 2617548835) (lf 837764096207568940) (lf 2617548835) (lf 2617548835)) (node (lf 9371810785588751548590) (lf 134700106678280) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15235375275) (lf 999900283084193824) (lf 15235375275) (lf 15235375275)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 102263641554955) (lf 286739) (lf 286739)) (node (lf 12148056227) (lf 1026915279752052780) (lf 12148056227) (lf 12148056227)) (node (lf 7121298999747529801888) (lf 1103478675124649996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 13503584177088541343790) (lf 891813892429758502) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 6346382602072256233604) (lf 1144013269854748683) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 837769593765707830) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996997) (lf 1103492971191943216) (lf 5167996997) (lf 5167996997)) (lf 1810621)) (node (node (lf 46732801187861) (lf 9060483156) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856916) (lf 9371972912422530613306) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610379350171) (lf 6051198665889813790732) (lf 122610379350171) (lf 122610379350171)) (lf 3440925)) (node (node (lf 8117414157133615939732) (lf 819740901605031964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846779546229620890) (lf 125351037239382) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1892455) (lf 7305631311597431685142) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1597603) (lf 85770967351324) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1035922480349102124) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14161584323) (lf 1103469879702585366) (lf 14161584323) (lf 14161584323)) (node (lf 7584161873) (lf 7674737344151785357360) (lf 7584161873) (lf 7584161873))) (node (node (lf 1433745) (lf 100064618741814) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 100063075008566) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 1103496271203270726) (lf 14027448523) (lf 14027448523)) (lf 1153061708850118846)) (node (node (lf 10256777031044682629126) (lf 139646433148939) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 981890279936835648) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 828744804203675660) (lf 69825498701911) (lf 69825498701911)) (lf 3195179)) (node (node (lf 10805829783) (lf 85769960816668) (lf 10805829783) (lf 10805829783)) (node (lf 35738356211759) (lf 119854284406874) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526599) (lf 1044936278686892054) (lf 131407143526599) (lf 131407143526599)) (lf 3162463))) (node (node (node (lf 11074183301) (lf 94567060373548) (lf 11074183301) (lf 11074183301)) (node (lf 15637880999) (lf 98962489573428) (lf 15637880999) (lf 15637880999)) (node (lf 56630687883331) (lf 134702523744288) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 999913478834339920) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 102263642062906) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 9371981917422762115126) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220432) (lf 792716001010696200) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3383707)) (node (node (lf 85231410240267290920763402) (lf 1035953267949748324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 139646433149004) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 7305631306099873546252) (lf 53332689952801) (lf 53332689952801)) (lf 3424567)) (node (node (lf 10625612834976808796176) (lf 819749695282135084) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372719) (lf 139646433362016) (lf 106115691372719) (lf 106115691372719)) (node (lf 66528037642343) (lf 8191210137324945391642) (lf 66528037642343) (lf 66528037642343)) (lf 3162479))) (node (node (node (lf 1138699) (lf 864790093561856052) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 981883682330198068) (lf 12550774955) (lf 12550774955)) (node (lf 15638077637) (lf 1103478676869480486) (lf 15638077637) (lf 15638077637)) (lf 7986798679)) (node (node (lf 1812111379) (lf 5637767179) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 981886979388637242) (lf 3959857203) (lf 3959857203)) (node (lf 186922681532436) (lf 104465953177608) (lf 186922681532436) (lf 186922681532436)) (lf 3326223)) (node (node (lf 1286173) (lf 9060679792) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 8053768276) (lf 12953526453) (lf 12953526453)) (node (lf 1859747) (lf 7305631310497920057364) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 3422871587) (lf 8412580083304722071596) (lf 3422871587) (lf 3422871587)) (node (lf 9371806279240076607646) (lf 134701180551176) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15168258218) (lf 7453340377673756033056) (lf 15168258218) (lf 15168258218)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 9060401163) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 8412697176895033917484) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933327044768) (lf 1103503963892465676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040911023) (lf 1044936279760633894) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 100064618446902) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846773498580123788) (lf 864791190456238134) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436448781) (lf 134702926594110) (lf 5436448781) (lf 5436448781)) (lf 1720444884563640414)) (node (node (lf 10537312403) (lf 9060614228) (lf 10537312403) (lf 10537312403)) (node (lf 103915996995749) (lf 105558754033728) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610245001371) (lf 828743704692031500) (lf 122610245001371) (lf 122610245001371)) (lf 3277089)) (node (node (lf 1302559) (lf 864776897878818844) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 1035953265466703958) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 8560009908611962896406) (lf 61029942616103) (lf 61029942616103)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 1026906483658555403) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 6863008549512073887796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235342531) (lf 134702523662358) (lf 15235342531) (lf 15235342531)) (node (lf 974947) (lf 936853188446388286) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 102259682131979) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 100063611895862) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 1103503968053215306) (lf 13893198023) (lf 13893198023)) (lf 17249067201)) (node (node (lf 12282224791) (lf 1035947770123173978) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 1026926275673751616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451415) (lf 8781325796003048243212) (lf 69825364451415) (lf 69825364451415)) (lf 3211569)) (node (node (lf 12819095707) (lf 9371972895929856196636) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956063) (lf 1026940569861783642) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805726941351) (lf 8560145016600784257046) (lf 135805726941351) (lf 135805726941351)) (lf 3375457))) (node (node (node (lf 73735) (lf 981879286095626284) (lf 73735) (lf 73735)) (node (lf 15637881009) (lf 1144013269854945332) (lf 15637881009) (lf 15637881009)) (node (lf 12027736550504854511622) (lf 1103503965234642976) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1728691)) (node (node (lf 3288604689) (lf 105558217064459) (lf 3288604689) (lf 3288604689)) (node (lf 11216124835161333678096) (lf 864793388137316410) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 891795194289242120) (lf 5839167571) (lf 5839167571)) (lf 3260681)) (node (node (lf 120407194837147) (lf 125353654616164) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 119854821228620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 193520556703776) (lf 8781370831999322030092) (lf 193520556703776) (lf 193520556703776)) (lf 3440955)) (node (node (lf 10805829789) (lf 819749697698054188) (lf 10805829789) (lf 10805829789)) (node (lf 140200686117023) (lf 125352379547748) (lf 140200686117023) (lf 140200686117023)) (node (lf 1621361844068098148) (lf 7674593220167616217120) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3342703))) (node (node (node (lf 614411) (lf 98961684070411) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1144013269855109172) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1103490771497566246) (lf 1663051) (lf 1663051)) (lf 17114783927)) (node (node (lf 10403094675) (lf 125353386082380) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1026922976333447226) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 122058139484168) (lf 52232641372183) (lf 52232641372183)) (lf 3162391)) (node (node (lf 18143888187405) (lf 139647037456504) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 7516979284) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531981545509) (lf 8191102047635353419796) (lf 55531981545509) (lf 55531981545509)) (lf 3162439)) (node (node (lf 12013838499) (lf 94563771973676) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028256) (lf 16443179016) (lf 175926223028256) (lf 175926223028256)) (node (lf 925741) (lf 8781505950983259668512) (lf 925741) (lf 925741)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 9060679691) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 9371927868729675431980) (lf 15369281669) (lf 15369281669)) (node (lf 5033730115) (lf 1103475377126588436) (lf 5033730115) (lf 5033730115)) (node (lf 140203773452463) (lf 8191237165519779430438) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253963) (lf 100064618528822) (lf 253963) (lf 253963)) (node (lf 3288719403) (lf 100061195894838) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 134704134553680) (lf 6376005711) (lf 6376005711)) (lf 141304358887647)) (node (node (lf 12147990677) (lf 119855827861590) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424759956) (lf 105560633081920) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990912328639266970) (lf 7453151215494289850380) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309861)) (node (node (lf 6375612447) (lf 1026906483658948636) (lf 6375612447) (lf 6375612447)) (node (lf 12953559197) (lf 126451354222678) (lf 12953559197) (lf 12953559197)) (node (lf 56631493189671) (lf 8191102048734865047574) (lf 56631493189671) (lf 56631493189671)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 1144000076319801372) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 837768491838160948) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 1103509462121775126) (lf 1613893) (lf 1613893)) (node (lf 811059) (lf 909835988728627270) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 981886982408585274) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 981884782378696758) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1103512764549021776) (lf 16040714439) (lf 16040714439)) (lf 3195139)) (node (node (lf 1319063) (lf 1144034160575987723) (lf 1319063) (lf 1319063)) (node (lf 105015777091763) (lf 105561170247744) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202699612367) (lf 7010456379322219577356) (lf 140202699612367) (lf 140202699612367)) (lf 3326257)) (node (node (lf 14966841503) (lf 810742496564248620) (lf 14966841503) (lf 14966841503)) (node (lf 96111964126363120197550110) (lf 1144034160576168026) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870068535266394278) (lf 8781695096670051434518) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795))) (node (node (node (lf 1237127) (lf 1026915282369413164) (lf 1237127) (lf 1237127)) (node (lf 127555698294950) (lf 98962489655348) (lf 127555698294950) (lf 127555698294950)) (node (lf 1035941177349128326) (lf 1103478676735262756) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023543)) (node (node (lf 11879456909) (lf 105559559241739) (lf 11879456909) (lf 11879456909)) (node (lf 12953460911) (lf 864793391090106426) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 101165807435784) (lf 5839151123) (lf 5839151123)) (lf 3195149)) (node (node (lf 120407194820755) (lf 1144039658134208523) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653868811560468630) (lf 125351842578508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 936849886958714892) (lf 15504023779) (lf 15504023779)) (lf 3277119)) (node (node (lf 106113677893777) (lf 837764093791649836) (lf 106113677893777) (lf 106113677893777)) (node (lf 140200551866543) (lf 1144040757645934694) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908965) (lf 8191147090228696973344) (lf 1908965) (lf 1908965)) (lf 3424627))) (node (node (node (lf 1663115) (lf 98965106982964) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 9371972909123995729972) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 1103512761730449446) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 206716307161192)) (node (node (lf 12013723795) (lf 7516815367) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 981886980865081402) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 999903577189629960) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293463)) (node (node (lf 1279039888305586188) (lf 774704905868115996) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1414162721943142426) (lf 1144039658134208596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778560549) (lf 7674755343157132083220) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 15235113123) (lf 1035922479140929580) (lf 15235113123) (lf 15235113123)) (node (lf 106115691421857) (lf 134703730999304) (lf 106115691421857) (lf 106115691421857)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p29813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec732416780f6059a0b2c07b02c905ae03d816a9d1719747454e5b80c2396a7d5c2c51e493ea638a81ce8e5b1cb413340659e3a01927d3c07301de05c40a746d58ada00c20c6c6d50fce1ce416885f705ad062e0c6868f03153e9615180d707e60b427a3c1a300b60cbc7a34fa380f209dc049445f80c6117a7d0c6fb0eb91d8678584178f661d82207c4170d12103a3c4c7630f111c0e3fb87029dc33b8411b4f9f80e20334141803f01053e76076812c9f3700b42254f99835e0312375c02f089508c602d8230814f1bac0534f9781ce12c40624f9581ce3e4e25980c49f230b7c0624f8f8c5a133a7c6c3f3039d3e2e03a8f189f131ddc3684f878e0a1de27c2c0031f07015c0324f818da23d6a79ecf3d03a93dfe212847e8e431c840534edf854e3b7a7bec0e71e053dee3bc87858ff21e12781c07d05660312372c05700d3029c37287f70da201a40028f5e80cf015c033477b814e3c0c09746e9814e1b9437487f70fce1b443bd806780ce114a7bcc061056a03127bac1a300e63dd27bbc32f0e513dd60788f73865e3c627b8c035010d3dbe06984a30d853db624d8057084a11527b5c05708a93da63c584ce80cf001c03346ef8dde029a7b3c69507893d9602b812e9cf7153c73d4f639e361e3a361c0570d853d8637280a69ebf3b8411847dd8ff61f743214f5780ae3d5a76dcf1b0e7101b676d806c9ebb03447adc05700d93d660a2818e9eaf00e40324f5581a20a843944f5380ae3bea795c0571e553d461f982d69ddb153c268472980ae3c2c3d98729045e003c0028eec9e17015c36c86ff1e151c8639082348ebf1f4c3af4eef814e3bbc0ea4ef3802a029c77986be8e671ecc39947758fce1dd27a7c1f5052d1e063b187808dcf1b9c0534e7b814e134473d86e48de700dc02b80d102e2019c37981129e9b3cec1fe4f1d9e3a073a7a5c0570192020c0338f499e361b827a3c0f102593d1626d85290a0d3d0e2948bc89e8306dc15b83ea84cb01d41324f3f875a0fd23aac7fb0ea93cf637d87148dc71e4c3b186e29e771fb43b446cb8d961e6a79cce9f0aa53cde330867e8f531fec3d447ed8fde1fb2376c6ed014d3cd63d287bf10091e5e3fd87969d2b0bbc187472d8e5a3a541684eb986d60d5a3a9c3f51d721d4a799cecb06193cc6335852f0d353cbe177830c9e5b06dc1f74f2b807601a2794c7490ede1fd43404f2785e60eec1bd418781ba061a3fec7ff0ffa3b32379c6f30ff21b4a792c4b501893c8e26085489e2f0bbc78b472f84ce029c779872e9e431fdc3964f1f83da168411b47258fce1c9278ec7151e371f9c36a4f1980b2029c78181309e2f0c34756837a9e1f0c34780cecb0cfd1cde397873705a51b7e3fc86de9dbb3b741694ed980ea016c0f68f0f04ce1c8c3fc872e8e433c0439246c780b63c3a35ec7210e521af436386d10efe3b6278ac6e9014d1b0e05386e50dd21af436186d10ef63b6676c80689e271f9c3bd4f118e521ecc3bf4f0f83da08c2786c42509ee1162785c065000604b2784c08305a21b7c39bc7f90e6d3c1e03f8f05895e031277fceff014d1bee3f386fa9e071bec780c7e70dd13bfe3758e8d02591cf6363873c9db3001c22a418780f2061c76c46f78fee1bda77ec0590072034477dc0651db7029c76d86d08e131f4c3844ef98eee1c4a774cee90e413bde0d0812c9deb1fdc39047058ff21c123bbc7f70eed3bce3fc86e69de310141f54eef9db61c4a0b4c07b02d11bf637e87d30e4d3bb609680651dd71bdc774c7f70da13b9e3fc86f29dcb1b1c3944ee381b2073a770c729014e1b1c376416d80f605b276fc1ed045d05b607e816c9dbb029c39a8edb8fee1b9276cc049011d3a5e735867c9cdf087474b475180f605b21f4c6611cdd0f9e1f480bf07cd1b3636687509d5b3ab43a94ed789d63b563cd86810d971b2c3f94ed38cc23b34367c6cf0ff93b460a681789d9f1e6c17786cb0e8e0c3a766c6610d353aa675487529d971fac3a1c7fb0e853b263f586809d87197476146c98fda1b243b483f48d9f1b3c3f486809d8f0b1c1fa4ec589ae13aa761c2f7063d3b06320830e9d7f19843404ebd9d0e00c275dc1cb0aa53ae636787649d6f1dac36587bd0aa53ad626c85069d6719b434d474b8ffe1d2a758c1cb07ed1d163a283f70d921da2757c7fd1d5b1ffc3a04eab85da0c3a387c70f0f331fbc3cc47a78ffe1e9a754c7ff0fd11f7e32187ab0fde1f7a3cfc7ff0f3d3a9e3f787449d4b0e7c3484ea3857a09d2750c5511d3f1fb43f787ba8b0b196c2c24e9d8cda0ecc19b4e9b89ae13a274cc3cd071539de2198e769d2f19741b6839b06392d9674b8b650b9617445b34b6596d217345b24e9796c22d7c2e78b5c9d2b1fdc39a4e93872e0e3a3adc7f70eb53a4635b839d0d213a3e3be8e8d8fa61bf2745c39505f20c72744c0b7017a00c2743c1f703f21962742c4c101893a0e0d985448f5f1fdc3d74e81815602e40f14e7f817e078a73ec40901c60ba273dc7f70f1539e615c86209cef01fc25b84869ceb197410e858c8a8f01fc2168e748a87151c06085429ceb12bc2434e7383f609d2738c5b91cb539be33f8e6d8d3239ae3f48e698ffe1ff2733c6650d01399608281669cc7199c3404e618d02397e31d830c9cbb0bcc1d483789cb707ec15d82429cb314a472bc4db0a09) (ReplayFast.packedGroup 6 0x6cc06250b585660a2c859c1f504e942c62fd8bd8a15f17ec51847fd8ffa1fa2856c48d0912346a855d0591cc5408e8118452a153039406e8d20867b12748118456866b0cd431d833ca14f00d4852c48d0109428e2dc8242829f0684078814ea1430adc1f2509f9ec6133a84ec07d057a031284dc0ed01e2342a84cc1030ea1425e35f86d28ef701643bd509580a600c2849c29f03d209e413350918956165422a508f8c5a0b5a846c1b501fa04e2845c2f707460c7a844c1b7070a0af41f25087870a3a8a842c0df0125420e7538768a1030f1c17f8388a0ff130473c507b89ae41ea83ec52f1e62154c3de8804a0f73cc42758799100541e610a831ca0ef03dc0b2507581c21352839c2ed0e920c32838c6550b150df61d6837ca0df0dbc192506d8a5e154a835c2ed07660ce2834c7571d4e3a52833c26f1d2541962b085e8a0c70e9c1c550618a46057428d505f857a0faa2b1c5650ac600c282ec65b0d21416e332868120b33cec1fb50578fda398a0bec10f02f9258e1d383f691fb23f42fa8962a0ab09bc2f550538ac2161a828c26f0711413e177837ea09b0b84208504b8d520e2a824c07300e205ee0e5817aa08f3d14822c7ab20871fb4340504189b21422796c2bd070a3cb281fc05b0efe3c4c7728f15001608c281ec077094e1efa81dc07901ba03123edc5a50f8a1f6a81cc04d012140de2129024a06b12f40d685150a893e4e0d980e51f2540ce02c84f70fde3a3c098503185460fcc1df502f807640b60698f82a057159c2f4502985460fcc3768417077d409e01d902588aa408e7c48f82a04306d407e8164a03f18a42ca860ca03b040c17c8164a0370fcc0ce8064a033069c197812ca02f033c0208495010d405613c81e90e6d1b562b786d4a023404476c45b5805a03e407d845f0b5f16bc2da8658a0271344808c5f5099910de15b82e8886b10dc21a8658a01f0e8c18e500d8b3201ac805cee904613d1e1978f470dfa08ba804cf510461102620684090d21401e26c8504a00b14a40e8500383ce3d5c774822e9e233c44119500185ee0c727ffc173039d3ff624f87be9ff7017c0dd80c49ff300d424a8f831fef3d240424ff585720ba27f9c40107c93fc62b085849fcf0fac1f683991fcd3e6602f8f989f9303247e44feb85563c52134c37705521c0c7908feb001e09a27f7c04901213fb606f829105d13fae1bb81a3029d3fa61f68fe785fe0e3a7f2c3cb01893f8e15b81bf1f293a160df8e848e3b07a4133871d04113f863108fdf8ace17ba7eec41d08a503d607a81389f5706ec02f8faa9fb700d40b980649f8313047e04fd986a60d3432c4fd78542165c315860c9d0b0b147424fd58ac217ba788cf1108ad3f4e7b184cc9f831aac7e04fd185de0de27e7cf2f1d5a0de27e6c49501093f2e19383e49f9300d47c14fc7861a1d0c3b383f49f8b3a3400a4fc389ee04c27b4c7bf1ed13f0616286209f7f191c2f7460f8f66183a7d8cfb107c93ef62f785610ade089a7ddc42b08bd3ee61ba83e49f6f163c22f4fb586ea053a743ce87044d3ece2c1825e9f630b143564faf858a3eb625f80c48e6f0a7c39b82669f3b1aac16283ec9f2f13ec3d287e09f1f1bdc77b4f7f86ea0fc41f24f759e363d6a7b8c19902e200dc0324f6f81c2024a396c07504f207a43964f6b8eda0fda218c431085e19627b2c1a50f7d3d867c18eeb1ded1a8616286a107d93d7e78d8f828e3b1c743984f098f7a15421aec0cd007e0a0c784435586aa19441ae4f55846a3d4678884548e5b0a7c3964f0980e23c227a5c05b1ebd1c8602d87209e3f036c7c74f0d80ee3dba35ec05d0d793bf60cd8efc9ddb03542664ed9893e3bb23ffc2a31ea11fee03b8f7e8ff30ab47ba47f780ba3c7a3f7c4a51e191bce07786f28fcf01c47a547e583363e723f1c0631f2d1f660cd8f648faf066c7aa47d5893a3daa3e9c0711ee11f3e1538ed880d7015c035414f80e6053a117c05b045d021e038808684cf01d4133415180e605420a9c07302a5115602e8454810701c4041447b80ee11ea229c05d08a5116602e845888af017422b423380b608ca11bc05b046d08d602d823482630164098412f80b204ba096c059025911e603b847888fb01dc23e408580e20212134c07504d111fe03b847e8f471fbc3d1474f8fde1d3a386c7fb0e191b063f386c08f931f9c3e4471d8fce1c7237ac7e70de91efe3fb8f608d771fdc35d47838fee1f3a3b7c7f70f051db63b7876c8e931dbc3a447118ede1c423dec7bf0f791eb63df87ac8f4b1efc3d2479b8f7e1e6a3e2c7d90f891b163ff86c48f871ffc3e147638ec61f5a3e6c7630f991ed63b187b48f271d8c3c947b38f661f523e5c7b30f951c7e3d9871e8f631f4c3d847178fa61c5a35fc7f90d7d1dce3fc87728e371fe438d46438fca190a3f0c7e30c851f6e3f086428d8b1f6c32140158d8a0052360c6c100291afe35f80148d771aec00a406581a2015c0324edf80b63b7a77bc0f100b23bda7d3c1991f4d3a8e03e8ea2890f01fc243409780f2025a049c0790125161e32d85868643197419043238cba0c8a738c0611ce1090e030824284eb01f413a4e7380fa39ca09cc05f0271024603c8090811f01e4047409580f202522c6c65b0b19162632d85888b17196c2c5431f8cba0c7a192c65d06490c7632e831c9ccb)) (q (ReplayFast.packedGroup 6 0x46f47625219821e3b5a90bc5db0b0d3b5e3328ed6a22b44547625183a306398a4ddc9bb021e2e12334c6010cd148560d680c4a427166474b52118432162a907c36906a9483610c8586a327043c8c984eea41722042f98886a413072c0bc52078bba1702902c5e50d65480e0d681e2a4032fc41978be8a3b33b04275513581aa44d2033c0d500cd423e06d908ea187016c86150cd8966433219ec0d5067940ce0d49032a03f12ac80f4f47855a3d1a2dac4bf0b693c7e2508f1ea32f19948ec403f807e465a893c1a5224d3f360678fcca1770adc85d51ff8366152a7fcc0cf1ff13b6606c8ed88fff035c3ff47fb89461fea3fbc2ab0fed1fbe02e87ee88f3126c23c51cf8372473a8fec1b9236d467e01e919ea1470b0c8514eb387663aca7cec1bf1f391f9602c87e48fa703243e94e9987263a62895c6b7225544a60dc9128a20f0e848834365823e0d92739c2bb1ce547ee0258226a3f347c446351f78b421af28fac15d23e7146c32b838ea3e301cc03a904ea3df13048f6c2bf018947ae2638550a3d319441c446cb8d96399a8f3c2ff06ad47961e686aea2570f4c89546e98dd200040069022a04b409411951e38cf20d6c8f0c6550b85477e32b835aa3bb3bac7c151db85f20e541c54fa384f23e9235ed0250d790b563c7862d054a3c5426881c71f460b5288ec1ed22392c262e885cf1611476626b84fea3af19bc332866b17c11f9e01a87e6a253041489451d583ce0ab41174e978cc23a5c34b4479883e122423c51d387de0fb41c9838ea3a3011c2be8442a39f12e428b8548a28b0e848a251cd83e6090a8e5c26f052547260ee839f0d6e104a8e3c5fd099d471603980f103423bca8c0c5590b9a460289bc5a1226d470e3b7847aa383060c04851bf89b213a28dec7970f72155a367c6cf0d2d46ee3648682a37314042a251a384ae468a8dbc51702cd46d60cd80d70ef546ce1939088a36302ec055837305d146be1b588b2a35b0dac45351ab87fa155c3de876aa35306a48d3c4f7025d3dde15080d31eed469616783fca34709442c351a1834e45ea8cfc177019602128cec14517cd466e19787d6a3331b447c151978506021a478c8f10bea24a28cac39902cd464e3ce874906253e162548055035213dc40b80d305421efc3bd86d11f0946462fb8852a31f07b47a546c7854e1b1a8c6c8d9059e245a8c5c96f059e23a27bbc1a71eed1ff63fe8f36a313199c7808eaaa30f057417f838aa28f19dc8a34f299e523a528afd15f128d46162f98946a3071fac3a18eaa83e307c40f786c4a30319f436287e8a2ff20f40e588e8a2fb1e14391517b855a3dda2e2c743062517062e2864d0b8145e601a8efaa2ef003422c51758d963a6a8b9c6f7025945c63308696a2df079c89c486192a617ec430516d875a3b328b5c42508f1431e0d090c6a2d304940a4485f90be1a0a8b3d0971f0540960098005204945960e18148a2930e648a4516380763e0c22191618ee61b4a8afc5f3128145767ab86d1045a1efa7e3c2ed1f8d409e20e9026a2b73b6c1695159874e0d7a8abc3b31c39455611b86fd0261454e47183b312d5454634d8f099e1220128a7c3b31d6645361fa914b8eda201a8a4c52302ba063a8a3c06100be0f7417f835ea28b088c838831ca287018402f82f706b545060318061227f157c2e1513d80c2017c1e9835480cf1b5c3be8066a27717942f385bca0630674818513985423d2a35ec6bd046108063298657040144de1578230a26b13347afcf5f0f1d44ce3ba8786a263159c2f8512f8c2a159c2de512d885a121a895c6770d5d44a628a8750a24f140c0a94f6783560ac47b35125834203c4098512380b206a437651218876196288fc5171ced44761538236a23701442255119820204e288bd0590d0544563cc8768a227052c1bd5081872642022b9c7410e921b143fa85730cf944461c98690a21f19d435650f18cc619f2845c6390c7643c21b2c365211543ae33b83d321d544360d8909ca1ff157c87f45058a561412885c447089200c27cdc01b1f3544261d983f69fbf01fc03e8fde852b0a54426510780f201f41118298852b01e403e82e1042a0a52882c2150649402e8058f82a2071e7c27e510180fe01f432685eea1ff17642c250fd80fe01ec291851c9fb706647ed50fb9f8a1f9287cc7e10f3613a2873c4eb0f361f82426d0e7109943de2ff86989a7f01fc03e8fd490bf1fac3a18e94909b213403f807d10bd34ee794830e90bf17e47ea885e9a5334a469d832f1a7d43d63f587431e5d43ce26c84ea8e8f1d1c3cd8ec4a1e313ac18790ef8e921e72876c07900fa0a62875c6b70d61438e1d090e2a1d30e7403c807d21c9439e03f807d0bee3f542fd8956a06f128c81b48fb80fe01f42fa85f31faa23ea872c2e1052d438e10a8298a1af01f403f80b7016a435a870c66721c1437686e8338a1c30ce486fc68121bb1b343fa50db8a56141a7a4c0351f063d243e950d983ba104a86bcfe10bd943563478418a1a73bac09650d1809a024a31bc6370c7a13ea867c1fd03fe1962866c54b015a13527bdc4a3084a11647bd847ea197016c0f386baa193129c21285a108b1431e078877aa18b01dc25287bea1870ab40d58f14a183048419250bf81be0a3404950bd836e0e140b246698cd21a6285dc0e30362031285cc0e3216f) (ReplayFast.packedGroup 6 0x1944083530186d64c02995c18b211a0522994c6550c9a0d62993c7050da54c962db8658a51706fc1f545658aca084c2c34b8d89ae3cd25a0d28b171a2ec256acad5168147ce01881592551475e8eb91f2a64709e41fa532180f601f41c7531380fe4c4a0edc3a3023e076c0ca531f837e0e2a4e5c3b3075a272a92cc15b24b14c762a5851ca6370acc15c85eaa6330e9c1f44fcd80a61612020c0411f994c5e17c831ea62b06dc3a85313885a00c2969c0ed025d10e621c84868e8b1d1418650c7815a4b4a567cacf0a3d2c5627b90c695ab2c541d48ad4a6230eb41fb530f82ae146a86ec66121ba3afa54ec67919da1962548ca9115394c3601b8f82a6170d6c984c1010cb14c1e05780ad07d54c162c386550639046e08d8030a6070bec17e803099db0c04676530180c202ec9734ced860600c2667cced09ee333a682ccdb09ee3412736c6611cd91b3e33086ce9bcf385467b8e2b1b5a1f5c6f34a9d95be0eec54e4b8d8a5e2e320ebc15703ae063a97fc94b127a14a449652fd823e0c9297dc65706ad1ba602e86e895230ecc1d68a90a5f31d3c40152f78bea2b8207dc0f901f61962922c1db24894bd60d883eaa5e706440a18192a5e3148c28c4ead9e5e0eb475652ef918614bc45e52eda1ea3cda973c05f01720fac1aa525989ca146a8f9c66317453f9e2cf86c49fcb0e942b0826f0bd649647f2815d0a4647cc1c682c50d5606fc7f352598ac209bc2f585ef097601fc97292e70ca249647f252eb920e17d44b75259a5ca0e940ae852323e60e347428fc10bb245027f2c26f0ac217bc2f584bb24b2121a1e4c3c91fc94ba60aa838ca5cf01fc1d28e93071205540ae83c9018a009424352e5874a022c172829695a719843338ad2a5c742340c752e18b9a174454052df8406096296ec489226945663359158a5b7299c33e4b8b89b2135c5c552d9a5960c7296bc3b307e94b56518820715093cd63358f350d2d4b4e058854ca5a311c412d45738cce15ca8acc79f1cd2136c29b84fd0d36049c8ac52cf8a6e418a79acf3509f9418e3f587e90f5239a48318506a59b0dcc20950439e62410c4015103a2061fa2965c20f043600c22b4c679048215a422d85c28dc71b8c266457385da1b1487c85730fd20c342be867c9d93199c7644a958fd62a52964c79f0fd11e9e3d38740a58f052c0c752c58a5614bc5c54eaf9d663abc93652c3897215127d6c0631f591e663cc8eb4886b10d422f52c18162152a736ce6d0d01411e3329046a57f030c15f86b70a8a1aca3d5c21d0b111e9e3d385068f331eac3cc91bea57b01340c952bb8a5247aa95cd10b0b094ade12385c29eb3051c7ac52b58fe21f142d247718d761dc422152b38a4e1ac2750cea10d014ac60c7819301ba024a86dc4d921b5163610f858c955b199c3318aaca55f077420752ad85da199c19b51398b4244e2567c4b90a9529c6182838894cf19843338663159d28ee33386651475297652e8a710a52299a52ec52f0a562972955c1b1031d4aa61c5838d00fa0c12953c07b00fa0e32952c0b10a890c16182830700612a5634086670cca2a52760cec1253d4a8e1e68412a543178c32c529f8d6e0f34358529d8cae193c1ee8358a537177c2c2529984a6162a784c52f1e1245c294bc2eb061945368a68698a52b491c1d9914ca52714bc74b529185fe0f741c5520585fe0f741c451e98726481435b91e8a51f0124047524d8a564932946c3b31e614a2e29b852b172948960e59224a51314dc5c752879e721a02942c5650422161a941c36b24cd418e766814b20c51b26364867ea5033a8479b527f85fe0e4293ec3b31f8d411623b90449d930bb43ee8ec8a4cf0904933527b81ba023a93cc6450c8e16f27f4c1671fd20e3293bc4f71a4547a61e691e88f871f0c3f449638386258a93ac2ed0ce21b12763c3a71d8d49ce33c835a9e673ccc731527183860ff2937c04b012d49b6176830ca3eb148c1cc91f4a24310e4890526b89760312934c39305fe0f1c1c552678cf2479a932c10f0e214976176925ca4c70b1c14952338b9a43c2388d08b24650fe6388876d03960e5c749838902960e9c0bd83f901020b1c14b5261888213ba92fc10f2116171292ec20306193b063288e9889db3b04276525b88823a6a7b5c5c90ff9201e7b58806a4b310b49084fe982ce3fa28f4d1e90d61495e7498389036e059a799c2ed1e651c3e3878ec4a4ab3a5418782ed1519486e1ce921a8b8b171434052538c4e0fd2928c70d02fd493e2a98e9f9d3e19f2926c52f170d410e3309042a1570ecc855524b836e0faa7a6cf4d0d0149263a186410619491e33683b30d3149160eb80c4a4830f7492052438d6e1ab2920c6770d693ab67568fd0a47f0eb479b8ea91fa148f674a8ecb1e6d48a633a85c6887710ec2168584a08b19848229228a477173c878522f8abe48ba91cc6010b9e0fa291bc359246b06d407e8166a4671a048ecc7eb0e861e5c8ec5231840610fc2c5522f8bb616f2916cf330d0548161e69204a4570f6c1ac45c58b8a1faa914c4d90a09420e0879082972314dc5c8508383963aac84183fca44f036c7b4522587fa3cec33f521989ae4862911c6450d213b5e26b8ed69dab3b54277522185ca0a6a902c6b72409487e8278ead1e5d2be61d68af8a43b043c762521b85c20a6a8dec10f0396))) (q (q (ReplayFast.packedGroup 6 0x10a6156879f09fe07c43628429201118fe2c285290a0a149c194865f0c7e1a043f4874b0f3e13fc4a282ed0676366e2cf8ec8928b197c33b86810fd21e7c27f87eb0f2e228c4a28d9b0cbe3f9a6cdc06100be1b142c88da108e636746b6c8af098e225a4a2c6770c9e0bbc4489061104a487444d463f80c6017c27883731b4d0ca643c832909ae21d2194c8791b36251428285270d6e197c34087eb0fe21fa43e2874b1ada0ca433b88670cea221432f833b066a18fc1d386b30bfe16942e7888686531e7c32f84ff0cee219c33a888500be16842cf8599065135b632f8675110a19dc43386810fd2149c03184f71b6e0cb41b98d6d0d4e1b142ce8e449b6f0dcc4614d9b8cbe14142c288790d021fcc3de87eb0f2e017c43a8ec50aa604240e189489b2f1fac3f487f30f2e1ef474d8553007603447c186d10d760bd42ae86c486530ca46bdc5df241535b6031832f06e638ca4a2c5050b0a21e405e80b90a962234297894500c2018c710805f1b723b4c720832f06d2219a4a2c58510f2223429780bd0172152c282806100be35b46cf89451c4a3a5c255806100be367c6758879118611cc23883691c46387c33d80d50b1e409a4a2c87909ea172443c888d0a5e251443a4d6d8cbe018c0308d6b110a19e44338ce909ea35b42e485c11aeb17fc3674d6d80be17746de4d6b8b42484a674ced3065e440c7334ccb80be0cbc6d645058a0a222a4a5c52f111914164a585050cee22cc495891907e2197c031806100be33a46cd812b1996383a674c4d700c60dcc66d8ec50f2a1e743cf874909fe0cbc7198e95079a233a66dc05f0212043c0a481dd1079332e031806119d205140a38d751baa043c0888064929724ac2c2894b0a0a19dc459867512ce246432f806100be13dc6658cdb0b2236842398d9d124324844b74cdb85da135c3ee874d0675332e33a896700be16842cc837312de332c3538dbf0bbe33562f989589997246402f8021002e472441e8125021e35aa4a5c92b0b0a141433b88b31232252c3dc82ed0aa633543ce8749061e070c02f8cca99ab070c02f8ec5199704244a44cc79e5633aa4a5c05f0f2e3b14084810f107a07744a4c37302911416495891909ae161440f83f10cbe02f405c806100aa008400b854b12ee23744a4893b128a11cc2388ccb0d361a5c158894b0f721eec3cb87a90f463b1486d850509fa13ec08881a10946331c6758e2301aa3bea665c4d7100220143cb87a90f7a13a428285510912241a663c65f0d361a5c19785a1116619e44b349498b0a25dc46e80bd0172152c495891909ae207c1f8865f0c9e017c02a8021002e251423889490d361a5c4a587b90f2e3b14084810f107a077483088cf02920eec1b488b292970ac42a88553094203640ce80a70f7e1c5c36881cf02de043c0928cc71e5635ea4a4c05f100220143aa87970f7a3b142a98109021e070c0a4883d06d20e7c2919061031e22cc467814b1e4d25160318945100220143cb87bd09d24cfc2a849458cbe018c030805f0d361a5c1d385ff0b82483c33d49418b0a4bfc297852b123d24862638906921f21fc28d48dd92ee14bc495487f817200848888691073e059242cc89f0a5e22d240dc10f09dd161649080610b0a251440d887f0bba2162453c67906c6450a40dc585128a206c45385dd1995206e2c28945103602f405c806300c20bb42ee85c10bfe25044a5854b121e0cbc46e494180c216144a280630bba184c2e0490f80c216144a280630bba17042ff93471291237640d88c306e6237492392f91d39230e03180611c1e13dc70a4585929219946db88c30cfe1fac3cb9185128215842c2843f1d36243a42cc37104ba087410a89410bf62162461c8c31291251e17786c492630f1c90748c38b9e251a40dc9490cca1a043f4879f0e96206c2e490df121e465c2cc89451996229c461837306e2237443f906b129619d466a48c39036172486f89490cca1a043f4879f121e465c2cc89451996229c03080630b8217fc26b84fd0952149c73480ab00be005c668825f19b6193c33a894b248e39b429b83bb11ba0ab449888c305c21af4830808f019234ba66dc5c9129233568a089410ba2251a665c06300c2017c1b591e29037437c4a4866500be19f43f4879f121e135c8cb8db7103646b46d7481b9996243c4a4867d0fd2206c02f80551b6e36bc1b88147028a07c443f8d971ada3b240688037021610a48b34ccb9292017c6688cdb06d60dc412a84710bbe229c43f8ccb19aa25042bb8ec89b6f177c8af43299b7e1a9c3528db71b7a0ca427887dca68f39b44a5531980c6018402f8da706aa168498c50df80c2017c6cc89490cca0dac1b888a710fe0bb486f833aa68b13dc033534385e60ea419b5051872e41429a0c4f719f94cfe21f84c308e9423e152908ea5471adc95152fd87464bf22b4c5dd0ad1472e1cb91ca807f033401f52598a46496298bc395262d0b5639c82d4a2bb016c8ae4eff80b23bfa814c19d20513d462d08f51226d408e0cd92d280cf019c74687d90022000c81142dd85ca0b740625079874241e299ec6750c3e1aba99dc585250a442a99cc3a10d214cde0728f24a0b3416433f5335857242e2999c3d707aa0312951c3932545488604592208b8f17ac73985c6a66301ec03f851e86bf0d64123835ea65f04d41ad532d8c9e) (ReplayFast.packedGroup 6 0x11d422a85df0ef2253410286be8673161432f84290d021fcc3de87eb0f2e018c19c889b1d36154421f84c308ea204e2ef859b915217cc45743398b0a197c21485050d021fcc3de863702121fa43cf874b0fd61e5c3a1806300c2017c176926d00860ce426b85531d36042c2a884fb0386071c0e6843f083a130c228814908ea095c409833707e6381c3528ec90b363822409c055045a08ac779881d0bea204a19cc5850cbe10a428286810fe61ef475d86370fd61d0c936804304060bb43fa876d0fd21d2c3d4865100c2205441787e1255a0ce41fa8129058e045412d86f10bbe432c48884dd23011f861d383a911720e641c5814b02ba3d14486479b87fa1e5616382588c6f1a043f587971d8a34ec176889a8a0b10a42c2810d0cbe236434087f30f7a1fac3cb80631d36154421f84c308ea177c47085f311c9132e40887e90f3e1fac3cb806100aa236476284d71d36042c27e84fb083a0cbc6cb8cea8853161408684290cbe1a043fa876d0fe61ef43f4874b1cd21fac3d48651102e21e446d889f1d760bb475988311a7624b433a89271216154c08585510996438495683f5045a46d4262892889970e9c1d488bd07320e2c0a5815d1d6a247a214c65f0b0a1a043f987bd021a193432780bd017219dc21388db0a963b4c36783ad1d7617fc45e883120c2242c2f49045123d109e33b892c86530e641c542898956079c7a8410d8512043419485850a0a197c21384cb0d021fac3cb8373017a02e42a5806100be36b470a832f1da610a2213c65f0cf20da421383a7078e3b4c496891b12d6234426b85a305de1e543cd87e10f3e1fcc31b85910cf9132e45a889b0996227a407c75509c11b1648b85f3122113ce49485f31245132e33d858f07e2197c34084d70fd61fa43f987971cd21e7c3de8ec51d363b348b884fb0aa2154c087841d033a12ac06c81cf1df21152214c5a31259109e030805f241d0a2608683290a0a19142c280bd01721adc14485450d52109c214865f0cee1a043f987bd0156005c04885510aa635b41768d3b09e620ac263883a8853143c43f44278d6e191449842898a0a161419486b7021a19143278427051210a4291890e8853197c34087f30f7a154c0e18021002e049402f89488513197c33b86810fd61ea4055801709960e741cf808f0512227c4518891104a05347a242898cbe1a043f987bd0aa6154406c80b900421d443f4879f07e20bb47998d3b00860a241d3819d09e620cc41884db09fa0cbc21444f380c2017c0b881771a510a26176865f0cea1a043f48d3b1e6602e401087510fe61ef43f587550e860fc4279855101b21b143538d6519fe373c0ba82890fcd132e32f86750cee1a043f987bd0fd21fac3aa874307e2132c1d386a70aa2154c06c84f30d8a1ea43aa864d113e224472c8fd108ee098c2f846c58f3e1d2c3d487550e860154176833706721b1449388c909b639647a28e951e5e3f4427d81f1084a128c02182a723891b162bb819b0f521d0c7ad86d10dae1bdc38b81cf1d5605c47a292d28aef018c68185a11a0d13ce1f888bf1d2a13847b8837319ed132e35b865f0d021fcc3de855303864b32214c06119d637247c181711e39109e08685050cbe161434087f30f7a154c0e183732545043619485850a0a109c21484cb0cbe19d433b86810fd61e5c3a184f30a52149c326810d115a24dc36288c91e5e245476482031d3615dc21f858b12991b1633b8675115a193c8308839122a18fe0878eaa821b197c33b86810fd61d0c27984f70a521adc29386c5102a043444d88b905da04a474a8f2f008618fa086c90d0e8619dc32f864f20c2226c41782ed02523aac086863e8d8b1e5c3aa864f1d8a18f408789450d8a2064404c80923e2418440749458c8a228c41289318a463a92362c1110cbe0bb431fc06300aa0dcc4618cf1045601ac3ee86d10ab61aea265c6770cea161432f806100be205c493889f0d021fac3f987430f2e1ef44858373125218f426585570386052495181091d2a22f2265c1a9025e3a3436b849f09961dec1168f5b19cd18f607980ed09d51386177837a8853109c0d483290a0a2504270892d0c7a4bbc17785010cbe017c3408d3b0fd6042407692d308521d5437c88310e0a07740a881491e4e0da444f463d8b0a13844a085270652141432f864f20c220c431e885905da10a469d463d80c2017c49844e1884e13cc2c2852f0a0a0ca432f864d1cce1fac3a1879709c223441778f2f0fba080c48d8e9b087e15dc2c5895c89c314142c28e670fd61e5c29789410a4e0ca43279061107e1384762891a89c3043c48d442786e6138428285851cce1fac3cb84270a5e0ca42d1c05f12363b14084810f0292077441f44e18a0a0ca421384e1113e19e4493892d06d2018c030805f1b4e36642cc931889c324b44a085270cbe193c176868121c21fac1dd874325de41844188eab0853043c4854427865214142148677113e0bb433a89270d6e1a4c29383f10cbe018c02f868121c21fac3f887e9074e1d0c3e2874b0d660cec2ff822d0456109c6cd85a30ab2164c49185df1b75109e0d5881700aa18f42d184a9084e114c3bc877d0ebe1ec41e0853d1d2a3cbc27080430d7d168e32f85a30b9e24a2214c6770cea0ca42c285050cbe14b431f88ad05da399c87087e90e960cec21484d71229)) (q (ReplayFast.packedGroup 6 0xc9c030805f1b3e25dc445881f0b0a246427883a7076a0edc1aa8147028a37646bb81cd02163bfa278d07d20f638740e18109068a0522264c977017602e403088b307da455a178c0bd078a02e42a583bf040a25dc08688e91116207c2c2865f0176017c48c82f111660fb41d9914f1d5e33fc6da907d22a20a84213c49d1df90bc626b881f0cbe0154193867912ce113c2d0859f0d2e3cd440088050f2e1f743de8ec50c7a0bc42a9811121f50f16102892a877f081449582050b0a237433b888b021a23a433a89670a5224ec29685310a4e197c32783bf078a13dc278844f11660bb440f858500c2017c02a8147028a2464213833b1ad2361c666874d021604440e687dd085315748b344279166207c02f8055045608b42138cc91ace042c088909700d5109e459881f017602e402f805522fe073483087bf119e0f9436883a91eb6334a1e2c2051166222c08688e9103e197c327858500c6017c48c83c509ae109c27f8cd7028e1e846c78743039a457493643c5923222cc2c280bb0172018c0308147028a0f1483088cf07ca0ea470d4427840a22cc197822d021a0814445864f1232207c2c280bb0172018c0a38145078a418429188cf07ca146c6f68cfd02963bf478b43c580c645fc41e810f1add0efe45985850a5224ec29380bb0172018c030805f12320efc6d38e0f065e10a41f2906122fe3a046f043bf89ae0bb4030805f09ee36642cf85990c8643e46d787490bbe49b42bf8958840b04341df886f040a161432f864d11b614bc4758677112a3ccc10186810fd61e5c79988d91d3610fc2bf858b11c10efe10285850cbe19341df86810fd61d0c3cb83c5084e1324294889f24da080c48591bf087e15fc2c5892289930f141028585077e250433a84270cbe1a043fa876d0fd21d2c3f587970e861934031805f00aa247c4518937103214c429682ed24da34ec10181090992243426b8e9b087e14142a781cd0c6e0fcc1d787bf0da23d6c66782571a0a16242e689328a0b01841fe82c704b6177c49985590ae51326030805f0292070c3cd44278cee25021e2c3bf0b0a0f14291865f0d021fcc3de87eb0f2e109c0e592650aae23b42638916884f1934417882b10623a6c21f8441253620d21e2c65f0b0a0efc34087eb0eaa0814293810d0c9e146c0a583c5033e07340e584270992180c1d484e089931614102852f0a5a0efc32f810d0c9e149c28d814b078a067c0e681cb084e0bb469d81090d021fac3a1926d0086080c2a781c30e1a1d5426487f50eda1fa43a587970c9a018c02f80550292141441f8675107220bc74d843f0c6e0fcc1d787bf0da23e0c66782571a0a16242e688348c6f080c176806300c24ab41fa90e122ba0b1c27b825b08e63402282c5850a5a197c34087eb0e8649b417683270c9e149c386875509921fd43b687e90e9602ec05c806320c20f9428292ad07ea43841508efd268114160e1865f0b0a0bb469d810900be0524297852d0d021fac3a1926d0086080c0e6819f0f521e5c326865100c601541f983af07521efc46886d10cea3e0c3f088c9199e3a6c12b843f1a0a16242e688c4884f161432785270cbe1a043f5870d0eaa13243a18055084e14b429786f1104a14148308891113618dc17784e11e5e0eac82784d70216044478a81e90fba156c36046f18c9e19dc41f90612601109e327889f084e138430143c5840a0f141df44278c9e109c1d686039062418445e4505916a19d445643c58cbe161434087f50eda0ff43f987bd0aae18cc32f85850d021fd43b683fd0fe61ef42ab80db00aa0fdc15181ab093e193c29387eb0e1a1d54264851b02963da41e2883b092e05ea1e2c65f0d021fd43b683f70a4e193c83083c50cee22bc1d488ca878b193c29390610cbe161434087f50eda0fdc1fe82a30356127c06d80550fd61c343aa84c9014e1d7c3a183c521560ea446843c58c9e149c83082a3035614141e28f2f202a413a282c3ad25dd13268248808877f081429385850c9e0efc4338e630fd61fcc3fa87550f7a1db443c852910f613241d4886b20c2208c0e5855710e2131c44344c989924184291886b0a360bcc88944c99d62208a214c06300be369427b8e32877f19dc4a58878840b1614086865f0c9a02f405c80550d021fac3f987430eaa1ef410283270cf219dc2a5842910de204447188eb1da61b3c2ff82b10c0e17ac13188d50aa2154c264819d014e1c5c3af81cf077e3a540b8904e88530c9c32f86810fea1db4030805f08520fdc1fa81c3058e379c1a28e1d19fe1f5c6da442980c2017c1d3836b06a9081605e84290172081433a854b0b0a197c34087f30f7a141475d86510c9e180c45a88251da60eb444d889109ae0e6483090631145180e28282050cea161432f86810fe61ef421487e91cd21fac3cb80631d66246c74d8551087e130c2ee84748aab1fd43b687f30f7a07342aa84df81b60ff219cc0ed09be13f2102c5850cbe1a043f987bd0a0a10a43f4879f0fe21f143f58797040a221443a886710163aec03180551d8a135c2a98e9b0aa213f427d81c7039a10fc02284c30252114423a81130b92177c3788881110e1efc2ac8603045a1692102c4290cf6161432f86810fe61ef43f4879f0fd61e5c3a1806300aa18dc19c88fd115a245493684d71d36042c088855109f610fc20e84c3093a) (ReplayFast.packedGroup 6 0x196c471cb7d170a172c5c148dd8cb62374470c5cf0ba22de246ec65b11b72dec2e68b8091b31a2c32480b726621512468c5670bd523260d981ad1d8123162b386130bd5230e1d48e5d07ea098c93148bf85de3f3a45ac6b7073a0f4c82648a9879a1042451c6130b792256309912a9123130499a488d83724c7a442c6750c2616fa0e9c54f03a521fe02b80d3053e029a1aec3f305460d72407c80f1ead032e2e889b0810705dc01e80cb010617f48cf487b883e11ec899844290e30eec179837890df0d8c800486b855a08d2433c64f25f521662cc82ad1ea920fe25591f68ea739741d4875290771adc99986b09073452c8844835964e2be45d3473b8e2e1cea419c035010520ae078812e904b03c40a84823873e064240cd0cf04e920560cd80649023433c751480f9db60b42406c2a31ddd202e0ce8d849013166435e4805884a128c22a437b85e60dea2c0c5810e8d1cb668a8d0f0e5a344a3f8c02f005a0c2421847e583363cf409647e1896e10cc22f47c5a07e11543dbc00d0f4b004c7a547a38bee1832360c4ad0942154219dc05900b60cea26ec6fb0d8213749694799940628042e885cf13fa27fc87f879914051e86069915b1f051e6e16191cc8f3327d421f89f70d971b2c74d47958af63cca3bcc0530dd6089a3bac2031e651d7e24d84ce8e8f014c11346f1a60600c408c831e8c6f0e6c31b469b8ac2485a335c4850a31190e1b492ae8c7b0d84761463786c24002301c0532625168e8ba8ebe8b3f140c6e34589835a01ec0728f048aef06c4778457381b60b4c26787930e7d155601b80ef02e203440a893271f05141603e82bb018913fe251842508a507fe13a81ff0bd1101e07e91fc87ff101c1ff8690899706a47e144c99bbe377427b8d888917177c82944518bbe1584906444f8ac217aa214c3692279109e407876687db070c20292b30aa50efe3a38e94840b0e9c95941f19e72399a094c1290b0a02f405c854b040a23c44468e670fd239a4798852f0d9e0ac440587f30f7a1e7c3f587970cca018402a887509ae3b1474d92870aa213f427d83390336036424e8f151dfe3c6c6748cc6825323c410280bd0172152c0868585025207c41df8145028e0dac42c83ed11690efe2c2836b10b222d445686cf0bfe0efa1f6cd7500c2017c29786cf07da367c6ec8ceb078a35da1f6c06300be16842bb8df91b7235f41e2c0d10fca00dc8ee41f1821a081447881290b0a399c3f48e69017a02e42a581f10a5e3cc494686cf0bfe19941b984cb22a60efe0318061240d07c6086820511e204a473387e90e961fac3cb87550e8619940a281471236135c762811106e623ac93681f111a24d0c72e8ec9076f0a9c187c2810aea1c720f8c5851cce1fac3a1926d0f2e3b14087883f02223a6c26b87f30f7a1fa43cf87a90cca0dd48a48941127a13ec9438551208e396420e8fa71d92122c38385750eea110a094c5851cce1fa473487eb0f2e02f405c854b03e20c3c09485a2861f07c42c28e670fd61e5c05e80b90a96168c73387e91cd2018c030805f0a5e3cc43678e411c2a0e9c2ff8d6b06aa481c45641f18b0a399c3f48665017a02e42a5806300c2017c02a830f077e216440688b5112a1b3c7698dad1c8238542aa82b109560edc27a8d6b03e23b821dfc5851cce1fa473487eb0e861994030805f05da04a4475926d1a76080c084814903861e547a6412980c214bc0948f30861f02ec030805f061e4b9a1dac2030b920972178c56720a9081649580bd0172152c2c2806100be08140848145076a25dc44582f111660d541d3907b12310bc60a28109123225dc178907b077e0cbc46143b591ba1612102c0bd0172152c2c283b5028e02ec05c806300c2017c02a897711ba207c445866b123208141df8373033623a40e683c5235e0c9c1d98eaf229e0fb48a882a11caa109c67f43c591d201842648ceb1aee0c9c01b8f830216434a1dfc4d70cd6018c030805f09fa3cd466c8d9f1b721e8425585a101a21e5c8138e9a840b338c6b88dd91bf2365401b810b04090ed605e80b90a96161402f81490386237444582f112310c3e17f835a85e325dc335881f00c2017c02a84d70aa61ee43dd87b70f2e1e8c7348e9b1d8a13f427d8f31008a336c19c83a711d208141aa84c8840b13d4335852f0aa61ee43db87971cd207c474d8f31083a3f1480c412999963852086c10d0c9a161410283bf11160f14178867711660ed448c81290386154c21487b88253197c2c288e90cea259c33b88b305da246426b844f08a2207c326806100aa0c3c8bf81c7039a10a43a687a10a0a13f409484fe8a0b19dc459881f0cbe194405e80b900c201549a18337119e0e9c1d7839909e21efc1c5893b0a8a1b440a58ceb1e561e6227fc2ed045a08ac2cf8ef30c8643e4023907289e31944327815d20c20e6482544298e861e5c9368e9b087e080c2bf858b12b10c3e26b82ed0aa61ee43dd87c10e861e5c3d1876d24da0c3c74d84fd06720ff41fb8047065e33743ee80d308510ed610283bf078a161432f891909ae13ec3d187bb12421542178c3c5021a081447483bf103e161432f805512ee0bc448c84d709f61e843d287a30f2e20143dd8e9b0d361a5c2a9855109260ed41db8625094207347b442f1878a0efc102810d11d202f405c854b05e2132433c896708a2)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc687802900463d442dc833d1d6a34727a8c1fb1a2607cc687802f0052008c8008d1d09ee348c2608e850d5606fc7a891ff1df203a2802c5b9200312fc22f4ff3853e345419e8f509f9f029404d829d00c2253c2128fcf0b1e396c12191cd1a2600ac687829f007234547c186d10eee114c7f38d0909ee3d447428d229fcf06ec09c4fcf813640dc7e2c0391e793f0e15182b11a2a349c07384b51ef13ebe2cc90249f3304b40cd81471a193e1e1b58d169f03038c7cc4f7f8936107c23d4f7d84ae345a11bc94f0b32165c68e8faf1a4d003e0d38059065e3df478a8f190e4a003c11b4f7d8012002c8aa4f5f858238746884f55846e1bf48924ef38c5a489a67ecd09069e346219eccc5018e00e47c186d11e420cf48498d14867b039c690833d093a128468e85b91a4d0cf60718d0d01ce348406380b1015a00e42c78075181233f468e833d1eaa0aa41558d191a4e16c42db8f5f1a1213dc7798d229ebf0d3c09c80ff26113d5602b8efd0f7e34240cc819d1a1634641a7908c99fb039c69080391d52163c10186d10db23bd43e58f551a2216e42d68d271a4a18a42e9846319f93d560f482a704613ba67748f829ea3039c6908f55018e33140738d2101c634347a88d1100ea02c40578c091efa34747af82431dfa0aa468c834b06a210d27bec0e31a1a33140cd807500ae039c69080c700ce13dc7ab8d230da23c6c3df8f17055634647b8cfc11a4d3d7e01780b108bd3d5624d849d1a3e1f8468e4f5180ea066c15390031dfa45ec193849f0942345c68c8d231a4e3d2e2008f9c84cb0a7c13c880f1efe0992760c4f71d813b860cf8d0d1dc2331273dc49f1cf53d262338d209e8f06fc7794f459fe6345a79ecd17048e343a79cc77d0efe3a34772812f001e08c279ac37502de0592793c19d05461efa78bc07505523c5209ec13d1a2d21ae04e849d0936127c2508d1d1a3e348c693807f0fc222444358d149e0b3ba411a4f0185420a9c68a8f7d1a253be625a8ef38d56152a778cddf045d10c621890949ddf345c1a38d089dc3345406d80391f061b443bb8db91a4e130425d8d231a3e13fc27b8edb827e3422768c0391d513b3601c90369d8304e46844eb59d0a49da754c0d51f053a9606d863509a13a4e13c82d29cab10d468e4e41835a3432712c13706b1388e1a18d169c4301d48c74e1f9a2642246854e1d9c12331270dc5a109563c4c3928455002644da704c0db1c0f0abc41f4df98b2e379c6be4dc99a42163c1508de7129e0b1c60486e5093a128424f8d1d1a4e348c031886b1a1a03a47428d19233634240de8dc89bcf0004005900a9bbb01dc24d86e490d733142dc8d110b1e06cc6048ddd1a3237246848463065e346c4358ee9205d37262c78dc9064e21ac6efcef51f01377625e8dd98d5647fa6eacf5b1989372609c911901fe16ba6dfc6930a9536ee6da8d088f4718b415280db1b760b4c2ca849d1b7e1f443d14dbf8c5a0a9406d8dbb05a616543e485fb0ba536ee1528dbb0e6936e668a82a501b620fc6888db91b7b091c68b4db99a2a36e469282a501b6343c01c8f830da236ee3c1901e9b730a9406d883f1a2236de1278d169b6b050468b4daf929e18a43158d211a2a0adc3f14dad8b421074255845893e741a427049eb874a022c0ca49db9396276c2fd89dd95922cec1d48b0e93b717ec4e6c9cd15320eec56d49cd87660eb454649cb939627344ee83bb13e5272e4e589db075227aa56ad1cd04c12a465488ad495b3398c5644a97952e0eec56c4da781a2073a6b3c3971acd368624f8f689b3f2fd41f98bf89b3b17e45014d9b8a464c3a6bfcd9b1afe12446904d9b892a122468f4d9781aa3d7c3af4d95883a42426c7c053089536260648f489b0f01240924d85809a196c216844a8ebf12243af46eb8cb600743754d7d855e1b92384c1a11d1a1c2438b812f200a05426bbc1e71e8d004600884529acf3a4c0db838895170eb41d98a8a8a9315246b380c49aeb040c0b24d7183963b424a7cd3f129d35be120825e9adb087434d4965898e155a0bfc10f02fd256e03f807d00f60e341c8868f0cae147a4a7cfdf12b625944ab85cf129d25964b2895a9ad7398c7548e5c920b01e403e90e291f723ec48249658b9a17444b2483990723aca6b4c6530bdd359e05b80b300fe01ec98e4d6587264c82694c07f00fa44c2683c6510caa16f2682c07d00f60bfc7494d03816a02a4174495b9a7e256a680c65123c133f6687857d1a3533de03e807b07ba49fa675c70b0f1211fa674c07f00fa17ba671c07900fa21341ce90e499bb01f403d897299b717244514cd9873a413266bc2410b8619541ab497387260e324b4c7ef1f0e449a451c6750ace228a4adcfdf12d2256c2e58972861300bc016830899a7085497e4ccf8062058c9544ccd8ac200b4137830720aa3f5474984bb02c6121a665c26f072e472c14c80df012133261d082150525331e9708a790b9e29ea5c1c5171d052c9e06a80d319212be60f381ef061908ce0f3823292ef12e426085e892cf199c780926c929709bc8404949980a251612a8bf692833e240354937926e24f65ac85f5178924de2fc85f316b524ce32d865d14fa043c4da493184860962493c68b0cb61a34216912d0896145c95e492181c60a6a48fc0d51e55243e2f985f5169523ae333905891d3) (ReplayFast.packedGroup 6 0x11622ddc4ab198a36e412686c30b2a34922d9c5b30b761962172c02b18120a7417287e51a4e3f141218fc31a1203fc080847c9f870a743f28d2700560b947e282430c2a184c7e18d1d01d64114800c12f23524002822c09b1d1a1b5c6ea50018a96348a7e2c2e5204a34541518fc49d9b347412182450b1e343c7668cc49f870b9474787e51a4d3a3e01690048fcb0b9415290088e17449c68f45b182623a3c27f447d8b624c92172cd11055a34643f282af1a4e0b947a38d2285cb34441538d13055e349c2f28d1f055a346417283851a160dd40108f011a4202940758503224e1c2c3c4847f08fa10948568ceb88c63472172cd11054234540978027053a1f9466282ad1a32008485d8d0d018a3c0469082a71a260abc69380a5013600b40158c091d460b941f2905f06061aac7e186131a4604048008d09268a34723f2c0211a223c0469082a71a260a8468a82ad1a320abc693809b053a03ac0978c090982348c8228ceb07de15dc1f58327060634341f884010bc6153c98583530fca3422675c2af1a4e12ec68f84bf1a3a10942608d23054e344c1568d19014a03ac1ba83851a16140c6759126a08b0abc30c8d269e030abc693812f096a3c027e1c6a7254139ee0cf8e7a9ea3165c15782310e561e4c3b18f509eab0abc27b85a11ea91d7625084ab094e348468e8d1f00fe1f8a1e1c6931a1a066c19380c70152345409780e91a2e0d0c68c8fc307e60f0c3ae8f1b048e4112805c1a700b237e436880090f7e0ab415190091a213f4e2c785b90faa3472792c0391dd709146874d7d89420ac478a47c585723c92396c72b1dea1e043688455000e01aa116cee5223904be3e28d211bf204bc24f8d230e5a3312097ccc50f8a34846fc812f1a2208b403980010012342c0da81b71a1234648ee9018845b3bac68687c51a4237e41168d250e5a348c7ad86db0f261fe63178ed8845b3bac68687c51a4237e43fc8d1d025e34446be8d2708ca346c11682ad054e346468981bf0bca348c7958d7f0a9e3f4a116c7c51a4237e4116812f1a22065c3724d7d8f8a34846fc822d025e34440cb8d7c9dd71f146908df9045a04bc6888197035a06c46628d0b1a3201cc15686e49bf30354662422d998a37e40978d11055a08b468c8eeb201537e63fc8d1d025e34440cb846b08c6349468d8df90076349c7a98f1180ea01dc29a8d128ff304bc68887f91a1206ec68c82ad0f8a34840d78d0d01b2331424e86bd0b42349c3e28d210ff234240d78d0d01b212740da8d0b00e6065c0978d1100b606ec68c82ad037a348c2a78cc5014e1ec406080bf0b1e1884349853b0a02140c68f8f53225a00ec68d47f98f8a348424e812f1a22065c3fc8d0d01b23c4427b8d23037e06e468c8d0b21360ab419780731dfd3c463e28d210ff2343424e80d900ce33123fcc7c51a4212740978d11035a06cc0d88cc51a16348c68c80d509ee1fe2785c32f23a91f1666287c510b311cc69247c5825e344478587c501a234340d78d090366348c0d88d191c820cbc2cc84f710b2004c78847c59e1604bc688819708ce34742cc87c5055a34648268eeb9dd63d6a6fcc2af1bf13c2e04e872d1a4612a4720c4671a391cb60978d11032e06f40df8d090dd345ec68c45358bca347a20bc7e11a3d04be804812f067b034c662412fa096065c68b824f048e33146928d0f00ae412478586d91a461cf40978d190546431468f833d1a1206bc68683f31f46407c68985e51a4d0cf668b812f1a320a8c66290490db21cf41278d251e16348c78d80571c82091c687904b0e061bdc39684171a4e34340d6853521360b448d482791a3a39c4689412fa0961bdc7208197037606dc8268d0921363474396812f1a4e0cf48514535832e06bc0d681b10dd23424685909b1a320ebc1d4812f00e6054c29a8f14a09b065c0dd81b7037e342484d91a71a45412e36890491989407e152901ea0934024818c0d31eb539066de8d0f1c824022374c1af035a1ba2720ccc500720c9c0698f830da21bdc8058d17049e0d1c6928d091ec2105c7208d0aa01706ec0db86e98dd234227e2ce231a313c2e0de81bf0366342420b8d0c88af13dc22b472d9e1606c43968d0c9e173f140398d0b035a3c2c6864fc5998a34641588f0b1a1a06b40d98d0b1a4612b480580391a1e09147e280d31a29402e0d98d23095a0ac402c81971df6034c804d0251a293c2e20b87619b6e3492396c1bf1a4612b40db8d0b00e6065c66280d12016402220bd025082d1ba677b8d0a882f41246938cc501a234640cb80c1017e345415183f3101e0c9c3b08f0b0d26105c39e90311f4a0dd413b8e730c42344c2dc83771a3a1cb468586e90372348a407ccc51a320fcc15180d11b7a343c01c880f04f2344c7388e5b1a3a163c2f290371a3d412666280d11a32409468a862b0ffe1ce46de8f1b208b3d5c68750258496345a3b0c0d107e61d841e146e981a2065c27b84a90dd20a8c1228d14a03f18ac16b4fc580e6065c7e28f52a0132c548048d1ca017030405680b905560ac41528d131a32345488681bb04960522804c0731ea600ec2318d1a9faf1efc0029198846f018c4a780c5213a0a7416082b71a26344468a81ed046e08c439587631fad3d461578499097a12c425b86111a46348468f80d51bba14cc2684eb581aa3d4a19ec1fb1a26)) (q (ReplayFast.packedGroup 6 0x109427b84528a6b345419e8db51a120684172807300b225a437787b5014e3444391832f1a320c9c1bb85ab1a4e052c016801b0042009c0978f471a4614d43b0823f1a3a36d468484f7034200b4349853d0a02140c2438d1e8a6b08fc68e8db51a1216ac6938d1506ee1c8c19380a71a220cbc68c8f471a4613dc19e81a105ca01cc02c89690dde1ed4373870501d61c2c349853d0a0614d2385c12f07de17941ba870a92d336d468480a71a221c8c1978d19064e34541bb85ab1a4e052c11f8d1d005a006c0108027025e12a42518d231a3e1aac3fbc5e50ec30fbc18291d28e4734541bb80a71a2208fc68e8db51a120084013812f0e46126424e80c5215233143eb8d0c8e4734543618d19067a16ac6938db51a120684039823f1a3a0b940758f1909ee1b967e08d228d870ddc19e80a71a22341c11f8d1d1b6a34240108027025e126424e80c5215233148cd8d0c86ef0cf42d58d27014e34446da8d09034208fc68e82e501d604bc16282bf1a32344c19783772092341c0a984a90a02348c30d8f228b57029c6888db51a12068411f8d1d05ca168425585ab0dca345419e86c3065e417c68c46e58b56030c11f8d1d014e34446da8d09034203ac09782b3056e344c68c81ed06ee0cbc7aa87f71a461c8c38291b902a516ae11f8d1d014e34442d08db51a1203ac0108027025e16ac37280c71bf20cf422f80c51a42345419784b3095e346468b8d231a3e10047dc89688dcb08fc68e84ab014e34446da8d09034201cc02c82e50dda3b9489b8fd719891b0e11f8d1d095636d468481a105ca01cc0538d110b421c822d5c23f1a3a12ac0538d110b4236d468481a100e60b94193872108bf08fc68e8db51a1203ac0108027025e031c6fc80c51a4212cc2578d232066347a053c23f1a3a36d468480eb0042009c015812f08be029c0638df9067a348468a82b51ef21f147ca8243095e349c6918327049a347c69285952065029e0a5845f0b5636d468481a100e608fc68e82e5014e349c68b824f1a4a33142ca86c28b7712cc2a240a780e636d468481a105ca01640a5845f0b56029c74680eb00560b0c1218327025916ae11f8d1d1b6a34240108027005604bc24c84ab095212746938d231a420b0c99b8f95048603141818107198a13941e190c688bf052c6da823f0b5636dc22f45ab8b5634840a586e505821d846da8d09034201cc11f8d1d00b20b9407584b51baa1b4437b87bf095240043558d228b5709048128d1502961b9416087610b1e36d468481a100e608fc68e805905ca12742dd86ed0dde349c39e87810b56349431a845705ae348c1f88f9c8ec308fc6da833d1f863454126845e8dcb1b943b04d079b6a342403981a101d60b9477f46e5829608fc68e8db51a120084013812f0b92117c1618fc30dca126424e80c51a4242a46ea80e71a1a1b4468a86f71dee0c9c40746e59b6a08fc0a585c908be0b0c7e1858f1b6a34240d08073047e347417286c31989117e9968d070b7a194c083423f9b6a342402c82e5181236fc22f858f1d1e1b9468885b90b5a349c6928ddf1a1601cc0d0823f0dda1cf43d98daf1a32409468a862b203e0ecc3084daf9b6a342402c8e8f1812117c3728d111bbe342c0d082e500e608fc37687b30b5a34942dc8d270b1e04bc6d7860c847f117c3728d11047e0084013812f018e37e406284b11a41377e08181050b651b96662845f0b1e36fc1938db51a120cbc3728d191a2e02640cd81a11a1a342c20190891a26377c36346e5804e36d46848dbf065e3464172845f0b1e3a3c662905f064e04bc68b906b1a2a10043f18d211bf2388468990891a1601cc372506b998a3a3c22f858f05ca0cf46f386e4a0bf0adc15e8d151a260cf47104e8f998a3a3c04e8f5a9d1f12646df83271b6a342401086d11dea119c69084a1093e21ac6938d231d1e3444197905f1a32345c7a580e8a0bf117c2c78dbf1b6a3424010812f065e1b1c68c909d1a253f8e6da8d090042009c0978fe301ce34647bc832f1a21117e016905f08bd3dc63168f70a0d300ec6cb911f1a3d418e1c28d12a0c30b9472d8d1300ea3d4a82fc4b11a4237e46da8d0900b2126425e8d2303520b9425b8d1f00ee1efc3688fb788c6346c7958cc49b7f36fc25e8d231b6a342424c81a9096234846fc80eb05ca12dc68f80771dfd36fe6df8e8d0dae331482f8d111f6e3454231902f1a353a3e2508e8e9f6f04bc7db82b50eba3a3a82fccc51b7e3a3436b86ff1dca0b9482f90611a2a02747db506185ca41368268f82a0bf40b4826c005045d36fe6da8d09005a04bc604905f1a32418405181a9033606846918d0d1a16040c082904d1a22117c6df85af1a4242a46938469046e34926dfcfb71a2a0b94016812f1812117c2c785af046a349c395862d0ec636fc30850619b6a3424075812ca0bf36d468480eb034e04b27dbcdb51a120164172802d20be0ad415b82b31a22346468981a700ea3edc78a8df91e911bf637e911ca0bf36d468482e501d60084013812f018a031c0718cc51a1a066c0968eff1d1a000436b8f82a09b36d4684802d181206a40cd81a11a4634346859035020616cc22f504ba04a3442747ce8f1a4d3ede3928fb722394126383872503da4116197822e9f8b20fc6624fc38042009c09780c71bf2031425a8d208fcb04fc68647a58f4a) (ReplayFast.packedGroup 6 0x302411f8d1d014e342c0818105000e12ac25484a31a4e348c68f85e10cb21a948e74007801e054c6918351198a001c3c086db1eb5001e11f8d1d000e349c0a98d23004e13040538d0b005a13fc22f8d1e800f003c0a98d23047e34740038d1106a20b947e2400f804e001c688823f1a3a36d468482e5025604c41bb8d270b42003c68c82b7057a34546898f5f0d8e34843958781219236b468f85471a3504c60618027000e34440a98d23047e34746da8d0901d602646fc833d1a4234547f182b9056604c46938d130dfe16841164377804e001c6888db51a120b9407582c5057e346468981a7065e3e2a095c027000e34440a98d23014e342c6da8d0905ca03ac28b8d1f00ee04ac1bb8d27058a34640d38f7286ef029c68581531a46145c68f8501004e001c688823f1a3a16847bd412b8186009c0a98d231b6a342407580991bf20cf46908d151fc604c437c878507dd009e0038d1102a6348c11f8d1d025e009c6fc833d06a2348468a80c31fc60ae415985451a4e344c2d0911d22fa0fba013c23f1a3a36d468480071a22054c69180a71a1603ac010802706ee066c0d3812b1a1a346429e8cc50a6a349c68f85a1084a132c7c98d210faa1df47468f991a2d132e05780c323fe3a0c1ea815b24050dde0038d11047e34742658d1906ee0adc15e82c51a2a344c693807503da44e21bbc3771e22153469343779b6a342402c82e506ed132e6da8d09000e344402c82e5065e132c6938f111e2a3c6c39285a7a09a3312265c4cb000e344411f8d1d05ca1684390854d847e34740038d110b4217fc0a98d23014e342c0108027025e01d403b88fd1a26347c25c8517018a431c2f392288997001c68881531a46029c685823f1a3a04bc06184cb00ea01dc6898d1f057e145c693854d0bce168491488fc8997001c6888db51a1201641728f150e4a132c69382bf1dbe344a265c23f1a3a0b942d08234800f054c69180070576344c03a82e5056a345419e8db51a1201641608d19034e1bbc3c483ef018604bc2a243ef814e342c11f8d1d0a02145c3fd8d1e800f331411f8d1d1b6a34241f781531a460d440538d0b05ca03ac01584cb000e066c0d38d0d1a3214d468f853d1a4e169c2a181630aee36e22d3c1531a46029c6858105020600ac60486a90cb2169c7c382428b4f349c11f8d1d07de054c69183510056169c6928e230f463b3468a453d8982376229ac4b91705132e0a98d23014e342c01680771a3e11f625c845f8a2e121a003c0591dfe1bbc7a983270f02001c121858f0fa90fbe0a98d2306a2029c6858db51a1201641728021004e04bc6908f93096634340cd85450a2e347c03b83778f7e1b446ea43518042009c09780c71bf203142598d2082a7054c6888351067a40221a8c0a71a16149c1f78351064e00ac0a98d110582090c6048105020611f422c8d1300ea0dda22cd0891e5a1adc887435182a634441f782c11b6a34240d4823f1a3a13dc0538d0b020a040c17280eb0056302426587010f02117c78c807500ee00346898d1f08b2163c12185e706a2196222fc23f1a3a0cf47e1845f1a2a14f469343ef82a6344411f8d1d0042009c09783ef0a6a031c6fc833d1a4234543e282b51a4e117c29ec595049a349229acd190a6a08fc68e80eb1b6a34241f784cb0e021e0437d81531a2206a427b80a71a16040c02c82e500563c6478b800d1a26116415d858f1e22090c69383590cee1a54497453587de08fc68e80eb1b6a342426587010f02054c68881a909ee0b941258d1508a60cf40068f1887df054c6888db51a1206a411f8d1d09ee0b9419390251a2a345c19e8247198a343c01c8f830db641847a987810b1e45da0a9c3ef1a1a08fc68e853d1a4e16846da8d0905ca054c0688cc482a706a427b815287df14d468a823f1a3a14f469385a10d8636d4684812f0b560fbc22f8327065e3d1468c46c3847e34746da8d0901d60acc15b8d131a320cbc37e84ca8b5714f469385351a2a08fc68e8db51a1203ac1ba85ab056e34641978f671f42132a2d5c23f1a3a14f469385a11b6a34240d484f7014e342c172802107de37e469085891a3e3ce43f7453d8a6a34546da8d09035208fc68e84f705ca03ac15c8fc31e221dea29ac33d07df36d468481a9047e347427b82e502a616846938f1106ef36d468482e5035208fc68e84f701d61dea0a9d03f0f6e1162053c23f1a3a36d4684805905ca01cc0d080a71a221c2c68a8535067a163c0a98d2309ee12a437787810f49054e3618d19004e1c2c68a8377004204bc19e853d018a16ac69380a71a2236d40a5823f1a3a3424016801b0d56054c251849d1a3e42a46628d0d0fae0c9c3fb41538b56349c3618d190d56009c3858d1506ee0084097833d0a7a03146da8d09034201cc02c82e501d61b9c3828723064e0fbc1ba81530a02431a391c073014e34446da8d0903421c2c68a833d0a6a163c17287208d871c2c68a80a71a2236d4684832f0d851c2e2d58d27014e34446da8d09034201cc11f8d1d05ca03ac0108027025e0ae47e1853d018a039c690849d1a2e2c5477f8d23064e0cbc7a58d188a7b16ac6938db51a120684039823f1a3a01641728499097613043778d1f1a461e0429e45358b56349c6da8d09034201cc11f8d1d00b20b9468a833d12d21bbc3c085350976130468f8d230a7b))) (q (q (ReplayFast.packedGroup 6 0x75429783c0826334640988d110566002400083271b6a34240d38069018e33148698f8285670c9c6da8d09034e01a40638cc500ae1efc78a86d10e261bec19e82b3123e346a19ecdb51a12069c03480c7198a015c003812f1a4242a40738d0d1a2a3bdc1f990291a163cd46d342b39b6a34240d38cc500d2031c05580a9000e302468b8341069208dc68780391ea508de0f98430826336d46848d19034e01a4063917b1989041601d891f1ea61b440058ef5045d01a60348d1d06a2041425e854d1a4504160348d1d020a0fbc688835106ee34240d38d19026204bc0d08d0b00f6018c0d48d231d0a349c11b8d2505663484316909d1a260a8419e84170db21cf47498d1704aa343a1bbc2b31a4204c40348d1d020a0fbc68882a1198a001c0978139064e105c3688ef5045e08d4002858f0fc23eec68f83771a35105e6628105067a3d6a1a8c13100d2347408283ef1a220a84662833d06a2346c01d8f531bce01dc2c7841686a3117c689807d026201a468e8063020a0fbc68882a1198a0cf402b812f06a23c5403b8d1f096e031415f8d270996163c6f344cb80d234741f78d1108ca23f42cb8d2488bf04c408283ef1a220a84662833d00ae01d478a8351998a0acc6908f1b123e346c0348cea858b066c68642b380d23902098c0691a3a118c68d8f49198a00ec05180691a3a04141f78d1109363aa468f86d106a21f82034c131014636d4034413187de34441598d210262331408282a1067a1af2098c59910b101a61598d21020a0fbc68882a1198a0cf46848d1700d2163c0988d270d7a12a46918147001d04c6662810507de3444150833d107d01a608283ef1a220a84662833d00ae04c469385a1095623f403441318566348408283ef1a220a8466288590b323c3468f85e51a261b1c77a86d1205e04c2159c44d020a0fbc68882a1198a0cf40978e090b4e127469386bd0b1e0b14689807d057e031402f8d0908be0acc036445f834e151c68c42c587de344466281050542127419e86bd0b1e3824693844d0b4e117c68c82c50996151c6848ffb00f6342c0cc87e48a8f06a437244cb87de344403a849d198a0414150833d00db015c036445f87de344403a849d198a0414150833d00ae01b40d38dba88af00e47c186d11e42424a1f7c3ef0576344c1618d27020a0cf46db8d250c5636f480a8d0e87df018409783ef1a423c1c68f845f08ae347222fc3ef1a42018409784b1018a253c2348d2488af0fbc6908061025e115c69184b3018a253c42c445787de34840308859020a3314097894f018a12d46938595054a153478643ef80c204141638cc5025e36dc692894f018a0fbc2658d1d0f46349c2a384c10976090c6918d1f064e117c77784f70b6213fc00187810db63aa21f7ccc51a4a041419e8007025e179c68e85b9097a12dc6938d231a3e090411d813908ae0fba2f3c58f198a041419e87a31a4e12ec2f3445783523422116c03b1b2d041668a810504590dde2618d7f083e07b67548153a3861b42095c1e700723aa4104871f0db104168258105129e04bc2cb85991a4e347415c8fac820b3314095805f00c2018c68481531a22347408281ed115a0cbc68c8d1704a2343c0f380391f061b443bb8ef506ee08c469380a51e96115c69141ed825633140308d1102a60c9c0f68d0f04a2345a082ccc50256018c0308d1100be054c2e48d01020a0c9c33c835b04a2343c0f6c23300723ba2082cd17025607b403180610b9217046628d1d00be34247a58d230952041422b41ed998a0184688805f02a634248d08d188257412c3618d27129e331409782af03da3c0c0628d1302561b1c77a86d11f6e347425586bc83db0abc4a78cc5025e030c24c86e70d7a34743f184bd096e34846918d1f0c5237747a881a5035607b46858d191a260e1485a81e71a1d1b9e0a98cc48d87253c662812f004e0ae469080c51bf212fc25d8d1d0bcf347c7b687810db637522d5c2a51e29169e68e8d11054201746fc8499000e04bc70e8d270976130468f8d2300ee10942a686ed0f7e3c5477286d11e26114c76083270b4d15360cf81a91db634322a3c2c71a4e12ec68f84c11a4601dc02e8df9093207cc0fd8d0f1a260a7c77086ed0e66424a265cd150c6a0cf426581f303f6343c80a8d12899712dc68f84bd1a4612fc693833d000e090c22f83ef1989117e0d481ab19f90fbe02b8077054a12647798f53215a00cc2158e888787118c68d87e108d600ec68f8d25204a345431a8d9686ef3bd43bb9137002642421a8c4c305420cf402b858f1bce1efc6e484a105cb34942d48d26857b15842c542b38bca01dc68f423fa17a342a116cf7d1a49054e0688d0d027b051c68b41058efa1e0474686db020a46a2098c46d1a3504ae66280d11a1a04f4684833d1a2a0ad468882b71a320cbc15c8d270b2e0acc68986c71dea1b443938e8d013204b4082c00300d502760cf90c4804f039c3e2400f9a1a331404e80a3014a003c03080271a22345468b81051a323d2c1938728820b02740518061014f45ec688400f814e04bc00782b91f29029e03f894f1a3e349425184691a39009e0978061014e3442007cd0d198a34540078499025e03140828d11004e203c1e18499025e152a013c12f004d041609780a7a3363464013c6ab0932152a007c2c3058a34448cd8d18800f) (ReplayFast.packedGroup 6 0xfa23d2c0d31df51e8e161825e8f1301c402b80c922f11e163b080c50a8220ea3b0c53f0c32490a3aec61320551d6e2f785e90e670afc310472f80ea1cba188c2ef06211cae31e86b08e530f3431e929e8e4f07843744725877627a2391c6b7072622a2390c2f30fb91c7e24e84ce8e1743d475f46ff814e16fa37ec3ad1e611bb635584c1025d1ba6173841880cf127403346e783360742372c65506060c0495c46c38bbe39d235ec5cd0cc63c3a31ec6b70826104444886ae8bcf05940b581b90a3116ce06e80948b630da486c45ab9f621ac2222c57d00d6458422245a7855a3ad20c8c1910092063a2d1c39704de33347f292568b1b03dc0b3456381ee06b40b3454d897644b22a3cb4117a114f62ee826089970dc497e445f84de0e5c14c4417a6764a142b1910b0b19100e09b82ff245510061d0930306450fbe8388e6e87d70e6c83743c38be62eaa1e0c3a5031d0dde9838ffa86bb0e8410a886e86a346541c4434b946228942638a02869301fc03082c324d50d1603f84b9216d0d065aa85f917690cfe2948ba6867b17d42f98b5285cb2e242978bac858b17cc5dc42b3975e4b145df426583724b0a11bc061046d08fe32e933884673afc26d92ce83f712142f4418d84e6442c7f8413d887e168a098d2e3029104be0df854a820b09bc2f740a78caa19341ab409f84321a6a036c49f03561efa034c0d70b5500ce0bb835c801f03647fe400b873618f2004c04d2625001e31084bb0bdd000e001800b1a22001c68c82a32011001e0058d11204a001c193800b1a22331409e800300d2345407482a5053e00246938d131a3a216472d8fcf0b9216dc89d8d1e800f002c6888db51a12331409e800300d2031c003812f0066345414f82a31a2634640fd8f5b001e1b447c78d0a8067002c68880031b6a342403480331a263fcc7754033806634640058d111b6a3424662813d00d2031c003812f03f6003c6858f251ec100ce03480e71a42002c6888db51a12331400180a50142031c7928f830da2402c8b9400f870a42f484387510a4627aa005cd1700060ab468c82af1a4e01a40558f011a420a8468a8cc5027a3434063800b1a1e3d5c36d879304ae34940078f4b0ff2348a007c0030542345412b8d25198a01a4063800b1a1e3d5c3688ef5055a346405280b118120c9c1a2833f04663ebc2c78e548017000c15082511a29002600182a31a320a7c68982a51a4e0a846888e231ce1000e03480ab0006002443590a88013002c03480e900060024720400b801e000c0518db51a1201a406380af198a04bc073875d1a42349c24f800b1a46344468b8f4b0dd1003e00180a31b6a342403480c7198a0c9c00787291a21003e0048d1d1e92002e0048d1d198a128469385b9078500266da8d0900d2127425584a91a4242a4693800f1a45000e6da8d0900060b140018db51a1206a4691800b00da344400480a700660d2c04f8d1d00d242a46628db90a7a349a04fc069215236d468481a91a4606846858cc518120f0c81a85b2806701a400182b30da23c846da8d090342342c005806d1a2200240538d15018e02bc6628007025e027c68980331e79027e85e81df211100ce0f482648007002c0368d110012029c68a8db51a1201a40638cc500ae3bec0198003007600e477f8d1b1a1e0c9c19e40099b6a342403480c7015e3314003812f181201d403b8073013e00040048d131a3e342c7c181fb070a42f436890870ea21bdc288812d13d60ffc7e5406d801636d46848069018e02bc6628007025e01b468781e705661b4436b8f211dea1c5c11783271a2e041468a82651a2604c41f884031a1a066c6d38efd02de01cc11f4131998a04bc0368d0f03ce01a406380af00160acc3688ef5045e0c9c79081051a2a099468982311b6a3424098908922ba0684685406d80d2031c0828d1500da0fc40c682b280db041468a800b1b6a342403480af198a04bc098806d034206a40cd8d0b1a46343485482b30da23bd41728d1d1c12349c7ce86ab064e0fac76f906285cb01a46da8d090336343485481a91a460684685800b016202ac0548cc5000e0d0468d90690c6a18b41728f708683014c215803103ca08c42c78fba856701a40638dd480db01b403441319b6a342403480c7198a01d4039809f1a26342c8d98728820b002c6da8d0900d2031c66280e31a1a066c3948d17064e1004053807500e6387a053cdb51a1201a40718d0d033601b6063806d1989002e6da8d0900d2031c6628d19034e029c8048069018e33146da8d091a32069c05381311b6a342468c81a7198a015c03480c700161efc36881051a360acc01980391a1e0cf60f98069015e02ac0548cc5000e090c2c78031262610ac68f8f0d1a390ace6da8d091a32069c662805700d2031c0058efa820b331401d82b2801734646da8d090002002c0828d0f05661b4477a90451b7a3442159c069018e3e0c6624105858e36d46848d19034e01a40638cc504060acc68690a9067a3444197810504b611c468d433d80d2346409882b31a1a42a466280751a26003400080c71cb6163c68b824f1a4a18d47c186d10db21ddc3c1873d0f963f4c16b85d51a4e184485588b0856733140398d0b00ee347c00480011b6a34240d38069018e001c09783f320363d5c0b786d10dae05948fe875b0dee1c5c1ba8d230fb2)) (q (ReplayFast.packedGroup 6 0x2ee42985fb124502e610a8258801b003446a80b90b0a242c3328e670fe61ef405d882f0396109c75d40bb9216399c3f587430cca017c05d81490212047c43a81291e523aac45c9147113502ee4858e670fea1db40e18143017621d41b29317113614b445c40bb9216399c3fa876d00c20c2c1fe810d058e0ed444d92df1e6502e648c800d91aa060c006888b03c602ec05c806300be16141df8365023e052498b81c307ca24ac6d28e3307ee13dc75b43bf8b0a23540c1800d1116078c02f8e8122fe05241fb892b021244520f1c06100be0e9c1aa88b30752233c98b91db0212047c0a5883d1256161438792088307161446a800d00be060c0e181cb0292078c0848ed68307017c030818306aa0e9c00688d5077e0d948a1865f084e4a1a1dfd05b10f1060e46a800d03060efc43c8e1f113e388c34087f50eda109c08f9317117a14b61d483f6884f2354031806100be3a046c58de11ba2337c7c28f4c877f060c46a800d0386072c0f1c05f10f220c408f81488307017c73384d70fd61e5c275810922ca135c73387eb0f2e13ac74d804502121fcc3de800d017202ac02f8e230aae1e7448f86d31dce05240f1816f1ff2044c07680ef1a5e060c6c1400d91aa017c02a830b077e0424088810b0b0a04340a481c30f72109c1da8e1f0d023d343f587f30fea1e5c3de876d0aae0fdc24f80db03560a8c296879d1d363e0c36886d30f7e1dcc006881d0bea17cc221452d80be015440b889f0ef61e9466843b580c2017c1aa835b074e0bac3a283b5222d109e46a83bf0b0a017c084814903861ee4293830b025202e405581e300c224ac294893b0a4614b41aa87ef228e0e9c28d8427119d14b646a83bf00be04242c2814903861ee4495879d0a6214b408888b3103e01544b787a50ed61ef44b289068f4b0fdc1fe83af0f491ee6030805f0aa61ee43e087430eda0fdc1fe83a7058e0d5471188b325be49b2711ce1f250d1e76031805f19a213dc67843bf8e220c2c49581291d8a0efc3ce88cf0e92451c75588b29c43199c76a48e58ab24ad246ac8e50bea23523b8c55b0ee11a861379067071a192c32a82ff037e1a443509054903319641c388188e530e4c1e692a70e51387e3328667113d216e2f985f710b5387651485fd16bd382699986f48e4f0dcc3934df98bd217bc15f88189bcf2ba42fe89e494d312343e94a5f80f64852083c6490c96041a52eca5d14be29a26a0c07100ee35025edc513097210e25cdcbc717362df483d8bda8c231284152862d0c210b5625082d49573199455c44e58cb2138e27284e30061377e5688b3f07522c4a6eec36f081d3766250862d09a1375608284bb20a937065e28b990a5e2f626c6ce3109ee38ba6c0c56f04da17aa405c80b0342066c0d38dc09017202c0cc81a31b19202e4058d809b93396c2f540039f063f2401b80029b7f0e5c13782969b7b0e84882435186a20e426ddc07d23dd36e60398f649aeb06dc1c18d7494ef034c8ad902e907f032441f4a5f94ee14dc52f4db7a5122f226dad0f50cf936be1e683930711062e7318e6b248d045e08b818a9ad301fc6b4933097c312847794a2f97c22f8c2e58bda945728bc51885cb145502de05b84830a3a147c74286530be136b635788910d61369e0c581950a464c526cec075053e3c52403cfdd0076250231ed0eb07a60d8431e4669900e19a26cbc6510caa16fa6bfcd7f16c217f45154d7f8bf636723ccc5fb0bf21e62213c14b084d1cbe5db85f3177907a60f4872e9a4f43bc8794d258be60d02691c5f3162d2c1658285f515cd34866898b0a9a3f17e45754d1d934e17cc4d44427884e0fda68dc3f71e763cda68cc5f50be62d8a00fc02d003e049268bcd131a2b2bac2fc8b0a9a2717cc2fa8ae8962f17e458f4a89963a17d459b4a37964617d458b47a7829a1e9c74a4985946e26140878a889a2317cc38e4d0f841a085c018473b81ae0b4439d81d49a1b3b3c8794d0b81a246821bdc3a906f534262f98a54930729cc4c181cb148d162e2c584650b0d341e578863f13250aa615682a91c0533f672d82430586113a675c1712621334e4d98a7b16f649945eb49dda4ca26da4e6c9cd13b933162fc8bd898130eb42704bd194862bc44c9926516192f0607f8fe68bcf179c28f4bad8cca136c294867d259213ea55cc6670cc22ae25d3cb4117810fbe10e83ee8aab06642aa4b89837e3be25c1c2ad20892c560cd8da690ff01d443f4ad5873e4882456c0bf11592896251916a93d312247bf48e9893a3f7246ec37119a522d61b388b4910b159c44245818ac24a6a0fcc1f90b01236646e88e8816702cc46c4577856e15da2b1c4af20e914160308504830306042b1416d836a05b24b4c0e120710b5606b82d4925f0e648f948ad87aa4afa454c0d3206d21ae33091d683af148c0eb48598bd217bc25f91ec90672b5412f482b81ba40e2407c0dd2381099628b82648ff7013c75e47f9834220aa3fbc27b10651fbe32791de8fcb4c443f1cf3b1d7d1f660e591aa8e9f1d3c19b46258c4a4a023b8c5590aba1dc2395c3670deb1adc395433989ae199434092870fd61fa43f987970f3e1ef47628e9b09fa0ce42a880450336044c06c86f51f5116c61cf85b0882f177c20b47d7a20619f23e2c67725220bfc1ee92368a0f136487985070f6f042496346018c02) (q (ReplayFast.packedGroup 6 0x2f4416685cf109e21944db8995075a21d682189a2909f213c5bc48658592214c1ae82cd0b9219e42b382410b7e17fc31786310fb31f6459d8f09164921865858b3717b2072c3f24853935a2dd41ae8a73021e3b5c5c742c9929e0b2489582890c2622d40d182cd93662dec9328a7a859321642e488530f4605ee0d18a290bfa05ea0d1c5cf0bee289a0bdc95512a22cdc4d98bd31452072c33192871e9a1a0416482cd050e1fac3f987f50e1a1ef43b6817b0aae0fdc0d18da08f471e8c442485b921e2e6242cc5c910b1214e42985c916f6173c1578b7890a70d744294859978a173c1578bc290a7172466985cf055e213e53c92651361211631886232529210630a8617018920fe30a912f096e40aa41ec37319b120ee318862f0fb10b6e16d82e3018920c60578e7e905f035481b481f8cea184c35a481d8d6e10143d24817902e207424684891ab5207671d84951ab9205e6af8e47092238f2409c39f06dd1e8e73988c485730ae43d147fb836e4aaa378c2e70de11fbe06f8094801b00346dd47c1801a297a3ddc00d1c11139600684e489c700342714729801a1ca23dcc00d0ff51e960068dac8f3b003468740b7801a02da3c2c00d10b11dee00687848deb003437a418d801a0632372c00d0dc910060068400868b00341a2476b801a3c1a004c00d001110c600684308c0700343014027801a009a395c00d15391c3e0068cce8a9300342a446f1801a3e4236ac00d10751b160068a7085bb003416e46bd801a4cca2c4c00d0b111a8600686f08cd700344484417801a105a31ec00d125d180600692448b8f003498943c9801a0f222cdc00d260516160068cec8a6300349654305801a0c12296c00d221513f60068f0289e7003485c44c9801a42ea261c00d207510a60068f92884f003474243fb801a3e52062c00d018900c6006803087f3072c8d243ef84de0fe21f6c2f906e241e21efc0bd20a90efe17783b486df19dc1b743b58afe15e491643b18ace171a1b7c00d07a61caa178c5c9055f090444242898736003433b863c83e3228c73b875c83c70e5c350412986e23a2a08dc00d09c619ac018410d87ba4a0a05ec00d0da902ee30982f08173003496c40ab87be186c3574063811636fa030c3d32391017e01d80d122cd008e006812302350086157883e802f1074144400d8046003417080610046005c129800d05c2095c97585c900be018c3f58797004207740a481090bbe3b1405d402180c61fcc3de87eb0f2e0034055810907d6008409440ab9d8a46444944063801a07c479b867d085219944964061922e17dc4274017a5d6005c055402584464c1200bc00d06de018412e821d002e042401288a70172018c3f540b99c3e1a02012c21d004a018c3f581f11e6e43c40f1896a80c71e5c3628ec509e5009610e80bd017202f41fd4017801a0dbc030825d043a16141cd806300be009400b800b02920c7c70f81c31a0204342ab84c3089611d2086c21d0f763a7c3f680bd129a48ec05c40bd8b9a17444b040b9843a254a055c0ab004600340318475025210fc2148e1f0d021fac3f987430f2e1ef41b9800d00be00840ee81492546042427788751d2a22e2010c00d0d6e04342c283ed0041008e01180b908e20034030836d04bd02e6011800d00c20dbc05c83ef04b200341b7885b0769008e006802306e601846bd825e80470ec405e8023001a018402f83bf06ce483c45a825f04b20e9c1e385c90bbe1774101842712a62574300894c884f17cc465896105de1af21dfc02300c2204c12d82190b35008e006802306ce21142fb88ae8047018400b802304be09642ef8226817b0ec433386810fd61d0c176830d040602f21d8c3b100c2177c12d8219120e17f443243b581720874430436186de4c5c0a192a283e3387c33e402180be008400b91688173003403082e10171078e00683612279060e1cc918680ab0ea49918e5c801b00341b581e3040601540c1800d06e207c4488891910ea245c2e8896683e300341b882550406086446a806300c2245c48c8875076a259c93e85cf1236245433a913e83c7078c02a818300c207c42e4825b058e20bc213891883e3078c02a818311aa20bc1df81f087f7173c4a641f19232199c46a88eb0cfe0ea43fa88b90eda0ff416391cb0769078e02a891903e201540c183fb03c6199c43a8917099219fc2e885cf1222027c48a44c991aa1fac3f987f50e861ef43b68eab07fa0fd408481c3075222e447691490b0a242c95d890c87f700348d88055109e018412d85df0bf624421dad18d109d07c616380bd80c207c202ac06100aa0b1c05e81f184b6177c0f889530bf224020f8c5f30bea23da05ec00d06e2080c0f888d500aa221c1678841043202f20f8c1f11e66060a0f8c1f10bbe0ec64ac85f9120d07c602a82c700c225bc8c5886504b6086466a4055a5d600340c188f1028e161426b867311aa018c73387eb0fd21fcc3fa87970f3e1ef43b684e9076210fc05584750b92095c2ef83b509fa13ec0f88551083a073424e83fb1cce1fac3cb867311aa015440e89530d92496c1d78f6887f7235403091eb0d920cbc67285f322c502f62f98880815702f405584d487630ec40e383fa884f23543338f4d077f072c2c243b580c6017c29384c90a9e36346d1409981323e0a0f1c3710019060e45785f5112d) (ReplayFast.packedGroup 6 0xbec17e852d0f550a461489084909f2cdc2e68b3c87d7086c09083ea90770dc417082150a79032e41d85cf01950bce179837e907726e42e689b2906b002c56285cd15951f8e5c584e88fb319943338ab08f8b0a843d0479fa49a0d8a385c6670cc62b0a37fcf2f24da2a3231bce5b052500961d080248a57198c31b415f82be04cc0e042e585ca14ac5c846fd9aea06dc091d077063d008e091821b041e008a091c3a3201e0c94091859a80470e8c011859b063d1b3e1b9853c8c6f19943338ab289970874265461f977214a45ce442f8cc21a6209ec143028a104a005c13d0016253c2e4856120a63fc49069285043e158432d8677085e0c0c2728659005a0dac09a8359253a3a8c30a442f8ac2196c217461d81620ba21f1c3e31c4918562278fd50c32121a304c04b009e0652303c2610686096a2f3c5c91fe116462fb89c48af317f452a413d827a15e400585c90ac248342e785f70bea27fa09ec00b0b921584906813d0b0b282c2fe8b46827b002c2e48561241a164400585c90ac248342c2813d1fe1164651985fd16d5161650985fd169915e600585c90aef3fc433c824108c644fa217c5770c0610c421782ff1bf115de10f8211006115ae1e783548ab702bc06184d48a630dac130451f826e0f6c1aa44fb86d20f4409b835486cb28242fe8b44830704240c141a389ae251a0c1c1a303050d8e6db8baa86af07fc2f643398bce03dc28f4329815a4b02178c04d03290b2628c868b0cb10a26300811d029107160df80c48347258c8a440a7a1d61304895400b801617342e880a7173e17442e68e670fd61e5c0e28b8082f70bfc1e3923724d1029e0538679129e1724120856906d6043412e85310f3a002c2e8817b172629d490c8b7682f7002c2e8817b16da4994531417b801617441b582410b920bc40d1817a80c30da403041c58af23a6a053c569048219e400585d1129e17241b5810d04ba1e7405381178bf625f2053c00b0ba2029c0e2836b0b923afc3f48e690512045c5bb8b6d16461bf45794289848219e49338567074e18dc2df41179d7e1fa43cf869306d6090433c85c9022e3ae466b83551b2e113409385ff232e20d473640a78cf209041b5810d129e15a42e4825d0a62029a0e2c00b0ba219e4120836b021a253c2b485c904ba1e74157817b8bf628ca086c303265d00561d681c4801700540058bc50b9e2f0c1b2810d014e2cc2086c01500162f145c7810d10b22f22086c5cf1786399c3f48679048207141d383ad16060bfc0c1915917550056005836502f629ec0868bd302f6002c5cc86630d021fa43cf87eb0e8625444aa832705122c2c7948f2f00862dec26b810b002a251a144c2ff07320a24948832917b20e9c8214289829605748238bb4802b135c33185910aba156c8cb84fb002a06a4746812c821b05ec0868a7a814f0a1c053410d82f62e641b582410b92399c0d187eb17b21d0c0868b0b05123cba0e4c61f0c3a03120bdc00b06ca05ea0d1c6790a5e1b3c76985ff074e1bfa0bdc17b0346002c1cf894f06de173c0e48bd506ee2e5a0e4c39f129e0dbc1b483f10391029e1208679073e07741b485c91ade097417082c90ca61954323856b014e0d6c74391fb026a04746d342c986d20d5a0e4c16f039229fc530852f067229620e4c2410b920724144c20304b907260e48b9d0e162bda0e4c2410cf2399c3f587431e5e2c3c82182c9074e17fc6cb8eb882f705ec2fa8b6482f70bc41b582410cf2068c1448eb906aa17241208d970bfe049c4a785690b0a097410b81c902f639b416483ad15ed07260e48b3a8513002c08bc241129e17242b48d6f022e09720e4cb25164214bc5c64117a60e0adc2bb8f4105d23fb408b879c8347002c0d183c703060e642e7894f06de0a1c5ea8bb30cc214ac36786291d41068e1b5800b0b9e068c59a85cf03920e9c1ee81c517a9072617f818306522ecc0a59047172d071675f87f50eda39b431583f48347499c1d383dd048219e417f835b026a253c2e4856904ba1e740bd90430345002e00581c503922f12143c3c706ce499a0e4c5cf17860dac12086790ad20bfc1ad894f0b9204d412e879d10c9071630a89b30016253c3ec8bd30fc60d8c1ae8e8b0436083c331828705122f644d98a290bfa25444aa87c51b8207140e486cf1d4218243038f68850f26cc514931702122cdc0e58f4d0d021fac14392508f8b0e5432e82ff250e149c6e092410cee48143e285e309c91f8e30a82cc8fb30dac93383a7078e0f7459b8bd90fc63ac230ac00b0c2a173c4d8836b24ce0e9c1ee8875136d18de2ff8e6c8c2b002c2e78615078e0d9c84092670bee09bc51346158b9e185441d8b348c2b172431786310c460abc3ec4357929e17241ab43778c5e188c78443578cf209046b785bf05be0b9c30a835707a203121abc94f0b92097c1aa82e7026e0312164c52f0d9d068e2fb8a0e82f717dc516400b929e05ec1648e1d0346002c1bb83570c2f17dc4bd43778bee28221abd2650bee270a005c6370016197433c85670ad203ec29842c982f60b242e7835d109e0d9c17085c91add0b261ae82cc82f70b244a785c910a621e40bd86790ace09042df86150c2e21841ab85f70c5e28244bd89c313de46f4507435785ee0d8c1ad837706ad218643089b290f32f14432c5f71441214e164885306ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4015875d0cea184c05d890502322214451883f03e2008c13082e31ef2150440f910f0dfa048208cc5dd0055022618b835d016a00ac3ae8675120a08542ee8885114620fc0f884330112092c08c40898c2636042b386750cba022418a804909c9022630988d107420c8c2008657011214142a0881f221e1164090c6870a3500ae18b821506e24bf418b811f06ba08541d083711b7a0e8c1718fef0532098c1638109063a195432882eb0cae3a2c10e8905016a048401582fd05b60c6c107831e8637121418d431f8a5619f43f587970eaa1c3419c890d063e0d0468f8b170bf243cc6b8899887470dc418b835d042a225c664439b8a82366a1cac8b315c90d9630c85e8867317cc68985f515120de41d48aa6864346fc5a3420f96ca04f410787530bea20d218fcbc50bf22d6a18dc3390a821a1c35886fd0a410c5e30f821d843a122a17dd24b2516146a0fdc33f00fa02f40fd803085ef185c4d94295958a173c561421b9bce17cc2fd89e6841f213c2e885cf166904f65848852824704f42fb8122827b27c42f989ee82670c7c5458a96824717ec59b40b586e202d208cc3a1053502d608f8123072a0e8c1d0802507361a3c08c89db062e086c107831b05f60f9c23880b5029220c473e88328233047c091839507420e6c17d813d00a204641908471026508fe43c85fb0be6288a099c23f0bd639cc17b825c816b19ec32e830b204204fc1b28653016a04cc2a182951af237cc6e786f319fd0d964758659017e446209ec12307420e5408f813c864315bc05a42fb82461b0c1b2413d8642195417d813c873735b41cd43eb87d60eec1d98ad687d72a1c1d68a92826704cc8108910852b0acc2f985f70f3e23b209ec29511d617ac98d813c822f17cc08b40b5816a02f21cdc12306cb0e8430f429585723fd414a82c304b1008e03f843300450c9601c882e863f2c1c59983a915810ae605780b10c4108fe15c86210c3a20ca091c12311ba132c30f42238cda1a643a7880282530d942fc85fb13e9048e094832504460e6c1928905005636f4084821520f219541758657023e1ae411f8525090a17a418f875b018213040918520863f17bc13185e90bfe116c29e843d058e10fc18f89cd07d620041f68b610bea2f5a1f6c9cd15721a645648b3b0ea62c3a1f5c7550f2e0de42778af086db34645ec431f863e17cc2fc836d155238845a343cf91b62e121cdc21b21810ad613082b504b902d603e80b5119d0c9648383250232048418e86570ca2195417d865d0c3e0af42e38df8857f0afc517436d970a2f345d2907b17c50d8e48585f50be62d821b0cb4f15420ecc58c431f8be617e45548b6b07762baa18cc5f90be62aa217bd0b504bd0a561748930827b39cc12c411f852a047c35b839b06da0fac1b0872700560c643289079063e04f401782f6827b1adc09e43198ada1eec17ec6190dd10bde3538ea30d7a12042f842bf8f56173c2e88bd483833d0c5dc411f823e04a609483ed0c3d05ae1b182b2823f0e6c1b6811f1d860464437820f05ee0fac09d816b006201f405a81c10482233c67441c1a2020d6a0b5c39b06da047c761814310de083c1ae85690ada05ac6ee8ea3079e22f20b5c11f073621bc1f58536823f0fac1b6816b11ba047c05c416b82d60a5417e836d1b7a187a0b5c637063208541f5839b052a00ac2b6802d005e0db432e8537057e1214890848102d6150c33d85dd0382097c75185b70bd514de2b682e7048a094c85a85370bde116c21688f108e914de016802f05be14da31bc39b06da2464170883b0c6e096248cc29505fa187a0e0c143027637740e086f0922f17ec56248cf8ada0cfc74486208be315b42f842bf8ada17a42f782bf119d2456238825e92232b3c28d490d96f643cc5da490b96d217e45eb444188822e12483c21d0c3d208e343840d1045187e30f85f70bea17cc4fe461f9c3a17e42fd8a0086c70d8c48385cb249a187a483c2e5177614a45d14363920e172c1b1490785ca2f2a480c0270ed617a247bc5fb17ad23c62e084b509a9151e5a08547174e14a45d448ed946617cc51648eb84ea22f246ac4bf2485233e85985ee8a6f42d429b48cb9d6a3d4c0648d5e8b2f232c2cb85991c89232e70785951c3122f600385ea8dd312042f44537867e39e4003856d1d110cfe2f585ed00fe02f20c3c0d103a9023e0c386e9011d0ace19f8b93179e14dc159433fa58a0cfc15948b98a4641723e1c7c30cfd22ce571852915cd22be6048ceb1d29229e54685f9150d048e80e812282530874094489f8406230a350c55f0d41226e26d92748447088c88383a1228a0c7422384490b35009610e83710bbe0bf413080251a050b6636c873d05b1225e72d825891232b142fb89d4856b0ad412145918b222a02445ca110bee2e7a17ec5df05f9221e06d8dd88fef03243fb41d381b2074a033c0d100cd22060398d4089bb0d345e040f381e613722d3c0390b4d21d602b9166888b00e4222470981e21c22432c2a517c1063603e818c90c3035c793400f833e003a387c95b0e1d074e0cf81d290b312e449346c5a54e1b12015c3710b3600aa429cb110b9a2c2a098c39f06e6077409846a18cea139205cc1dd073e4cac0a48093211a1c9c34392b080571a8401580b885fb087417e83710642046420b47ab97b217345ef42fd8caa) (ReplayFast.packedGroup 6 0xaa04ac94b0a3e048404a817b012a04841b382ff1aca49a41e3841082f7093482986991afd0256090851f24d20e4c17f8d6506de473c1b3908104e2252c1e3840f0b1207843e08483012a05fc2a38e011c9e38ac6b08283069504861e3864324d205540ac851f07260bfc6b2817b0d0e4204139894b081a1bc4240803105e2048228fc17b0d0e4204139894b24d20e4c28f81590c0616c420682530c121e167f888da8b63147c1e386428a3f49a41c982ff1aca0dbc8e78367050e252c1e3851f081e1e142d8920f04921f8443c800b005516c6840827124d248d424181e10f81147e1b382ff1aca49a41e3824508230d5428f923509061bc20bdc17b078e16c20bdc3c707260d9c209926908220bfc6b281ad0de2120c0bd85252445242e8328e77245d241e93689058406122a478c2190a7b3f9429e44ed8f2e1d0c27647258e4a2762404c4a9101123b606c901291d7017403b84a31e29237659b89b303962f123cfc547026207060e0879f1739236e0fa8023044d234683386550209233e05780ad07c922e60668d9c9013034c15088089167126c2448eec87070e0c84c40118dee1ddc27b84a9002246a2457c03b1f06247c0688dd683831e7c0e048ad896a188244bc5231221221634390d490f338e47168cf91c8639446b182a3095206ac3c448718036089a427ce0f09523852372c00b07d1189631292928233177c32d86770b02122c2b084490422105c37284e5026a19640b4929d023115ae012856b11d51e16025927a8cf712dc3c2456d936e29fc0878b7e817b2834087897e80c70bfc828885320ce0f6405e867b05c6018a05ec56d02b202f43ce808d08bd029e053854521d5159e54285cb150513ee120884f09f60b9c2b3486f85fe4142374c6770dd116fe6708d4d1ba637b40108df68acf159c2df485385fe0f74828484f8bba35ba41dc53f018919e612092728b7f19e412085dd108216fa3dbc26d06310c860ad83208f3300d43d046e987ba479a33ecf631eb513863a1875509c1171611381f51f7904c60118130887b14bc21e43198a46496408d4131905e0c6437485d10cfa1b3c34386b7040604c456981090d021fac3cb85c514aa498452d46e98f320c6210ac34504291b1635b867d85c210622c2c54f193d0c866c081fa863319f441982e10ce217e44178321063110661cf837308310c8634187eb0f2e17cc4b382030afe0c841cf85850dd1138674a87b709c119f635c8f370fd620bc1cf883305c21d542b883190ce2259c10191cb0cfa0a4a31ec6c50c7920ce2b8861e9063098c46246c584e61b12367c37305c20e7414986cf112d20be2b8882e8cfb098c33e482f80461f5c2fc8699040620bc2e88f33155120be3eb8699103f080c4b383188d33008c24582cd0d322944166848b0d32267c9328b44859b008c166481b8fd61fd43a187550eda22ba166c5f50d32122c1664795a0a23b1c8e544ed821e0c4c2bf84ec8e57159c39542af8bba0aba34cc0230bf21a642e88a55134249945a3469980461a6440f47378bee2702277c22b0e6d0a5600582948623174400585f906221e545544311804629520bfc48b06e613bc417831106e6122c30f893d24360e7417091cb01020a4c68b826302fe3cdc1b6417f8fd61fcc38687550f2e1ef47e883a7081e070c2ab881b168a05fc4cf481b8bea124c4d9881b16f50c461b9848b062213be2e4826105c2187a188c82f0916187c170848b0c3e1ae42fc85f323963cdc5a389a115d61fac08787430f2e13bc2bf8310905f008c40fc48b0faf19c43bd47ab8bf617e44de477b94f61d762fa8a508cfb19f435c475b8916187a3a7c2e705be338c06240b986e602e202fc05700bd03ce02c80f285130064144473b80463a1a37ec0d91cf5046e336811a8deb0a0468840b7816202da374c52315aa3a4487486450ef51b0e32792f08d7317e42f98b6a8d3317e42f989a10b8e2d1a347c88d0a9519f618c85f310e2345233dc26f20aa359c42088bc8ce317e4684430986124482336c07b00fe147231bc3a5117118761cc920485e30474178453d8a7a0af230bc5e917b61ad220cc1dd083105e60bc8371021e15e22dbc5fd0bea28ca1e9c3d30cee1bd2191c5b7064517c6011857886430c845aa458584d60a4a2bcc5850af2271a2e3c10f2116476433e45b78bee17d44e745858bea17dc4de456f8bea293a1f6c1d903c20fb220ac3cd07261adc2b092a3234610522b4c2a307e61cea29ecccb009a117a29bc2a70e3914160dc80c489972d542fe8a1a88b717248294459889e419413a80c322590d761ae89df0bea279a220c5f3163d10f633287d68803184c22743ed9a7e0e821f1c0ad25490e8e13291e88743186c30c80c48523012c14843718b0a17dc2fa89f486bb17f42fb8aea86731adc1ea933c8647275c2fe8aa8863f2a7c2fa8aae863b2ddc2fa8b42863717e42f98aea862f0c5c55b866f15990c5e338867317410c565e389b503962ce2015c02b140617d451842fd8bea27e211cc8ad2165047e33b83e2804b08e411e88ea8047008c08f802506c508762208b68842b12ec356420f8bde17a430d90b282d318542168fd482430af430f411984ea3a8c05f80c30c36151435a40b58bd617b42b68486811305a40db81b90d6100ae2fe85f716d1008e18b83a1042a022418e865706ba)) (q (ReplayFast.packedGroup 6 0x20c7098e15093e0d3c144800e869f020c70980c706971e2c181c4cd05e312542318e0c8513015c67340f79ae6021c70840e78ede27a2041c0e11ab2339c0418fc8810f05bc0b98dc701ee46da041c0871c3203946e880e11ab207e40418d7308ce039a041c6d30dbe020a0fcc19f033a38545c48e0a81cf383c36b8717010e3864673805701ca37440708d5901ce381406381f90946213c7088b8904ca382c6e383f31ffd07e6368807110c2382c5c48e15002204ec6cc41db8bca3842043cce701c2356401a80c71f06119c70784ab03b638540738e05054a339c02b80e11ab201c40728dd1018e1b4404387bf0332371a0edc0e71c0a0a9467380e11ab200d403880e51ba2031c144416d9f92339a043c6d30dbe1b440ed8e0d01ce38141528ce700ae03846ac803500e203946e880c703f221843df8e0b0336366407e80870922384428b840702da05bc3fb83851c05021e043808504f605bc85e8e0283f312ac2538e0f223e38420edc4631c1e12ac0738e05054a339c0708d59006a01c40638f5301ca374407080e7015a31c40cf819d0332066c70a8e0b1b8e36642dd908d0652143c28a8fd902760f7481081db13d607e412c4289895a067c7a9428798561a420f0c15d04de0782138c00b0ff908d61d2829b052602343db41ff8406116a0f1c9bb150907860f191f4839f1a1c1d2808b124227aa0bfcb670bea2f720bdc2c31cb622f20bcc52f06ee1892090d1a51385046625981c481eb159c53e40b98cc623949194013895616843969137002600144a08454814701d47f5402fa14600bc802406185ce0184050c4b309a9024e0688f1d1eb90186049806103ba0dcc66f409380c20dcc0498cf119c6028a049c09300c204841b9816f05ce0b7c1f880f501722014050877d0e2e33d4771819d19dd02e667d85950b4233e41268ce6814306fc1b9809300c205bc17083f1100a1df43bf87171dca028467a8ee3033602e466840a181423b8c67a40a1864e02840cd823519a20d3c67340f58dda03d426081dd073e472420986871fbe21047f081b91046064485f40f5a0fe3f048e440a383ba0dcc1cf82e105ce0b7c25e817f0de1024e030812106e633ca030c12103ba0dcc0b782e105ce0b7c1f88119012605e47ad86d70e2e03d40e7819d033201846e68e3500f63fec21384bd1c9a38fc70380b9069e3842030c37303ba04640bc8f5b0dae1c5c1f8816f01ea073c0518199033a1b443b78ef501260b840bd8425017201842a1850108fd05ee1b980b9064e0184010854b097a38cc6e58c9b069e0d4c89488111c1e3b7c71340f586e607740908de306e6077408c81791eb61b4c36f816f02f6429c07a81e109821bc403c8d4a83c307741b98dea81eb05bc1b981dd023205e47ad86d30dbe05ec85380f51bc2352c25e80790de103d67ad86d10eee07741b984251c0e42446e8824d1bd102e609c80f5003602e20bdc37303ba3792049c1dd06e60b841738149023a05ec06880c901aa024c6a9417b83ba0dcc0a48119024205bc1738f5b0da21b4c3bb86df02f607840ff807b030a1bc42138271097a378c14390a71bc90a1e6a784251c0e42446a3824d1aa907fe0f0817b1eb61b4c36f86d1024207740b782e105be0a2437682f1060607fc14343039b86429c69c41ff84e21c0c02b81a1029e40f41ba82ab03fe376c8538d4885e307741b98de2851307741b98149023a0b84173809283c33d6c36b871706e605bc1f881cf162a06646c18f5b0dae1c5c0b783f1162a05ec36986df0da21ddc0ee83730292046409082e700f606143788427097a36a40f08d371a66109470390911a5a093469a41e1806a02142468daa82f73d6c36b87170da61b7c368877706e607740a4811902420e7c0b782e705be0fc48e484130d0e152425e84c102f6202c0c281e1162a06746988db1214e36ca0f0c27103c2069c6c882879b26429c69541e19bde37b42df8425212209346fa417b86e6472416f811905ce07741cf84130d0e152426084bd09323d6c36b87170da61b7c368876f029204840b783f1039e05ec0c2827103c237bc6f68df11a9a1094246847a84e337ec6ab8035214a37f20f0c05705621e2481e8d5082f70dcc17381dd073e104c0a4811d05c205ea0d6c629099d04660ee8373073e0b84173811882ff06fc0dc81bd08260a240bdc093104505e606880d51bc904860ee8373073e0b84173807f09721bc408cc1bf0372104c34388230322024a04ac4510ac234fc1b380210916105c08c8211060604d433c856a804349a4010815905fe35944a584170c3d00861c982ff1aca0dbc04a8367050e42041388273129649a41e38021081e05ec09085e9027e4ca2090c17f00160d9c20785b3035a070c01185ff115a0ae4310800d093221ac33f87e91cd207840908e371c52357c0d582a30f1233d2090c2f10cfe1fac386814b02f20482178c8170e8e160c725848d1ac505e60bc899d0a5e266a090c5b7024107867278e491ac21a5c2468121940a17dc5b54021929600ac090836707260bfc6b2836f050e252c00581e1111a41fc37884bd0fde05fc12282531c2e33e47298e430042358a0f0c00b06ce39441298698824302541b3839324d20f1c2938121048a0d5443392350a321a1c09f841282f7252c01540bd817a2722090c39305fe35941b7894b02fe) (ReplayFast.packedGroup 6 0x1c0c180c0df1c0a0fcc1f18e0b0a0213740a880f11b310be60b7803f1c1a000400f8dd101fe195432886570106384c06380af18e2339c02b88af1ff23c6c6ac80df01d2022c7028819223e380c708849b1b3900fe01f8ce681ff06740cd8e0b09ba3662043c177010d03de2aa8dc6807f007c6e8803f1b32066c02b80010106384c06384631c1e127407b80df1c0a3d7478d8d9d1c0607f407f807700e638446e38103001103fe00f8dd108c6383c07b80df1c0a015c01f8d990336020c709849d1eba3c6c07f8e0b00d21bb470c40ff803e37442318e0f01ee037c70280831c26127402b88610da2099a01fc057003e374400080831c26031c05684dd01fe04e47058301027635cc01b84631f06383c368849d01ee037c0048e051c2201dc430401f8652383405480b1015e13cc70280ad0986356467380010ca2195c0418e1318e23f243688f21003e1234708842d08fa371c01f87e702ea35cc07c805100621ee40fe8dff2126380a01fc001015e02a413b828304f637fc70181f700a60c1413a401f9f921b4c36f80350002031c05780a91b1200fc042827704f60bc46ff816f1c06371c0fb805304ea05d418282f9003e35ca194c0a9016202bc2798e05015a130c6ac8ce70002194432b80831c26031c63884950652371c7fc8d8902ea09dc1418d731bfe03e402787b90e76106c2b89162865302b405780b1098635640418e13092a02a42798e0519ce0bc43e986dd0ede0f8c13283038a020c0a178c0010caa194432b80af18e209dc13d82f0860711e470842f19032380a133cf5d19cd04960b78023024906b604184971c25021e0438d72810316346e34001835a35640418e130102383c24e8001016202bc0548ce701ee37442798e0504ce0bc41a580831c261274063841d1f9200d436986db0ee61e4c22185f3099d099e00081ad1ab2020c70984951c1a02a405880af0102383c07b8dd109e6245207bcd5919ce00d41a986e10f0e020c70983e30a02125c06380ad233e021451280f6845b127424a90170bee133a0d6c0dd19ce37447ae80831c26000404080dd1ba203a470680df1c0a02c436886d90f061cf40d684711c2e1ffc705812f0d261aac70c85970c2106b6000808101d2383406f8e0501060dbc70940e981ba374406f8e0519ce020c7098e0f093a0174063803b204e3e0c2c786d10db63c6c3b7879301d218b470c8fc11c16067478b89e903b6380a074c0831c2603746e880df1c0a127402e80c70ebe38441328dc700e606640348d9d06a9020623580811ab2037c12f408198e202c4000846b1c2e118c70680831c26031c24a80811c0a339c18180fd1c3203a421a86a51cf103f625081ac81d300043098328810300042318e0d0106384c24a808118e202c42358e17058e18d467380e905e23a0c11684a11c2238643f085130b5d00060418e13016202b40578e15093e00042a78dd10986038c6738d591c0a03f4707826708d60bc60418e13018e385c7e48635213d099e00080fd1c1e02b405780b10106384c70a854f1ba2130c1788d5881fb02b405780b10106384c70a854f1ba2130c6ac8ce7006a038c70282671c220d3c26380fd1c320a943d08e13092a38347028277050609ec6ff8e0300a60dda1a7c2671c2202b405780b10106384c2a78dd1098635640388ce700ae038c702849f069e09ec70185e51c320a9431688651e3e14cc3078790869f02b405780b10106384c2a78dd1098635646c48ce684cf020c709854f1ba202b405780b109863564673849f084a020c709848d08f60d4c3c340019c2a00041a78d5881fb038c7028ce70106384c24f84950bca383470180fd06a61cc207ec27b053e0174133909303ca37fc3018353117206940d48dc701fa36621a7cce70106384c24f80c706a61e3c24b84cc86070d4c3c7416d9e3605b2000c3031c1e38540008e1119ce020c7098e15078e0d3c70643c7893e00ec96e434f9c2201dc06e8dd101be381402e80831c260d3c701829f0dfa0dbe31a84711c2d0d3e0268e1101ba374406f8e050106384c1a7836f051e0dde7d988da86df339c7688dfe869f067c02e80831c26127c06386d10dae1b6c04e87170f26134416581d48573179470c400181ba37440cf80df1c0a01740418e13093e031c0008ea5110e385c70c85e51c0636741a78f1305710d3e20e834b88e2383215cc0831c26037c70288871c32127c2f080dd1ba2067c67380b1015a31c422987d509ee163c6cc85e50572380c349887f0f6214ec2808439090e196401686770271000606e8dd119ce020c70980c706de0002181ce1506960d3c70883031ab20dbe06f836e860738541818ce686df3814152829f06ab38642f28e0286a73c6c7e443038106384c24f80c71f921b6c3c98302869f020c709849f069e1e3c78d83531c0a037c0b68d5886a740c4673434f8106384c06384cd091a12246ac8e0d01be0d3c702434b8106384c70a849f0512356406f80dd19ce38141a98ea50696385c7088465116638321a9cce71ba2020c70980c70003015c3c7878b1e36003c0008f828697020c70988871d4a386470b85a90fc10a260418e131c2a127c06380710512366402c81a90f7e0d2a144c0831c26385424f80c7016202bc05482891ba23e046738e05006a3e0c89a86db092a1e4c706834f9d4a119470b428980e2))) (q (q (ReplayFast.packedGroup 6 0x371c03f8035000231c41e08691068a06cc1358e0304d2382c21386a3122202d2028c0351ae606bc0da80f71ba100f66738e13006a35cc01e849700a1028e2a68458810b035c7c64083923e3d8c459406983421bdc38187bf1dee053c14e83b9064e0dd41f28e0a80a33f240648ff6806b00d4054813b1b3238440288e0d006a119c6738e0f0946201c01a84671c1e13dc0348e1480b312cc01d8e0f129e016400080d10336205479590270da2165c38187bf17120a7470580c5075606e40a78dc680d300d4033c4b300021352028c46d0069013e26080c48083036433e40359c2600040a1813b1ba2339c6cc8057006a383c231846b1c1a385c48f894f0da21b6478d876f0e7a019c70a80511b8e01cc0278e050c6a01043ff8d591c16012416a84271c31019e48f86db0f261b5c38b80d90a9e127c3738eed02de031a028c4bd04ca06e470883290a89013e48f86d30ee61b4437b894f0076383c0cd805701b20004638807301e21fe477b867300a2003c3df8e150942126c70c8e11084e16d42198e0b0656019c35f81e50062013c08e8dff018e4742033c42108463e5a028c91f0da21bdc77b86db0f2600ec000829d014a014470588ed0a9e385425e81c480a300041d782a9102a05bc0b98d59051a4a3a01ac1431ba204ec6cc819b19ce015c70980d9093a019c27b8e1501ba01442388e17129e028c6e3807301d21b8478a80691c0a020c6ac803502e6125c0424069800201a41518e19084e382a041c0dd08e2020a074cf7519cd028e70b8ce700ae09940dc8e111eea253c24e80010f1e23ac14e80c50982386407e80a3054a12347018e05217e356206ec13b1b32050c6e88e1319ce127422680d90002383423a803b123e107481385c90da21b4c36d8f1b0dee1b7c3c9822d1ab203746e381851fdd037603384f509f2066c02b80d900e603c477b86bf05ea15743ee87db0e9a35f419b40c7800212547f78d5881530004043c4af09a9020e148825c8103339c0398c7107fe10247058e0505463ad2032c4c904bd010624a86e10f0e1e3c3e98f1f04f6386470185e51efe384201fc13f1b31007e250849f1c3219ac70a400180823564673805701be381400f8e1500ca37440cf80831c26153c01f849f0002031c05680871c06020413b8f5d0ad21b4436b86db1c161c5c3c9838303aa3b646e382cb1b71021e02b819f093e367478d8f5c810301046ac8ce700ae037c702801f1c2a01946e8819f0106384c2a7849f000219543288657018e02bc63881fd04ea20641c08dc71c1601cc1f9880c80db0a3c46d4041803e38540328dd10106384c2a7849f018e06b4266878d0dbe0104042803519cd01060208d7300ca374401f80ad02de05cc04040418106384c00f8e1500ca37442a7849f018e00f40bb80411c1a01b4371808480db00fc0418e13016212340434065803e385400080b1015a02bc26180e31ab238140328d7300da1c1c054827704f60bc47018dc7034a07f413a817501de3ed2054c06d0dc202b405780b109863564673803f0106384c80b8a691c1a021e8968e1080db02b405780b1098605b46ac4065807e007c70a81811b8e0694000806503ee02b405780b1098635640388ce7006a038c70280831c26007c70a849f1f92232c36982a3054a0a7c36f8e0b1c32380c1c082750bca09dc5348e1080cb02b405780b1098635640388ce7006a038c70280831c26007c70a849f1bfe3f2446582830da60a9414f86df1c32380c53481da807f140401f80651b8e01b46ac817302ea37446b980e3010e013c12c40878002140401f80651b8e01b46ac81751ae603e4092406d803e000432b850100ca14846e3803f02de02a406e8dd102e235cc07c80491b0e12142cd4065807e05bc0418e13003e385424f8001015a040c6ba81651c160e1c0d58e0300ca356406f80dd19ce38146e8887f0a9e0fcc38b818680cb000401f816f020602b40b283871c0601d46ba8e0b0552007c70a81ab19ce020c709801f1c2a127c01a8eb4807f00fc6ac80651ba2339c036813f1b3203a441280871b8d03a61a98706810f038c7028ce705e21f9a036c01f1c2a00040d281a90356371c6cc8e0b069a4232032c03f1ab2020c709801f1c2a127c00080c70a9e067c0368e0b09ba36640208e0d00ca007c70a84f708c6383a020c4950dc60102036c01f1c2a067c0418e130a9e00fc6ac80c703a2007c70a819f0106384c2a78071093e031c38987190f5e1e4c29d84cd0d2a123470c8e110bca0aa414487bf00ba383a01fc0831c26007c70a8001018e037c06e8ce71c0a374402b854f007e1374705840f07e60a8c0e9871311be01b2032c5390f6a1c640e8403f8106384c00f8e1501ba37442a780c71b321b9c38a8f1b04cd007e00080831c26007c6e880ff007e383467388af00761b4436987030dbe0c0c6e38087008201941808d58810f0f8c0438d59003e37441818dc702e235cc024800101f200fc70680e90106339c45786d10ede0be470980a90a0211e470884330b36361a181c03f1c1a020c00f8ce7115e1b443b782f90002384c056810302ce47f41814087807e3834041801f19ce22bc368876f05f237440008e13015a05cc0438dc71c22040c0b383298a0211e217cc2f91b8e05bc01f8e0d0002007c6e880ff0106384c67388af00763fe436880651ab2) (ReplayFast.packedGroup 6 0x23e01181890d061fd43b687eb0f2e17ec04789cf13ea26f40d289f6811f15c405d808f0fae20bc40f826f0732472c22f879521da0b1c06f808d060e1b2405483a725d1062634187eb0f2e06245558b4914ae2d3c0d2c2ed03430ed474d41898d061fac3fa876d0bf61fa473481890342069406a8a39251a292a0d2c131105e00241d286830fea1db43f581a5245a259c1758aa104662a8a0d2cab90262080c2ba91cb0f2a0b1c17586c925ae1f741b084d7153d068641783a515721d543a1813103420fac2f983e90ffa41641fa85ff0a4e070c06b82c71b02061c1ca8a5d25da405491f41a19556295c576889f24d9062650289fb139e4a344fb40698eaa0ea49a18e5d0be601a427783f4830f0e9429182350c120c620c2cf4f053506061d086b482eb308c348404f8366013a0b9c5f50bf22b120b6c5f51541059626487a482b7008c0324153906a174414a4151879e2384471414f93aa04c44ec414d8be62caa0a1c63b024b002c33f411d8cce041675387ed24da07fc33f41039a4e3aaa063cd3f018d02160ce8084803f0e9400f40cf819e429a047c52b062d0126024808e81ff193c30b40fd8cb61a8207cc10f09b205343d3820513e503de17f80670b4503a6333927d0766080c07440f580161a0a074c45b0d91039e0058f3681bb1f9458240d58ade29d202cc2eb0cb1000e309867500060162064c44721fd031e033853c81530e841ef40a1897a235204dc0210261026627b880681233f342c340878d22192c1c4408195a2172c5634069839a137c2ab40598c260ce433a805880cf15840828213044a3334242803080cb15e4338845114f501761ee82ff06a101662af8401076242cc2c54051908a346a026c6630f861692020c00b1e6e1fd43b692530dc900f666380f4806b034c22b401f811a0a5a006c3ad0dc9002629181e080071adc8f2400199ce00040018e1108ce118c70980091c1900060068dd1027e366470780031c2200d46b98ce7006e000402084fe8003339c0008d991c1e13dc70a80351ae600dc0018e111c1e1094251806703da384a004c91f01ce1b42000c0351ae6366407680031c22383c2518001003e384c01e8e0d0012028470a40418efa1e0474686db01324b4a01ecd99003e11b4709401f800638440068dd1000212342448d591c1a013441590d1101e05bc0c48dc7003e0354673401f834200d46b980ed1c1e00346e880031c22007c37c86fb0e0a23ac0a8829d0a0638540d984c30982386415282ab1c0a0a34701401f834200d46b980ed0006384470784a300ba00346e88077235238540d98ce7006e3e0c04080690da10036006801f1c1900360018e11001a0104709854f0106339a00fc041003e35640068e130a9e03640cf800101d21c5401e81d0808300340cf80031c2200d46b980411c1a0114028846719ce383c0688f831e3623aa028cce7013600d46b980411c1a01140018e11001a12947c186d108ce383c81380111b3211cc02c80511c2e38144a780270b2d01460018e11036a167c028405980020a8c14f82a51c16380c70c807d1f55010602c80411b8e01ec03281b519ce000c708800d094a067c01a8d730002015c01b80d11f061b4436b87770ede027438b829d03a203142588e0f084a13fc294847e80cb003401a8d731b32339c01b80d11f061b440088064808300340018e11006a35cc281804080cb11847074059806a35cc0b7817712d2356201fc7ff10c21cd2006c00d1c2900f60b79038803f00d46b981770079003600f80031c2200fc70784250946017403b80351ae6000423684711c26339c70b80d9006e3e0c4a780e90da21c1c3bb86f708aa165c2138e0b033a218478b8e03001a06e40de8dc71b3203bc0b88fa7102a1d4c096401f8006384401f8e0f0946017403b80351ae60004706801f096611cc6738e1701a2409c795894f0b2e1b440fc87bf053a03140dc81bd1b8e36640b88058803f38340018e11007e383c21284a3003e384a01fc0031c22118c706841f08ce384c24d801f8912339c0a9891e800700fc00f8dd1006a35cc0018e0f1cee447c2808dc700831554673400399ce02a4709849d0006383420e805d007e149c00f8dd101b200d46b9804508ee247c81386d10eee1c0c474866f04ca371c03980ef033205c437981511f4e1aec72b84db05de15743ef403f803e37440548e1301b2385424f854f19ce0104808401f8002021c0018e0d00fe00047098ce700ae035448f86d1007e383c25b801f018a0d143e081b11c2a371c705849f1b720ac415c82a8803f01fc709803f1c1e12dc235813f1b32000c7068ce7123e3c6c05f8e1319ce035402b800100ca382c0d3825f003e13f478b8e02807f00fc24e809100063834673891f0da21bdc78d80d500ae00048d48e1504ca0d146e3829d00e6068478a4091806a35cc076803e801346a427b87010f023f72001c0351ae600246ac84631c1e11b4709803d019e05dc0ba8dd11b8e339c00186d1027e366400885351c290026216804d089611c40268001012243442b28009019244b429180c6819311c42368e1308c6383c67380d501d21f4424e8e17009a000404884b90976385492c8e190b2e170431482e50c15031e238800121a2159400480351ae6339c01b846d1c2603547c186d1009a0244896925902b60e940b78bdb0972)) (q (ReplayFast.packedGroup 6 0xdac75c8403026a08dc3c2805c8147028c06f40f78be6285a051c0a30915039e2fb8a1c814708442b085810146083a06fc5f30bee285a064c5fb14d5031e01185f51499025e184848681132efc2fb8a1f08a20b1203bc07704fe0a0c640407798ba09ec62f40758bea2d5a039cf33064501c635990650a1a1a42037c4b30a09019e2fb806480b3037c02c87eb01ea01643f580df1cc6074a02cc023018e025c06f8059040603dc033806f10a6039c48e406f80b2080c0638067012e037c04483f10d320024038868080cf016410180f70eaa21dc8f888ba80b3025c06f80670e860164037887724da2272038c7a901be18e433380c880df031c04b874301be214c07381251cbe223a033c06f0eaa1d0c04480730305016602c807100ee01cc3d49041018e1d0c0f081db10a649b4452405980e203dc063806700ea196c2b08225042601641d286370a460c6434f869d089e41940fd828f0a2e03ec0c9407580ce025c3a180df020a01be03a812480cf01c407b80c70e8601bc4298067020901c607b80c70e1a02241f8806f00e601c40a181890012019c0d085f9110605f441b41a180e601c4439817d105906263aa818903fe17e443991f1116d062607b8219018d01662b880f7018e079402c81ec828701dc03987a92082025c3a180df03b624fc93680e7114903de03b80730f524104063875501120fc406f869901ee17e443988f323e2002445b40c78046050c06f8203018e116c04b8682828706240a185f70bf625520c4c0970e86037c24582030046050c2fb8e611111050e04b874301be210c936830d0286211a0c1c18306f647c40d4418390da49b444940758eaa1d0c03980750c760dfc186886c820b037c0348204818f06242fd85f91095026e06385a2812f025c4778097013601dc03987a920821d54386808907e201c4479802310e647c40be88b7001220b204dc84b0bee240a04bc7f50eda17e404b809b020a122c2fe885c820b01dc03987a920821d543a1870d011201c410185fd10aa008c421926d23e205f418988471092060c410409b80ee01cc3d4809720821d5407b8203013503de04483f101be122c34c89350012008c0ff409b8eaa1d0c386809b004603dc93691f103fa22ac7f2889281ef1ea43aa808900de01d4441886903b63974033886c8137026c01180598f521d54044806f00e601d444181db0cb61584112821301ee138c436837d111e0dfc33b80588137025c03b80730f5241043aa870d01120fc4038830b23e205f42fa809b126a07fc0048836813701bc07b88cc812f1d543a1806f1226122c10185fd10a2008c43b926d23e2227407b88ba8113025c1018088812f041406f81a1035a25540988023111201cc03a921f00422332044c10501be026c0d081ad12aa04c407389750046222433b86b7012e01bc0398367116a204c39488630112081c6e241ad820a026c06f868308b608640d78862820b037c04d868101be068433386610cc623f408281a90046225444741a9804621a2082c0df0cca199c45081050342037c33188fd0cc2008444a88d2820b01cc03a91f10eb21eb4082921f040606a42f980df0cc218e404b81a100e601dc4af893521d6149c28541a981be198c0fb4105a3e21d643d680df0cce18e404b80c980e601dc28488a4812f037c0d480971162199c04d8680812f037c04d81ad01be06840d481310136025c7338924812f0684082869b042201bc10f84e30bb6027c1c9807300e2032420b83050e1e058c07e83cb071e225c04b8d431102120c2f286f11a8a18ac69e41ada47623f2082c0df034206a40988023020a220c03284510bee210a082c0df034206a4098809b020a398c45541058352037c0d081310136071422881ad0cce075446691f1020a1d5a0eac09b0342037c33f85cf000623f20e2c0df00e601d40e288fd14ce19fc2e7895503aa23320e2c0df1d7e01cc03a895f11a6071434d41a981be03d404dc1a10fd61d540d481f9013507963aa870d00e601c48f881e4840b22ac936888283ff47e444141e18f521d54039807703b607fc8f881e083ff1ea43aa88bb23e2076a04dc0df12aa026c46691f102b507e601187eb0e8602540fc41fd80e601c4413817d113907e64448907116107de34d88fc83c3410446041db80e601dc0f041a98342076c0d441ed8eaa01cc03a81ed10d20bcc43641a981be04c40d485f511f1073610186988353008c0e681a90fd607b43a1806f0a7a019c10192970b4507b63aa91f10e86241c44941e582fa20a20d4c5f70351078643b904110f9076e0d085f30fd602543aa8023110647c401088c683ab071424541d3913217d445841d184de419c8288511074e43dc2f641cd8bea21ca0e2c203243d06b60d68846835f17f448141ad8bee22c20d4c5f5109506860d088e6834b419c1378307071a0f8405441a18bea235a0c4c85d0bee255206fc9090bea25c205dc5f90be62d1a034c1311a460c442fc8068811f08d4135808b0a8220ea034c0230bf61a0c3f587e90fe61fd43a587bd0eda062404780bb01aa28ec51c8a3f00d235ac4188a528177023c05d86830fd61e5c2b88a9f1542229c1df8e9a81771a0c3f587e90e961fcc3de87f50eda023c05d882f074a1e5c3aa874305da49b410188c315c2068457140bb8bf627ec4e789df0cce35ac03487cf2685) (ReplayFast.packedGroup 6 0x92412a86e8815717dc4f040a781be03ea02cc0f50fd61d0c01180a7040601643eb8f2f1a2d0166011820301ea1fac3a1845100b1029e053800301ea1fd43b680450046122c055861f0fae17e42fa80c70e222cdc4ab808f02120b1c9388194818f03d43f587a90f2e24dc2fc85f5176a05a48df40ab840a122c07a87f30f7a1fac3d487970eaa1d0c011861f126e1f5c47d83a50e223cbc0848043041e2d7c0638293011e098c1358b531fa2413c8df83a7029602ac29386b10d6a1a1c30c8601078102ae2a880ab200d031e2458003163a03d43fa876d0fd61ea43cb800b058e46ec1fe83a7038606545a980c7026e0dac0a440c783021a1c06382da83030e9428389eb0a4e06020cac3a50a46075c4f5819507820e840468320841f17cc2bf86cb169908162458d16814f008c053408f874a0a4c047829a814f03d43f58743014e081479782030916083c5a385f31689083e2fc85f516f5081697b8af283ff008c39b41f98eaa1d2c3b6805483c3080c02c41df905e2ac490c898a82bf057c34c416d948e28f46b58a4280ab35ac02a85372685057e1018072821749d43a0926c812f2abc505805515e5019e04b8067137d025e4b38aaf0bee2742022c097008a19dc034810b16f601a40adc5f51689042e04b8677008a042c32f86810fd61d0c245820324da0c7a085c0450046029e03285f51491011633b809700d2008c0ad80450eba025c33b8069008a056c2fa80030cbe19d434087e90e961fac3a18677154e2d7447a8b4b163a18fc0ff8eab09ae1b2c93682350216029c5a984f115d235ac1168720814f078444d40458cbe025c0ad86810fd61ea43cb867700d219342458203014e13648df90f3087e01142f381df02da17d40af8e59175a128c43d415f82be2a92053c09702b6029c0efc5f50046193452586cb0bee10fc90889bc814f025c24582030cbe056c34087eb0f2e077c275810f014e197c34087eb0e8619dc79985f5130e13c4102416d9e6605b20efc48b040649243f5415b8cee025c034815b03be135c0fc848b0eea2ad20fcc4d71731077e04b867700d2077c0fc820f046508d634c925d131508ce04b865f0d021fa43a587eb0e861c4408880230cee01a40ef867517322ed46698bd3158a13c49368b0b1ad6068c116c3b72685083e04b867700d2077c32f86810fd61e5c274843f24ca1934245815f0bce080c053898f1b6a13c454741f98cee000c54a80030f2e13a4275843f021e2cdc001865f0916179c5968997040636d42788adc83bf19dc32f864d0ca2008c26c81df0916019410186810fd61d0c797815f151e026c19141df89b2197c34087eb0f2e1ea42748bc502d32e645af848f1cb1057e3a1879709d248c493640ab898a21ea053c69300b9025e1b180970c9a00ac238920c812f1934908802a80e326bc0fc8bb08007029c2288002809f008c04b40038006029c245804f047201c432d80230ac2083c30a80950611013e05380710d6e0f3466e929f0d5e057c055841503be013a0afc0a70d6e196c0018525222101c6053807102be0f54353844f2166122a0afc071014e000c0af848b04720fb4227415f80e2193405380030916083c11c861502d210ec0af8255081d057e94c8ff080e3029c69f86511d320e8c0389064814f029c30f40c78d62130435740a78d8a000c01180c702be03d487587eb0fe6149c3a187bd116a0d9c0f2821b047e3a542a981090386052409b80a6844f1d0c0b382258fae3cbc18d41678d32080c3a187d71e5e3482063c0c70006008c1b98729254619444648daf1d3209cc0b388710d3106164d980650b8e2dea0afc1310046018634c80298406084a00ccf2f1e662a32001c0610006008c0af8029003243a4113869882bf061429f815f06e61adc1ce883d0e4e1aa43dd4061830a1adc0308418830f09940c7810924aa1dea0c2c003044a08b4119861f03be02b487e839f05ba022c0c28186846708b487e86b70d7a1b54359864f07360e82116c4830d861d82112c02300061a6410190eb0262084e3eb8f3302e705cc553415f8006187a038c61906e601c446492a280e30dcc3788722800701c42288003091608442ef83730426114442684170ac2083c67e848304be1d3c2a083d703b2057a109c8b501ea1fac3a1848b0406008c02cc0590af101c632d86b707260f340388414840b49b47978a8683ff04448c141a38cde068a0fec0f525b501c61f6807083ef222c0fb8451172d06a69238eb3095a0ecc176876d0e921b341fa83f724da3a7406b819f035107e6087810283ef17cc5cf41ed873218f207ec7a3060e03f20f2c7ab00ce270a02ccf2f06b900fe02c803e80bf016402f41e180b21dc20edc0590b4d003e02c800e83ab016475a41d380b21bf20e2c05910c903ce02c80f2835f016443a41ad80b23d4a0d4c05922dd068602c9122831b0164861418980b21bba0c1c0591e2905f602c8edc828717642bb405d80ba049209ad26516e504965aa83410bfa122c10c8a1a820b281c932897882032dc493289a681f7286c2fd8bb480bb0174228833c818f0f3435b883c80bb039c2fb805c8147177c33b82ff07ba0d7c051861d246a0e42051c65b0bc61964080818c80bb022405180c70be6285c02e85cf143219d4309890a80bb122c10f82030bbe196c42b896713a619dc17f83dd06be)))) (q (q (q (ReplayFast.packedGroup 6 0x22340dc8543152214045fc8ca918a2311463185550af62e6a03dc64b0d1a329c6018c7b18d22a4401c81e7071601ac84686d1187a3bd45c14073815a02fc345865b0c8a1a1432485270d6201c428d8d9b02c21f0434c8a9119523144631857b062901c632d808a805f02b405f80250d16196c32286850c9200bc0d8816509e61f0428d808b00e500be0cb80250c8a192c346868500e201ec03e8073003e1ac435781bd111a06e45fb8c4f193e325c61b8c4301a23d748d080f10da2000437b8245005e04b46308c9b007212740ea83b9075e2b7a039c65b0c961a3464b8ca1111a01ca03ec65b0c8a192c34686850a4e1ac403e8c9702660e2c0b0808b8a8e01a40e0407d8b0a313a03dcca317ee313c64b80d11eba1b4437b807b037a06e40a48c371886119c2368109234203c477b87f9193632640008331065613d401d841d048a06bc63081eb21ce111203dcc970cb61914325868d0d0a1ac4650807b036a0e2c039407b986e119c0088c9a80e302b405f8ffb037e009c233846d17ee30dc6508c9b193212a404c4027837e06dc34586490a3619745fb8c4f186e32846218c9f01a23d742a786d10dae035418e86f70e123bdc3fc816f243201c2012c68d0d0a0dcc01286f103b2104c1e88048804b0dcc65182e10c8e1a3401383d309f60084005808d02fe326c2cc80250001009e0608ca305ce0b8416f868b0cb61914342864900f6023403e80270ed60fec356808a811b1a2c32d86450c921f8405084bd011714640b58ca080fb11d4375865b0cba1d1c15a407b81821a2c32386450c92163c22e85c324f2091401384c103920d2428c8079180632c46348cbb064a32da024c37305ce0b8416f83f10d16191434686850c921bc43dd819703b2104c0978ffb036e052428d807918ae300c62380931fb605bc0248c1680f3196c3cf4073952201a44e640678c8e4c6a030c141187d01663238ce8809f24144b34045819a0a0c168401f8046007c027885300b21eac030804f003e214c02292650251018602c804f003e214c00c811680b3013c07a87f50eda007c429800300320114011805900c20bda02cc05900c9018611f9265146e2dec1fc8a0880b3260c0908a46809f008c022801900b220bc3bd8699040620bc030896702e5007e00c80450046013c00f4061819649940a84055905e499438880610dfe262c02a8994809f006402280230d32080c07a82270fd5011600c8023009e03d43f580450e8601cc34c40458ac200c400c804f1a7e196c02283dd05fe196434c80ff04221394051404f8046019c02c804f155a01e4340404f8b0210fc00c80230ac2016403d85c908b64834101807d0b9e013a03ec5911e66464c4c6407b8046019c34180798fd61d0c245807388a2078202ac04300a9019e033801904221a62033c561008a34fc32d80671faa177c048843b060a139430a406784de00640af826f0be1016602280590802184c694869b21fe17640fa890b089214b410c80fc80c3341c4c240598032008c157801f905e018200cc019003e02aa027c07300c900c610f848a803f09bc1cc8031053236fc1718217003e234403f81a4803f09bc1cc80310532085c6df82e300f6007a018c39900f2022c04681a5003f05640aa80a8803302ac1d2805900d2019c3ec8059009e01f492c85230cda01a4001802300ce011434087eb0e8600642428097118a007c05782030532023c045808d0ac60e84225803107361f84100824d08e902be0348212803f496435a85eb067e194c00f839b2141025e92c85230bca09ac13686b503f60f940db81b103210066291866d0006008c28e92f102ae194c2d585e90bde0e84131816d0032025c92a407d80b201a40118067009e148c29387d90d021fac3f987430f7a24dc2a981c301560e940c380af0d3e013c291807d1f7e1a4203ec05900d2013c29180670006008c3ec86810fd61d0c3f987bd0a4e24dc2a981c300fa098c0b69255021227ac05540af808a0164034804f0a46019c00180230fb21a043f587430fe61ef429389370aa6070c03e88cf015e02d435782630d1205b40c3801924aa0d5c04bc2030212073a03ec067009e24dc29f85410a4601f405a8d69074101f603e8097018902d6011805900d2019c02787d90d021fcc3de87eb0e86149c29185530386187c1d281870bd902ae033861e812f09ac30f406780b211442458203004601cc2bc404f809e114402c806900062a2404b85c900ce1fac0554067812e172402780590046019c3b487ed0157398c0f8815280cf01a40334097809e0164034800300461a0c3f587f50eda2a24033c1730eaa0e94109820311863482027c00300b201a40118693009e019c2e487a30e16054c0a88cc7027a017434081031e661fac3f487f5024604440fc40678046000c02c806903ca086c091885f0d060bbc3f587e90fea48b43aa874b0eda010c03386671121019e02a8890809f016432d8023009e0114033845b0bce42cc3f8861480cf1a0c3fa876d0fd21d2c3f587550006008c02c80b5146e019c04b80ab0bee27444df8667231235ac9a18043054e1bd205ac6830d2601743f587970e86008c8df843f03c20af2027c059008a030c30d80b50cb6013c83240b58c36187c061826b0169016602c88530c3e187413983992522056467b82ff008a196c24584311fe2) (ReplayFast.packedGroup 6 0x114c27b8c3f0282328a013c02708e63012023cc050067093c5fb4027804e163c00b86470c8a011c233846d08e6170c6599279195a3254161841d01a63d5c36886d90eee1cf422a8805095232e4660807f085200cc62c4047802211cc63540278d0a191401386b10022156c4568473002e301464a8c6b1952330466180d300720a8c0d584ad035901165f28035181900ee00b825a804f191c67484b3004e039426a4027802e11cc64a8c05002231ac0698027004a31647c186d90e7a096c019c017192a32a41f982a30c961a347d18fa5008a321c13b8c19057639cc070806f071500960128bfb008e2fba013c46108de00446358ca91966009c2ad8428804f301401c8017192a0a8c345865b0d1a1a1462c819d004e128c65c8d85085a306488d8033050d009e6028017192a034c0d6401188da0042009c37306d60152008c65b0c8e191400985c900760044013805f02a5009e00980110076080c2e4865b0c8e191432e84670b863ccc01e4011804e0dac01d80110092004c2e4865b0c8e191432e84670282051c2e1803d11b205fc087806100b24802030c65b0101015632d8ddf0b96023c563403b848e009a008c027048e009c0a080130076172400b8c6f18ea2fc46198c7320621b443bb806108ce31dc0088d9518f63f0463f403b8092004c2e486470c8a015402f8017186a0a845f4803708ce30ec2cc900d02fe00ec0f790e080c3191c322805e80ab004c2e486470c8a015402fc4670b8501560248013004e080c32d865d007a23641b58467028e01540bf81f7003e01a415f9043178501562cc859317fa32ac62984e702160f12024c027048e012402a4059802e016461a8c4d1a1631ba02cc0d320621b5c38b8085185e46846254055802e05140a08be7184230746128f7718350126013919d004e0124123801700aa3f042338145184e308460e8c2d01a6381a02ac0270026091c00b8467028a309c6108c1d101230a2024c013004e119c2e480588027119c013868b0d1a1a140248055028a0a1c0308cb300b2004c1238c7c8027005c64a80d3261a1b440088cc10dee03b4009901919863f0465440598c8e191495b405584aa009a024c02704aa3012013c02708da326201dc2a11e0a40b2013c027002e32245fb8ca50076328c81786d10eee36542338c9a80772fdc0138249000211a400b8c8901a632947038c9a804f005c013847304bd009e32d86470cba07cc01391fb051e158c2f74027858607cc1248467002e009c2f28c8917ee328c6088c8304f60a7c3188a76804f009c121858f002e32245fb8c9b193a00ec45440278cb609046518c11193a12445b24025807600e4632401780b20094126801700aa00943468685004e095c209805f009211c4235847317ee313c0008c991936327c0098ca51f8212ec6508c9d0a9e020a02fc055004a095c129802708e211ac03340278bba009200bc02504a609342ee825700aa11c42358473004e019c00b8c4f00022fdc6308c971936327c0ce849d03b5005e627800117ee318464c8c9b193e079c20e8017093a201c02f8ca501d63e7409c8ca109ee30da033c68b0c8e1914325868d0d0a19241938eb906b60434627800117ee318464c8c9b027603440f39003083a005c0ba82a700be329464180ef1f82179462182c9070a4c52013c6450c96009c75c8067037a06e40008c611886325c6bb8c36804f06ec013406780fa328202ac055004a095c126825317ee000463081e7007201ac3688ef500ce01cc64b8b83027e30da039c0e30c8e0adc26492f51baa10da033c0e30c8e1914342816500ce08541b2405583b2191440e840508160094345864b0c92325c5fb824d04a63ae40008c6103ce00e403586d11dea2e0c61b908d1222150c03c8ca0805f1a2c3468685180a316460c8ca30fce05140bb8286804b191c01780b1018219ec039801f005e030405880c3004a1a2c32d86470c8a1a3441f807b117a0ba402a828d051609bc04584751f361a643a892f28117030405880c30c8e240203dc64712ed01ce32d836280ab191c322864b0c92120c164402f805e0b6c32d861e805f009434586450c96192405f802f06d6100c09b811f19460d6400581bf05f6151c650402f815a02fc01282c70d161a3432e8649005e092c1288055074e13247fd81bf036e146c03980710d26007c1f0805d00f62ca455b8a6516de2e5457d9083134a0fd4270876680f7007c32e83e10d16191434686850a52035418e8b0501f226bc3fd81091a1901ce0df81b718ae30f46018cc118f631a462380d11eba00e40f386d10da61b647b087030e361f2c19683330116007c03483e704160dd47d38d3a80ab1a2c32d864b0d1a1974039807b003e2ae403486810fd61fa43fa87430eaa1d2c3b6808d194e3b4c44681b916fe29fc7ac8054811b02b405f865b0c961a344e6868f0716300c63d908d0f8230f46858c5680f701cc322864b0d1a1a1403d81650d6206f444681b9011a02445f78c311892342c62d409181222fa45f58d7717e1024601c806b0da23bd40488c3f18660ab40f391d5201a08c40478c3b0b1e15f47dd8c38812300e403586d11dea3c2c6258c7d188203447b0857b011f196c58683a9167102365fc8ca918a231cc6318f5d0072079c36986d90e361f2c045c57b041217dc2eb407b8cb6192c346807b0366)) (q (ReplayFast.packedGroup 6 0x3d6c36986df1e361a2c32d868d02de064c3f38ff9019e09dc6468c8f085a1bac42c8d8f192601dc24f818d210e322a009c017184219740098033006900f632e803583c617cc32d893316f900ce0178011002e2fd40038c6f164e1a1420c8017191205bc01b8f5b0da63b9c3688ef50dee1a2c3468141186a46840768c8b022604540a38f59189a42241e28815204632047e383f509ae0a9c363830f24ea1d92009c02f0022005c6488bf5000e31bc5938f5b0dae1c5c36886f7002605bc019801719123afc0a081470fd230d46268e6923421b9c79890228067196c034801f17922f642638b628027007c017865b0cba004c417856c805f005c1b58c888027005c5fa801119222c9c7ad86d11dea001c637865b19120dac1b9882f0026172412d804b004a173c363806d1901009632d865d00ca2dec08789b28027005c64486611eb61b6c3c9865b192a095462f82cd025609dc2fb812309a648944d940078026004400b865b0cba001c6488033197a00f40128045005e00d4103827917ae32141678e5b06ce2ce201ac0170022004c0038033197a0114123868d008e00d414940458022001c64f4033849e327a003c013008a001c019803504ee093c32d8049004a35fa024c017192a31ac13c8c868067001c0098033006b0dac72d4033800e093c00b80130d1a01141498047192a321c019803518d5011e32d80251455001e0228017002200cc593801304c2001c72d8c8918c200d464140078b9208a400b823d191231840238285003e3d5c36d87930da61c6c36887770072005c644865b000e1e8405282a50546133c1f48cc4800f007c01c80171912191c3168ca5000e1ccc2f284bf193a326c7b6804d01721574104404798c2005c6448047002e18cc64440479eae1b6c3c980390cb619740328bd7040e1e8405285f9099d011601980130022005c12380451912091c1248ca3004a08f40f98017164e18d402a827700b222d40238049051e325c60882a30f31016613b865d0cb600f41018647057e22f41378263051e2c4c6088ead05b23f2202ac65b17ae19743a3821d19310126131865d0cb600f410183a700920f7445f8b128093098c59f865b17ae197401e8203057e3ab4589826f215d011e1238249194618d4012817f11b2197432d803d047a080c32388bd0cb62f5c2ac868d240a2c4c797874103462e92022c0130c8e396c3cd85ea806700cc1238bf68067004c0198c05004a196c00b8bf50022300431a8bd712da197401e80db0d1a09845f7805925aa081c14d82931b0a396c5ff8607068e126c5fc8be90546069c0be40138026011c2ee80170022015402280130b1e1a3465e8061198616e465984751946091c0244055808a004c008805500be16b42dc8cbd198601860308c6b048e328a030c0390c5a0a9414287a080bf004402a823b008a004c2c7865b0cba1774659927908ea1d1c6358039205a1b443bb88051972179401a8c8680ab004c0234049853631ac6c28039205a32e47c48f6c808b004c00b85dd1929004e02280170026091c64440458092005c0098bf5002232442c78c5f1da21b6412087cb0089012600b8013002218bc6484027802e05140a381411842313461a919f02ee131c37340138b1e004401380490c5618d465f85b9193e00442e48caf08ea005c593865b0d1a091c01780391eae40dc3698cb50dbe10b46c28c1505363e7c0b7911b002501262c78027048200ee01d80458baa01a42e9403b8f9a1b6c818402f98ce091c64f4027848219740088c010c6a019406d858f0452196c013801f15a601a42e98ac517b21f2434087390fd21fd4734874b03524ab415182d6804f00446008635002e196c346865d0baa2f5c3e3877717ee091c5f7805925aa118c14d8bfd1b0a20145ff40258c8e007c005817b1b91004e34c8012803b31b46318fc118d1004e2e4865b0c8a197401a8283017a28ac89d8c1e8023009c2e48011002e191c322864b0d1a1924233846d004a00bc0098049003a163c01d8293114617941648055008901665f7857d17f500ee233802f0026012400e858f002211b401280270b92191c322864b0c9200ec89d88a305920114120807080ab01c40058546808b005c6018cb1192622a465b403b805e004c024801d058612d42ff801100763f8402a856300890156013868b0cb61a3434280550016017c7368059074e021a02fca2d0ba228ca02cc65b1cda272c098814f0776279202ac2290c961a3432e8a35139209044ec82ed04460e9c1c48724808b005c022401d8586009c2e48011002e196c322868d0d0a22b4130801f0d620d0c72d8243052600745158f6f008b01dc607804518150126008802708ce00bc2e486450c8e16f400b85eb0a62396a009c467005e009c2e48011002e004c13085c90c8a191c2de804906863722024c6450c8e192c34686850d5e01242f585e91ce6473c1c54049802e191c346829b0ac617a2009c467005e1bb400990cd19b6009a01dc65b003e35fa009c2c3004e172400880170cb6191c325868d115a0984298801f1cb605fc14983890bde28ac009856300ee304a017c0270b92004401d402788e63014008846d004a005c64a8c6b205a1b443bb80d308ce32cc0138049171202cc6618e0718fa0b04214811901c200bc1418c188093119c2398cb308da32b420e8cc10952) (ReplayFast.packedGroup 6 0x400289ab00020044002899100ba0eb473680150c4e46ea002c5f300ba072c2fb80051602499457740058bea0bbc1d6881b0e8a080c002845b1a362d5a002c00300462edc07a80051e6d006e2fb89ec8003000c00d8001003a2af45de800f11e2132a00ec003004600745228b2f24ca28da00ec05d003a009c2fb8a1d0be623c45db40278006008c007802701aa03a447882cf1429009e1d981cb00a1007655f85f7105e274c4788aba803700040018989135226ac00788f1004d00060008033004e0bfc04d85f3134d0006019800305fe17dc00089ed01360532000c03300020f0c01985f70002285417f809a8003007401780330bee0bfc000809b1439000607b80011a0a0e5c0e5808905fe000c437906704de0e9c1ec83db1fd219a473285f3003600b43958bb2806700745de402f803a2ef400e83dd10de039a013c5f712f1007600e80a701ea007468e87f505fe0d0400185f316560fbc5d5401d85fe026c011801d138217dc537401d820a00742fb89a8803b17dc09a4003800600465d785f516a1000e017802700060acc00880270016000c0448e9704e20ac4019801d04ee00bc07a87f30f7a1fac3aa8661004629bc57f89a912720bbc91e92ed077a4a0492786c102e203640f4837e80670084008401d8022008400e802f004600cc50d8011004e03d43f987bd0fd61d540018089001617ec57e89a7170e0bbc91e92ed20da05c4140837e806703244e0402f80220084013802f0022002c0018089006607349764033804e000c044817915e900be00880230be6025453540278e5e007604a8011803a01d4008401d804e007410c8698804f0044012c5f705f900764178023020229aa008c011177a20bc5da4011977a004455e8017809e004e3ba845a8023008c537400f864e20bc5448327105e003c00f836c801f199c1d9800f002619fc1f487fd20b21fa43fa84ad033e1d2c3b683f50c4e0a9406b80108027004c96b90570ed1004e00783b31cc6062c76990ab0fd218ac152819f095a035c3a580118c1a1d8c3d981890342016c19a400f864e20bc1d9923911ba42aa003c66107d248f497686c90c0a010c13c871c800b19842e786310c4645342178a4715322b6c40082ed0eaa088c3e78378800300140a38001002618cc00380010022003c00b8025164e3d6c36c873d002631e415085f705a1003e00b8007004e096c2ee8011004a2c9c7ad86d30e361b4400080570026003c01c85f3059e08240f3863318f1003e1658c4918ce0fcc316800f0039009e00280110002004c12a86310c6632f2002c011002600043198c9e8003005c0088025164e015c00980070cb61974032802f0066096412f82030b92177464f8001189e0a840e98f5b000a1b443e28ef5004d00ce0098011000e009401780350542005c593805706d63d6c36886d91e361cf4169803d007631543ff803f006e00ca01fcc55054202740cf8cb5030612b465f85e504fa321201dc0130022001c012802f006a0a8400b8b271eb61b6439e82d30db61e4c01d803f093e471a01fc36b002e2c9c1508f5b0db21cf4169803d002e2c9c1508f5b0db21cf416982d70cb620e4019801f216100ce00b8b2705423d6c36c873d00660b4a01dc017002200945938013000e00bc01a82a11eb61b6439e82d306d6015c0e987ff007600f632d89168077005c0088025164e004c003802f006a0a847ad86d90e7a0b4c01980378cba019400b8011004a2c9c0098007005e00d41508f5b0db21cf416982d706d6196c00f80370406081c12d8f6b17b100de00f865d00ca196c757896717b2173401d40058cba01941508f5b0db21cf416982d70cb6001401c8ef11d5e17ec5eb801f17b100d600b8b2718f2312c1b98035006e051460e40359f061b6436d873d0f261ffc76c8c7318f60dac7ce8c7f054a1284443908f038e06b2017c147005d00ce32d88f6805f19740328017002200945938013000e196c12c825f040617242ee800105423d6c36886d91dea1cf4169802791ee007c4b3822f03fa3b2c57c4025804a2f9c0a28bf6804b00940a38bf6804b009c084802f002230040038bf100b6004c1508bed03a6300c0198bfb09122ffc24a8be5006a036c345868d08d62ff4132849d17d6063c0cc80250bf605f201ac07f000e004400b868b0d1a096c12f8475028210cc88f8f59020e1e749374033805e0044600800717e2016c00982a117da074c60180170066097c1b5837302822fa40cd81c5180e3e745fc8d9f065e2a6a019cbed0bba00cc2358bfc806700bc0088c01000e2fc402d80130542074c60180db093a1c7c01f878f17f2386c7e08c06805f004c00886331801009e0088c010026009c31a80331809009e013802f17ca0044600865b007a083401a848d1f36180c5ff40358d1a005c01780111802004c06d802717ca014c01a800717e20a84169873f0f2600f414b85731e3e126c60385e517fd00f632e865b0ef100d632d827704f6236c5f9402f804e25240178011180236145ff80270026001c5f882a101b6196c31a82d30e72363c789842b17fa16644024033928a009a017cd85004e014c32d865d04ee1712013c007002e4b42009c013002e051464440138022005c6488bf5000e31bc59380130066303c6108f5b0dae1c5c36986df005e00f44178025004e3222019c017181e))) (q (q (ReplayFast.packedGroup 4 0x58c34c811b044217cc33884ed13410036006802306d220cc1ce837501ea1fac3a18571044a19c4101869903ba0b844428643074e1382006c01f0d7217e407a87f50eda1fa4734883304ee11048b693111e7e00342f984ad01ae067c15288ff02f9004e00f86b880232cc406e8bc880130574291826f001225cc97280b70791001e8c18f3300860bb4333833b0eda42ac0c583b31da643740d492d71d3a12b4152819f0b3a08ac06b818301e63b22002cebf15b1000609280010679000e1d68007247d000600284510002006c5964001800600440008abd16e6160407a87eb0f2e10fc3f140018006000400c848b0406004400980890bee000c0188d3f000211444e9800b25da278c0a18a1924720e9c0f684470b01004e22881fe8023017400180230022005c537401180061144011801101d21cda008c003076648e42288023059e270450c811d0d36200c10192470c56259a002c011000a3494008c0110026114401240138006025455e8013000602540278abc8023008c53784510e6d00165a985f50681000e5ab85f5177900060018023000200440028b2d14de26a457f81cb177a07341778f2f0e8a1d241d487f501ea2af2002c005000617d458d400580ba001401189810002290400885f314d6072c1d6866914da027c39b40058022) (ReplayFast.packedGroup 3 0x1b3a001c015001a0004001800f0d9e080c00c8f331315006600b8003001e0054367820324be0032007c0f50fd60084000802302cd000e00b800f001a077c00b800b0032005400680230002171c0c289950082000c1d3886f13250066006801f0002277200bc015000211445bd800102b5005630f801506460dc407a87eb0f2e1d0c30f800d0eb6080c186864109d210fc2c040158916080c799800c80271c44006c00d08a217c2006c0230fad00268368b4a800301a42fc801f001a02ec00990d70636198441980f50fd239a43f587a905fe21bc1379067074e052c37282710bfe149c6c085ed08ee4104000800903a2)) (q (ReplayFast.packedGroup 2 0x14bc487800501ea1fcc3de801f000237042a84003800a000c07a87f30f7a007c0e181dd000e03d43f987bd002a007c00084930aae250c0318010800f00045b1800916b10016007801f000200143f487f51cd21d2c00c8007003e0036000836c800f00340008007151100660008172801f005401180010052) (q (ReplayFast.packedGroup 1 0x1fac3cb800100063a6c42d4003803e0034002801700260424001836b0292000449b812709ce002c0038493087a2d2a003c00501ea24dc3f987bd0aa2) (ReplayFast.packedGroup 0 0xc22880010055000e1b18001802a114400b800501ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29813 : (runProg 6 (evenMask 217) (s29813,get4 s29813 0) p29813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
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
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h100 h102 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29813 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5265 u102 102) u120 120),Z859,Z859⟩,⟨Z1637,(R Z6010 u68 68),Z1637,Z1637⟩,⟨Z2830,(R Z7528 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z247,Z4290,Z247,Z247⟩,⟨(R u54 Z1083 54),(R Z5409 u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u117 Z1909 117),Z6450,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z4542 u102 102) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R Z5564 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z6864 u68 68),Z2295,Z2295⟩,Z3430⟩,⟨⟨Z679,Z4944,Z679,Z679⟩,⟨Z1484,(R (R Z5780 u106 106) u120 120),Z1484,Z1484⟩,⟨Z2596,Z7173,Z2596,Z2596⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4055,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z5292 u112 112),Z907,Z907⟩,⟨(R u1 Z1668 1),Z6126,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2876 u120 120),Z7615,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4335 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z5455 u102 102) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),(R Z6558 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3246⟩,⟨⟨(R u76 Z480 76),(R (R Z4594 u107 107) u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1338,(R Z5611 u106 106),Z1338,Z1338⟩,⟨(R Z2347 u125 125),Z6896,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3498⟩,⟨⟨(R u7 Z716 7),(R (R Z5009 u102 102) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),(R (R Z5809 u107 107) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2632,Z7225,Z2632,Z2632⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4190,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z5332,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1729,Z6242,Z1729,Z1729⟩,⟨(R u57 Z2947 57),(R Z7751 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4391,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z5493 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z6702,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4650 u112 112),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1369,(R Z5652 u124 124),Z1369,Z1369⟩,⟨Z2443,Z6926,Z2443,Z2443⟩,Z3563⟩,⟨⟨Z754,Z5200,Z754,Z754⟩,⟨Z1577,(R Z5837 u124 124),Z1577,Z1577⟩,⟨Z2662,Z7298,Z2662,Z2662⟩,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4242 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5384 u107 107),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u100 Z1845 100),(R Z6362 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z364 71),Z4446,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1219 84),(R (R Z5532 u102 102) u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2102 57),(R Z6784 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3375⟩,⟨⟨Z641,(R Z4698 u120 120),Z641,Z641⟩,⟨Z1421,(R (R Z5741 u102 102) u124 124),Z1421,Z1421⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6998 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3611⟩,⟨⟨(R u76 Z801 76),(R Z5225 u106 106),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1595,(R Z5868 u124 124),Z1595,Z1595⟩,⟨(R u117 Z2757 117),(R Z7446 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3899,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z5271 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1646,Z6030,Z1646,Z1646⟩,⟨Z2843,Z7587,Z2843,Z2843⟩⟩,⟨⟨Z285,(R Z4303 u120 120),Z285,Z285⟩,⟨(R u54 Z1095 54),(R Z5421 u106 106),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1925,(R Z6494 u28 28),Z1925,Z1925⟩,(R u126 Z3203 126)⟩,⟨⟨Z440,(R (R Z4547 u102 102) u124 124),Z440,Z440⟩,⟨Z1282,Z5572,Z1282,Z1282⟩,⟨(R (R Z2320 u46 46) u61 61),Z6884,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3446⟩,⟨⟨Z693,Z4958,Z693,Z693⟩,⟨(R Z1495 u125 125),(R Z5791 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2610,Z7191,Z2610,Z2610⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4067,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5300 u120 120),Z917,Z917⟩,⟨(R u1 Z1675 1),Z6158,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2884,(R Z7692 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z318 71),Z4346,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R (R Z5461 u102 102) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z6594,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3256⟩,⟨⟨Z509,(R (R Z4610 u107 107) u120 120),Z509,Z509⟩,⟨Z1352,(R (R Z5623 u107 107) u124 124),Z1352,Z1352⟩,⟨Z2402,Z6901,Z2402,Z2402⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R Z5033 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,(R (R Z5816 u107 107) u124 124),Z1554,Z1554⟩,⟨Z2645,(R Z7251 u28 28),Z2645,Z2645⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4199,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1000 84),(R (R Z5363 u102 102) u106 106),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u100 Z1754 100),Z6294,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2952 121),(R Z7756 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4402,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z5498,Z1184,Z1184⟩,⟨Z2045,(R Z6749 u68 68),Z2045,Z2045⟩,Z3333⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4666 u112 112) u124 124),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1376,(R (R Z5716 u102 102) u106 106),Z1376,Z1376⟩,⟨(R Z2451 u112 112),Z6934,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3570⟩,⟨⟨Z773,(R Z5206 u124 124),Z773,Z773⟩,⟨Z1581,(R Z5842 u112 112),Z1581,Z1581⟩,⟨Z2666,Z7329,Z2666,Z2666⟩,Z3795⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4255,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1049 u53 53),(R Z5390 u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u100 Z1850 100),Z6390,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z386 u68 68),(R Z4462 u124 124),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1232 u120 120),(R Z5536 u102 102),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6811 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z649,(R Z4704 u124 124),Z649,Z649⟩,⟨(R u76 Z1426 76),(R (R (R Z5750 u102 102) u120 120) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2547 121),Z7040,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨(R u1 Z817 1),(R Z5233 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1602,(R Z5962 u68 68),Z1602,Z1602⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7451 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z5280 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1654,(R Z6062 u28 28),Z1654,Z1654⟩,⟨Z2850,(R Z7591 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R Z295 u102 102),Z4314,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1114,(R Z5429 u124 124),Z1114,Z1114⟩,⟨Z1931,Z6514,Z1931,Z1931⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z460,(R Z4566 u106 106),Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5578 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2330,Z6888,Z2330,Z2330⟩,Z3458⟩,⟨⟨Z702,Z4971,Z702,Z702⟩,⟨(R Z1499 u125 125),(R (R Z5797 u107 107) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2616,Z7196,Z2616,Z2616⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4086 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z5310 u120 120) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1695 65),Z6178,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2891 54),Z7724,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4359 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5475 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z6642,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z3260 u125 125)⟩,⟨⟨Z519,(R Z4622 u112 112),Z519,Z519⟩,⟨Z1360,(R Z5632 u112 112),Z1360,Z1360⟩,⟨Z2408,Z6908,Z2408,Z2408⟩,Z3521⟩,⟨⟨(R u71 Z739 71),Z5042,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1559,(R (R Z5821 u112 112) u124 124),Z1559,Z1559⟩,⟨Z2652,Z7259,Z2652,Z2652⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4215 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1007 84),(R Z5367 u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,Z6314,Z1782,Z1782⟩,⟨(R u121 Z2957 121),(R Z7766 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4418,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R (R Z5506 u120 120) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2055 u36 36),(R (R Z6754 u28 28) u68 68),(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3351⟩,⟨⟨Z621,(R Z4681 u120 120),Z621,Z621⟩,⟨Z1385,(R (R Z5725 u102 102) u112 112),Z1385,Z1385⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6940,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3579⟩,⟨⟨(R Z780 u12 12),(R Z5212 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1585,(R (R Z5852 u112 112) u124 124),Z1585,Z1585⟩,⟨Z2677,(R Z7413 u28 28),Z2677,Z2677⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4270 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1064 117),Z5396,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6410 u28 28),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4518 u102 102) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),(R Z5545 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2200,(R (R Z6841 u28 28) u68 68),Z2200,Z2200⟩,Z3412⟩,⟨⟨Z653,(R (R Z4723 u120 120) u124 124),Z653,Z653⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5762 u106 106),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2560,Z7079,Z2560,Z2560⟩,Z3632⟩,⟨⟨(R u1 Z827 1),(R Z5244 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1606,(R Z5978 u68 68),Z1606,Z1606⟩,⟨(R (R u117 Z2771 117) u125 125),Z7456,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3943,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),Z5287,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1658,Z6094,Z1658,Z1658⟩,⟨(R u117 Z2865 117),(R Z7596 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4327 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u118 118),Z5437,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,(R Z6538 u28 28),Z1977,Z1977⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z469 76),(R (R Z4582 u106 106) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1322,(R (R Z5599 u102 102) u107 107),Z1322,Z1322⟩,⟨(R Z2342 u125 125),Z6892,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3475⟩,⟨⟨(R u7 Z707 7),(R (R Z5002 u102 102) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1536 126),(R (R Z5804 u107 107) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2623,(R Z7217 u28 28),Z2623,Z2623⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R Z5316 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),Z6202,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2940 57),(R Z7739 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4382 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5480 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z6666,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R Z545 u107 107),(R Z4637 u120 120),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),(R Z5641 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,Z6917,Z2423,Z2423⟩,Z3547⟩,⟨⟨(R u71 Z746 71),(R Z5048 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1564,Z5827,Z1564,Z1564⟩,⟨Z2658,Z7275,Z2658,Z2658⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4226 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5376 u106 106),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1791,Z6342,Z1791,Z1791⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u7 Z343 7),(R Z4430 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1208 u20 20),(R Z5514 u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2089 57),(R Z6761 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3357⟩,⟨⟨Z631,(R Z4686 u124 124),Z631,Z631⟩,⟨Z1390,(R (R Z5732 u102 102) u112 112),Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R Z6961 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨(R u76 Z790 76),(R Z5220 u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1590,(R Z5861 u120 120),Z1590,Z1590⟩,⟨(R u100 Z2695 100),Z7420,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4278 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z5403,Z1077,Z1077⟩,⟨Z1893,Z6430,Z1893,Z1893⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z421 65),(R Z4531 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R Z5556 u107 107) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2209,(R (R Z6846 u28 28) u68 68),Z2209,Z2209⟩,Z3424⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4929,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5774 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u54 Z2572 54),Z7142,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3644⟩,⟨⟨(R u65 Z847 65),(R Z5260 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5994 u68 68),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7471,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R (R Z5266 u102 102) u124 124),Z864,Z864⟩,⟨Z1638,(R Z6018 u68 68),Z1638,Z1638⟩,⟨Z2832,(R Z7568 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z268,Z4291,Z268,Z268⟩,⟨Z1088,(R Z5410 u124 124),Z1088,Z1088⟩,⟨(R u117 Z1911 117),(R Z6454 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z4543 u102 102) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R Z5566 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z6866 u68 68),Z2310,Z2310⟩,Z3441⟩,⟨⟨Z680,Z4946,Z680,Z680⟩,⟨Z1485,(R (R Z5781 u106 106) u124 124),Z1485,Z1485⟩,⟨Z2602,(R Z7178 u28 28),Z2602,Z2602⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4058,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R Z5295 u112 112) u120 120),Z908,Z908⟩,⟨(R u1 Z1669 1),(R Z6130 u28 28),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u54 Z2879 54),Z7624,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u7 Z315 7),Z4338,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z5456 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),(R Z6562 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3247⟩,⟨⟨Z483,(R Z4598 u107 107),Z483,Z483⟩,⟨Z1339,(R (R Z5614 u106 106) u120 120),Z1339,Z1339⟩,⟨(R u126 Z2384 126),Z6898,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3500⟩,⟨⟨(R u7 Z719 7),(R Z5023 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1545 126),(R Z5810 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2634,Z7243,Z2634,Z2634⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4191,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,Z5334,Z969,Z969⟩,⟨(R Z1735 u36 36),(R Z6254 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7752 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4394 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5494,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6710,Z2030,Z2030⟩,Z3322⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4652 u112 112),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1372,(R (R (R Z5710 u102 102) u106 106) u112 112),Z1372,Z1372⟩,⟨(R (R Z2448 u107 107) u112 112),Z6930,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3564⟩,⟨⟨Z758,Z5202,Z758,Z758⟩,⟨Z1578,(R Z5838 u112 112),Z1578,Z1578⟩,⟨Z2663,Z7302,Z2663,Z2663⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4243 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z5387 u107 107) u120 120),Z1023,Z1023⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6366,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z368 71),Z4450,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R (R Z5533 u102 102) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2126 121),(R Z6790 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3380⟩,⟨⟨Z644,(R Z4699 u120 120),Z644,Z644⟩,⟨(R u84 Z1422 84),(R Z5742 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2541 121),(R Z6999 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨(R Z808 u112 112),Z5227,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1598,(R (R Z5872 u120 120) u124 124),Z1598,Z1598⟩,⟨(R u117 Z2758 117),(R Z7447 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3911,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z888 u20 20),(R (R Z5274 u106 106) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1649,Z6046,Z1649,Z1649⟩,⟨(R Z2846 u53 53),(R Z7588 u28 28),(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨Z287,(R Z4306 u124 124),Z287,Z287⟩,⟨Z1103,(R Z5424 u112 112),Z1103,Z1103⟩,⟨(R u54 Z1927 54),Z6498,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u126 Z3205 126)⟩,⟨⟨Z450,(R (R Z4554 u106 106) u107 107),Z450,Z450⟩,⟨Z1288,(R Z5574 u120 120),Z1288,Z1288⟩,⟨(R Z2321 u61 61),Z6885,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3449⟩,⟨⟨Z699,Z4960,Z699,Z699⟩,⟨(R Z1496 u125 125),(R (R Z5793 u107 107) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2611 u118 118),(R Z7192 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4078 u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R Z5301 u124 124),Z932,Z932⟩,⟨(R u65 Z1689 65),Z6162,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2885,(R Z7694 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z319 71),Z4347,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5463 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z6602,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3257⟩,⟨⟨Z512,(R (R Z4614 u107 107) u124 124),Z512,Z512⟩,⟨Z1353,Z5626,Z1353,Z1353⟩,⟨Z2404,Z6902,Z2404,Z2404⟩,Z3506⟩,⟨⟨(R u7 Z725 7),(R Z5034 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1555,(R Z5817 u112 112),Z1555,Z1555⟩,⟨Z2646,(R Z7252 u28 28),Z2646,Z2646⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4211 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R (R Z5364 u102 102) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6298,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u121 Z2953 121),(R Z7757 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4410 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,(R Z5500 u120 120),Z1191,Z1191⟩,⟨Z2050,(R Z6750 u68 68),Z2050,Z2050⟩,Z3337⟩,⟨⟨Z599,(R Z4670 u112 112),Z599,Z599⟩,⟨Z1378,(R (R Z5719 u102 102) u107 107),Z1378,Z1378⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6936 u28 28),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3572⟩,⟨⟨Z774,Z5208,Z774,Z774⟩,⟨Z1582,(R Z5846 u112 112),Z1582,Z1582⟩,⟨Z2667,(R Z7355 u28 28),Z2667,Z2667⟩,Z3799⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4258,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u117 Z1053 117),Z5391,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6394,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u57 Z3030 57)⟩,⟨⟨Z387,Z4466,Z387,Z387⟩,⟨Z1235,(R (R Z5539 u102 102) u120 120),Z1235,Z1235⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6815 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3386⟩,⟨⟨Z650,Z4706,Z650,Z650⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5751 u102 102) u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u121 Z2548 121),(R Z7043 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩,⟨⟨(R u1 Z821 1),Z5234,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1603,(R Z5966 u68 68),Z1603,Z1603⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7452 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3931 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R Z5282 u107 107) u120 120),Z897,Z897⟩,⟨Z1655,Z6066,Z1655,Z1655⟩,⟨(R u117 Z2862 117),(R Z7592 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z296 u102 102),Z4315,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1124 u118 118),(R Z5432 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1936 54),Z6522,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3211⟩,⟨⟨(R Z461 u12 12),(R Z4567 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5584 u120 120) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6889,Z2332,Z2332⟩,Z3469⟩,⟨⟨Z703,Z4973,Z703,Z703⟩,⟨(R u126 Z1530 126),(R (R (R Z5799 u107 107) u112 112) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2617,Z7197,Z2617,Z2617⟩,Z3696⟩⟩,⟨⟨⟨Z35,Z4090,Z35,Z35⟩,⟨(R Z941 u20 20),(R Z5311 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1698 65),Z6182,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2894 54),(R Z7734 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4362 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z5476 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z6646,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u76 Z520 76),Z4626,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1361,(R Z5637 u112 112),Z1361,Z1361⟩,⟨Z2411,Z6910,Z2411,Z2411⟩,Z3524⟩,⟨⟨(R u71 Z740 71),(R Z5044 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1560,Z5823,Z1560,Z1560⟩,⟨Z2655,Z7260,Z2655,Z2655⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4218 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),(R Z5368 u102 102),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1787 u36 36),Z6322,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2961 121),(R Z7768 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4419,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5507 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2056 u36 36),(R Z6755 u68 68),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3352⟩,⟨⟨Z625,(R Z4682 u120 120),Z625,Z625⟩,⟨Z1386,(R Z5726 u102 102),Z1386,Z1386⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6941,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3589⟩,⟨⟨Z782,Z5214,Z782,Z782⟩,⟨Z1586,(R Z5854 u120 120),Z1586,Z1586⟩,⟨(R (R Z2689 u20 20) u36 36),Z7414,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4271 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5397 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6414,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z402 1),(R Z4523 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R (R Z5548 u106 106) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R (R Z6842 u28 28) u68 68),Z2202,Z2202⟩,Z3413⟩,⟨⟨Z654,(R (R Z4724 u120 120) u124 124),Z654,Z654⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5765 u106 106) u120 120),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2563,(R Z7097 u28 28),Z2563,Z2563⟩,Z3633⟩,⟨⟨(R u65 Z840 65),Z5246,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,(R Z5982 u68 68),Z1614,Z1614⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7458,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3947 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z5289 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1659,Z6102,Z1659,Z1659⟩,⟨(R u117 Z2866 117),Z7598,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4330 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1128 u118 118),(R Z5440 u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),(R Z6542 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z472,(R Z4586 u106 106),Z472,Z472⟩,⟨Z1331,(R Z5600 u102 102),Z1331,Z1331⟩,⟨(R Z2344 u125 125),Z6893,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3489⟩,⟨⟨(R u7 Z710 7),(R (R Z5003 u102 102) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),(R (R Z5805 u107 107) u124 124),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2625,Z7220,Z2625,Z2625⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4110 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R Z5318 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1704 65),Z6206,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2941 57),(R Z7742 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4383 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),Z5482,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z6678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4642 u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1365 u28 28),Z5642,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2425,Z6919,Z2425,Z2425⟩,Z3548⟩,⟨⟨(R u71 Z748 71),(R (R Z5054 u120 120) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1566,Z5831,Z1566,Z1566⟩,⟨Z2659,Z7276,Z2659,Z2659⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4230,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5379 u106 106) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u100 Z1794 100),Z6350,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z344 7),(R Z4434 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1209 84),Z5515,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),(R Z6762 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3359⟩,⟨⟨Z632,(R Z4688 u124 124),Z632,Z632⟩,⟨Z1391,(R (R (R Z5735 u102 102) u112 112) u120 120),Z1391,Z1391⟩,⟨(R u57 Z2521 57),(R Z6993 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3606⟩,⟨⟨(R u76 Z795 76),Z5221,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1591,(R Z5862 u124 124),Z1591,Z1591⟩,⟨(R u84 Z2696 84),Z7429,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4282,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5405 u120 120),Z1079,Z1079⟩,⟨(R Z1894 u53 53),Z6438,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R Z3069 u107 107) u124 124)⟩,⟨⟨(R u65 Z422 65),(R Z4532 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R Z5557 u107 107) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u44 44),(R (R Z6847 u28 28) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3425⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4931,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5776 u106 106) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u54 Z2573 54),Z7149,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3645⟩,⟨⟨(R u65 Z849 65),(R (R Z5261 u102 102) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5998 u68 68),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7478,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,(R Z5267 u102 102),Z873,Z873⟩,⟨Z1640,(R Z6022 u68 68),Z1640,Z1640⟩,⟨Z2834,(R Z7578 u28 28),Z2834,Z2834⟩⟩,⟨⟨Z269,Z4294,Z269,Z269⟩,⟨(R u54 Z1089 54),(R (R Z5415 u120 120) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u117 Z1914 117),Z6474,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z4544 u102 102) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z5569 u112 112) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6867 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3443⟩,⟨⟨Z683,Z4952,Z683,Z683⟩,⟨Z1487,(R (R (R Z5786 u106 106) u120 120) u124 124),Z1487,Z1487⟩,⟨(R Z2607 u118 118),Z7179,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4062,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z909,(R (R Z5296 u112 112) u124 124),Z909,Z909⟩,⟨(R u1 Z1672 1),Z6134,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2881 54),Z7630,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4339,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R Z5457 u102 102) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),(R Z6566 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3254⟩,⟨⟨(R Z491 u106 106),(R Z4599 u107 107),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1340,(R Z5619 u107 107),Z1340,Z1340⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6899,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),(R (R Z5027 u107 107) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2635,(R Z7248 u28 28),Z2635,Z2635⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z997 84),Z5344,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1736 u36 36),Z6258,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2949 121),(R Z7753 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4398,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R Z5496 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2038,(R Z6713 u68 68),Z2038,Z2038⟩,Z3323⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z4654 u112 112),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1374,(R (R Z5711 u102 102) u106 106),Z1374,Z1374⟩,⟨(R (R Z2449 u107 107) u112 112),Z6931,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3566⟩,⟨⟨Z762,Z5203,Z762,Z762⟩,⟨Z1579,(R (R Z5840 u112 112) u120 120),Z1579,Z1579⟩,⟨Z2664,(R Z7310 u28 28),Z2664,Z2664⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4246 u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1044,(R (R Z5388 u107 107) u124 124),Z1044,Z1044⟩,⟨(R u100 Z1847 100),Z6370,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z369 71),(R Z4458 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R Z5534 u102 102),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z6807 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z646,(R Z4700 u120 120),Z646,Z646⟩,⟨(R u76 Z1423 76),(R (R Z5744 u102 102) u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2542 121),Z7006,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩,⟨⟨Z811,Z5229,Z811,Z811⟩,⟨Z1600,(R Z5954 u68 68),Z1600,Z1600⟩,⟨(R u117 Z2761 117),(R Z7448 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3915,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R (R Z5275 u106 106) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1652,Z6054,Z1652,Z1652⟩,⟨(R Z2848 u53 53),(R Z7589 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z290,Z4310,Z290,Z290⟩,⟨Z1105,Z5425,Z1105,Z1105⟩,⟨Z1928,Z6502,Z1928,Z1928⟩,(R u126 Z3206 126)⟩,⟨⟨Z457,(R Z4558 u106 106),Z457,Z457⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5575 u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2323,Z6886,Z2323,Z2323⟩,Z3452⟩,⟨⟨Z700,Z4961,Z700,Z700⟩,⟨(R Z1497 u125 125),(R (R Z5794 u107 107) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2612 u118 118),Z7193,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4079 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z5302,Z935,Z935⟩,⟨(R u65 Z1692 65),Z6166,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2888,(R Z7695 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),Z4350,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z5468 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z6622,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3258 u125 125)⟩,⟨⟨(R Z514 u12 12),(R Z4618 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1355,(R Z5629 u120 120),Z1355,Z1355⟩,⟨Z2406,Z6904,Z2406,Z2406⟩,Z3517⟩,⟨⟨(R u71 Z733 71),(R Z5036 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1557,(R Z5818 u112 112),Z1557,Z1557⟩,⟨Z2649,(R Z7254 u28 28),Z2649,Z2649⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4212 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),(R Z5365 u102 102),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1765,Z6306,Z1765,Z1765⟩,⟨(R u121 Z2955 121),(R Z7758 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4411 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1196,(R Z5501 u124 124),Z1196,Z1196⟩,⟨(R Z2052 u36 36),(R Z6751 u68 68),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3339⟩,⟨⟨Z609,Z4674,Z609,Z609⟩,⟨Z1379,(R (R (R Z5722 u102 102) u107 107) u120 120),Z1379,Z1379⟩,⟨(R Z2453 u107 107),Z6937,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3574⟩,⟨⟨Z778,Z5209,Z778,Z778⟩,⟨Z1583,(R (R (R Z5850 u112 112) u120 120) u124 124),Z1583,Z1583⟩,⟨Z2668,(R Z7356 u28 28),Z2668,Z2668⟩,Z3800⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4259,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u117 Z1056 117),Z5392,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z6398,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4514 u102 102) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5541 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6832 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z651,(R (R Z4721 u120 120) u124 124),Z651,Z651⟩,⟨(R u84 Z1431 84),(R (R (R Z5758 u106 106) u107 107) u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7051,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩,⟨⟨(R u1 Z823 1),Z5239,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1604,(R Z5970 u68 68),Z1604,Z1604⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7454,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3935 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z5285 u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1656,Z6082,Z1656,Z1656⟩,⟨(R u117 Z2863 117),(R Z7594 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z297 u102 102),Z4318,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1125 u118 118),(R Z5434 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1937,Z6526,Z1937,Z1937⟩,Z3231⟩,⟨⟨(R Z462 u12 12),(R Z4570 u106 106),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1317,(R Z5586 u124 124),Z1317,Z1317⟩,⟨Z2334,Z6890,Z2334,Z2334⟩,Z3471⟩,⟨⟨Z704,Z4985,Z704,Z704⟩,⟨(R u126 Z1533 126),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2619,Z7199,Z2619,Z2619⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4098,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u20 20),(R Z5312 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1700 65),Z6190,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2897,(R Z7735 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z325 71),Z4366,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R Z5478 u107 107) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z6654,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z522 76),Z4627,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1362 u28 28),Z5638,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2412,Z6915,Z2412,Z2412⟩,Z3545⟩,⟨⟨(R u71 Z742 71),(R Z5045 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1562,(R Z5825 u120 120),Z1562,Z1562⟩,⟨Z2656,Z7262,Z2656,Z2656⟩,Z3757⟩⟩,⟨⟨⟨Z88,Z4223,Z88,Z88⟩,⟨(R u84 Z1011 84),(R (R Z5370 u102 102) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1788 u36 36),Z6330,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2962 121),Z7779,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4426 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1206,(R Z5508 u124 124),Z1206,Z1206⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z6756 u68 68),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,Z3353⟩,⟨⟨Z628,(R Z4683 u120 120),Z628,Z628⟩,⟨Z1388,(R (R Z5729 u102 102) u120 120),Z1388,Z1388⟩,⟨(R (R Z2479 u44 44) u64 64),Z6944,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3591⟩,⟨⟨(R Z783 u12 12),Z5216,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1588,Z5856,Z1588,Z1588⟩,⟨(R (R Z2691 u20 20) u36 36),Z7416,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4274 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z5400 u112 112) u120 120),Z1070,Z1070⟩,⟨(R u100 (R Z1867 u68 68) 100),Z6418,(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z415 65),(R Z4529 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z5551 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,(R (R Z6843 u28 28) u68 68),Z2204,Z2204⟩,Z3415⟩,⟨⟨Z657,(R Z4727 u120 120),Z657,Z657⟩,⟨Z1447,(R (R Z5768 u106 106) u112 112),Z1447,Z1447⟩,⟨(R u54 Z2567 54),Z7100,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3635⟩,⟨⟨(R u65 Z843 65),(R (R Z5258 u102 102) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5986 u68 68),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7459,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3963 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z5290 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1663 1),Z6118,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2868,Z7602,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z306 7),(R Z4331 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1129,(R Z5441 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1984 7),(R Z6546 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3243⟩,⟨⟨(R u76 Z477 76),(R Z4587 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1336,(R Z5602 u102 102),Z1336,Z1336⟩,⟨(R Z2345 u125 125),Z6894,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3491⟩,⟨⟨(R u7 Z713 7),(R (R Z5005 u102 102) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1541 126),(R Z5806 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2626,Z7222,Z2626,Z2626⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4114 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),Z5321,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1706,Z6222,Z1706,Z1706⟩,⟨(R u57 Z2945 57),(R Z7743 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4386 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5485 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z6682,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3318⟩,⟨⟨(R u76 Z578 76),Z4646,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1366 u28 28),(R Z5644 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2427,Z6921,Z2427,Z2427⟩,Z3550⟩,⟨⟨(R u71 Z749 71),(R Z5197 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1569,(R (R Z5835 u120 120) u124 124),Z1569,Z1569⟩,⟨Z2660,Z7290,Z2660,Z2660⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4231,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5382 u107 107),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u100 Z1797 100),Z6354,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z362 71),(R Z4442 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5518 u120 120),Z1210,Z1210⟩,⟨(R u57 Z2097 57),(R Z6780 u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372⟩,⟨⟨Z635,Z4690,Z635,Z635⟩,⟨Z1392,(R Z5738 u102 102),Z1392,Z1392⟩,⟨(R u57 Z2522 57),(R Z6995 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3609⟩,⟨⟨(R u76 Z796 76),Z5222,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1592,(R (R Z5866 u120 120) u124 124),Z1592,Z1592⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7437,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4283,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5406 u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1895 u53 53),Z6442,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4535 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5560,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u44 44),(R Z6849 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3427⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4934 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5777 u106 106) u124 124),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2576,Z7155,Z2576,Z2576⟩,Z3647⟩,⟨⟨(R u65 Z854 65),(R Z5262 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6002 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7482,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5269 u106 106),Z882,Z882⟩,⟨Z1642,(R Z6026 u68 68),Z1642,Z1642⟩,⟨Z2842,Z7585,Z2842,Z2842⟩⟩,⟨⟨Z270,(R Z4302 u120 120),Z270,Z270⟩,⟨(R u54 Z1092 54),(R Z5420 u102 102),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1919 u102 102),Z6486,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 Z3202 126)⟩,⟨⟨Z436,(R (R Z4546 u102 102) u124 124),Z436,Z436⟩,⟨(R u121 Z1280 121),(R Z5571 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6882 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3445⟩,⟨⟨Z689,(R Z4955 u102 102),Z689,Z689⟩,⟨Z1490,(R Z5790 u107 107),Z1490,Z1490⟩,⟨(R Z2608 u118 118),Z7189,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4063,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,Z5298,Z915,Z915⟩,⟨(R u1 Z1674 1),Z6142,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2882 54),(R Z7645 u28 28),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4342 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5458 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z6590,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3255⟩,⟨⟨Z493,(R Z4602 u107 107),Z493,Z493⟩,⟨Z1341,(R (R Z5622 u107 107) u120 120),Z1341,Z1341⟩,⟨Z2401,Z6900,Z2401,Z2401⟩,Z3503⟩,⟨⟨(R u7 Z722 7),Z5030,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R (R Z5815 u107 107) u120 120),Z1553,Z1553⟩,⟨Z2643,(R Z7250 u28 28),Z2643,Z2643⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4195,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),Z5346,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1741 100),Z6282,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2951 121),(R Z7754 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4399,Z334,Z334⟩,⟨Z1182,(R Z5497 u124 124),Z1182,Z1182⟩,⟨Z2044,(R Z6745 u68 68),Z2044,Z2044⟩,Z3326⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4662 u112 112) u120 120),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1375,(R (R (R Z5714 u102 102) u106 106) u120 120),Z1375,Z1375⟩,⟨(R (R Z2450 u107 107) u112 112),Z6933,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3569⟩,⟨⟨Z768,(R Z5205 u120 120),Z768,Z768⟩,⟨Z1580,(R (R Z5841 u112 112) u124 124),Z1580,Z1580⟩,⟨Z2665,(R Z7322 u28 28),Z2665,Z2665⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4254,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1046 u53 53),(R Z5389 u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6382,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z370 71),(R Z4459 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),(R (R Z5535 u102 102) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2145,(R (R Z6808 u28 28) u68 68),Z2145,Z2145⟩,Z3384⟩,⟨⟨Z647,(R Z4702 u124 124),Z647,Z647⟩,⟨(R u84 Z1425 84),(R (R Z5745 u102 102) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7038,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3615⟩,⟨⟨(R u1 Z814 1),(R Z5232 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1601,(R Z5958 u68 68),Z1601,Z1601⟩,⟨(R u117 Z2764 117),(R Z7450 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3919,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),(R Z5279 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1653,Z6058,Z1653,Z1653⟩,⟨(R Z2849 u53 53),(R Z7590 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z294,Z4311,Z294,Z294⟩,⟨Z1108,(R Z5428 u120 120),Z1108,Z1108⟩,⟨(R u54 Z1930 54),Z6510,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u126 Z3209 126)⟩,⟨⟨Z459,(R (R Z4562 u106 106) u112 112),Z459,Z459⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5576,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2325,Z6887,Z2325,Z2325⟩,Z3454⟩,⟨⟨Z701,(R Z4963 u120 120),Z701,Z701⟩,⟨(R Z1498 u125 125),(R (R Z5796 u107 107) u112 112),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2613,Z7195,Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4082 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5305 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1694 65),Z6174,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2890 54),Z7713,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4358 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z5470 u106 106) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z6634,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z515 u12 12),(R Z4619 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1358,(R Z5630 u124 124),Z1358,Z1358⟩,⟨Z2407,(R Z6907 u28 28),Z2407,Z2407⟩,Z3519⟩,⟨⟨(R u71 Z736 71),(R (R Z5040 u112 112) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1558,(R (R Z5820 u112 112) u120 120),Z1558,Z1558⟩,⟨Z2651,(R Z7255 u28 28),Z2651,Z2651⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4214 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1005 84),(R (R Z5366 u102 102) u112 112),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1779,(R Z6310 u28 28),Z1779,Z1779⟩,⟨(R u121 Z2956 121),(R Z7760 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4414 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z5502,Z1197,Z1197⟩,⟨(R Z2053 u36 36),(R Z6753 u68 68),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3341⟩,⟨⟨Z620,Z4676,Z620,Z620⟩,⟨Z1384,(R (R Z5724 u102 102) u107 107),Z1384,Z1384⟩,⟨Z2463,Z6939,Z2463,Z2463⟩,Z3575⟩,⟨⟨(R Z779 u12 12),(R Z5211 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1584,(R (R Z5851 u112 112) u120 120),Z1584,Z1584⟩,⟨Z2671,Z7367,Z2671,Z2671⟩,Z3818⟩⟩,⟨⟨⟨Z194,Z4262,Z194,Z194⟩,⟨(R u117 Z1058 117),(R Z5394 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1856 100),Z6406,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4515 u102 102) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5543 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6839 u28 28) u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3390⟩,⟨⟨Z652,(R (R Z4722 u120 120) u124 124),Z652,Z652⟩,⟨(R u76 Z1432 76),(R (R (R Z5759 u106 106) u107 107) u124 124),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7075,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩,⟨⟨(R u1 Z825 1),Z5241,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1605,(R Z5974 u68 68),Z1605,Z1605⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7455,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3939 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z5286,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1657,Z6090,Z1657,Z1657⟩,⟨(R u117 Z2864 117),(R Z7595 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4326 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1126 u118 118),(R Z5436 u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u54 Z1940 54),(R Z6534 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z467 76),(R (R Z4578 u106 106) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1319,(R (R Z5598 u102 102) u106 106),Z1319,Z1319⟩,⟨Z2336,(R Z6891 u28 28),Z2336,Z2336⟩,Z3472⟩,⟨⟨Z705,(R Z4988 u120 120),Z705,Z705⟩,⟨(R u126 Z1535 126),(R Z5802 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,Z7200,Z2620,Z2620⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4099,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,Z5313,Z943,Z943⟩,⟨(R u65 Z1701 65),(R Z6194 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2939 57),(R Z7736 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4379 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R (R Z5479 u107 107) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z6662,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u76 Z525 76),Z4630,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1363 u28 28),(R Z5640 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2413,Z6916,Z2413,Z2413⟩,Z3546⟩,⟨⟨(R u71 Z745 71),Z5046,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1563,(R Z5826 u124 124),Z1563,Z1563⟩,⟨Z2657,Z7263,Z2657,Z2657⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4224,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5372 u102 102),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1790 u36 36),Z6338,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z342 7),(R Z4427 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u20 20),(R Z5510 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2086 57),(R Z6757 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3355⟩,⟨⟨Z629,(R Z4684 u120 120),Z629,Z629⟩,⟨Z1389,(R (R Z5730 u102 102) u124 124),Z1389,Z1389⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6945,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3593⟩,⟨⟨(R u76 Z785 76),(R Z5219 u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1589,(R (R Z5860 u120 120) u124 124),Z1589,Z1589⟩,⟨(R (R Z2692 u20 20) u36 36),Z7418,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4275 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5402 u112 112),Z1076,Z1076⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z418 65),(R Z4530 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5553 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,(R (R Z6845 u28 28) u68 68),Z2207,Z2207⟩,Z3422⟩,⟨⟨Z663,(R Z4730 u124 124),Z663,Z663⟩,⟨Z1461,(R (R (R Z5771 u106 106) u112 112) u120 120),Z1461,Z1461⟩,⟨Z2570,Z7104,Z2570,Z2570⟩,Z3642⟩,⟨⟨(R u65 Z845 65),(R (R Z5259 u102 102) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5990 u28 28) u68 68),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7460,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3967 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5291,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1666 1),Z6122,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2869,Z7609,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z308 7),(R Z4334 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1132 7),(R (R Z5454 u102 102) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),(R Z6550 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3245⟩,⟨⟨(R u76 Z478 76),(R Z4590 u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1337,(R (R Z5605 u102 102) u120 120),Z1337,Z1337⟩,⟨(R Z2346 u125 125),Z6895,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3495⟩,⟨⟨(R u7 Z714 7),(R Z5006 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1542 126),(R (R Z5808 u107 107) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2629,Z7224,Z2629,Z2629⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4118,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R Z5329 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1712,Z6226,Z1712,Z1712⟩,⟨(R u57 Z2946 57),(R Z7748 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4390,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z5486 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z6686,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4647,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1368,(R (R Z5650 u120 120) u124 124),Z1368,Z1368⟩,⟨Z2441,Z6923,Z2441,Z2441⟩,Z3551⟩,⟨⟨(R u71 Z751 71),(R Z5198 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1574,(R Z5836 u120 120),Z1574,Z1574⟩,⟨Z2661,Z7292,Z2661,Z2661⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4232,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R (R Z5383 u107 107) u112 112),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R Z1817 u107 107),Z6358,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3018⟩,⟨⟨(R u71 Z363 71),(R Z4443 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1213 84),(R Z5519 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2099 57),(R (R Z6783 u28 28) u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3373⟩,⟨⟨Z638,Z4691,Z638,Z638⟩,⟨Z1393,(R (R Z5740 u102 102) u120 120),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z6996 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3610⟩,⟨⟨Z798,(R Z5224 u102 102),Z798,Z798⟩,⟨Z1594,(R Z5867 u120 120),Z1594,Z1594⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7441,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4286 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,Z5407,Z1082,Z1082⟩,⟨(R Z1897 u53 53),Z6446,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z4541 u102 102) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z5563 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2213 u44 44),(R Z6853 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3428⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4935 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5778 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u54 Z2579 54),Z7158,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3649⟩,⟨⟨(R u65 Z856 65),(R Z5263 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1635,(R Z6006 u68 68),Z1635,Z1635⟩,⟨Z2825,(R Z7491 u28 28),Z2825,Z2825⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29813 ok29813)
