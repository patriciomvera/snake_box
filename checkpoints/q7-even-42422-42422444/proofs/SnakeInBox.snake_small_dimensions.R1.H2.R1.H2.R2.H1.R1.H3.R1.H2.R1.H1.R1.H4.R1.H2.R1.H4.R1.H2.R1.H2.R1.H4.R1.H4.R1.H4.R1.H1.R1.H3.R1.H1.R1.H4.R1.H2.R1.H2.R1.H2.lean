import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s28882 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 127005875298467) (lf 128654404042796) (lf 127005875298467) (lf 127005875298467)) (node (lf 7896134315035445444742) (lf 9150566961834990714964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407546245347) (lf 891813885987192852) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 42333143965709) (lf 15301640203) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 134701181108260) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7453223280784909303834) (lf 2023635) (lf 2023635))) (node (node (lf 83418980840616371454885892) (lf 1080966172666970123) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802505322663) (lf 8412634130898297126964) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 7231844327605877866504) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 1071964470836527172) (lf 3326217) (lf 3326217))) (node (node (lf 1302559) (lf 126454307012636) (lf 1302559) (lf 1302559)) (node (lf 12819308721) (lf 8855401027962940342330) (lf 12819308721) (lf 12819308721)) (node (lf 15369789635) (lf 7453178237092054122508) (lf 15369789635) (lf 15369789635)) (lf 3522875))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 129204361732267) (lf 109963377180726) (lf 129204361732267) (lf 129204361732267)) (node (lf 12101532535098123534404) (lf 8855491115348650704982) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15906726061) (lf 6980091924) (lf 15906726061) (lf 15906726061))) (node (node (lf 647215) (lf 954857684640038923) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 8412526040109193527340) (lf 3691421747) (lf 3691421747)) (node (lf 13758963857) (lf 5534653800828964536328) (lf 13758963857) (lf 13758963857)) (node (lf 7986667575) (lf 7305793446681575456800) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825393673) (lf 1117002666804314123) (lf 3825393673) (lf 3825393673)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 792708308187611144) (lf 5973385289) (lf 5973385289)) (lf 3490073)) (node (node (lf 12819095703) (lf 9150395794262824747036) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8633995070778330677320) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 7969759128750899150860) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342667))) (node (node (node (lf 11074084997) (lf 954848891969896476) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 131953878499386) (lf 130304007577771) (lf 130304007577771)) (node (lf 120410416455883) (lf 1103464381204840456) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 6494019608349008805910) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842271574581133446) (lf 954862082686615563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11363446580124630417428) (lf 9150485875051465343020) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 6107586579) (lf 882780298318872584) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543862660726840) (lf 828753597881057318) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85231410240267290920763402) (lf 1080980466318344203) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844155546) (lf 8486457137089800208438) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 121510733373595) (lf 972852293282758664) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 12013838499) (lf 8043681221830785957916) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115941660810297348) (lf 8412697192288196706376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407143526599) (lf 972859988789870612) (lf 131407143526599) (lf 131407143526599)) (lf 3391835))) (node (node (node (lf 9740205138888510980100) (lf 11543085067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 131955086458956) (lf 3288719403) (lf 3288719403)) (node (lf 14832738507) (lf 134704670638100) (lf 14832738507) (lf 14832738507)) (node (lf 16175194349) (lf 909809595080851478) (lf 16175194349) (lf 16175194349))) (node (node (lf 1319057) (lf 918834388870463542) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123407855638) (lf 8412535051706494795828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522401300) (lf 7305586267904576503816) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2015422) (lf 7969849224932702535736) (lf 2015422) (lf 2015422))) (node (node (lf 18143888236565) (lf 1080989264223535204) (lf 18143888236565) (lf 18143888236565)) (node (lf 1432179319744348190) (lf 9150666024534118629430) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 12913148743045081579550) (lf 1071933684510261260) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309873)) (node (node (lf 125906229436579) (lf 9150548916650155622428) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 8486466156383682871372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 792721498568917012) (lf 66528037642343) (lf 66528037642343)) (lf 3408231)))) (node (node (node (node (lf 286731) (lf 3391859) (lf 286731) (lf 286731)) (node (lf 1035927981531652230) (lf 102266661453876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8486466157489704943750) (lf 9150621005030519259220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962059) (lf 101162049536020) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000833945388945089052676) (lf 15436177510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 134701583761450) (lf 1695943) (lf 1695943)) (node (lf 1728691) (lf 7010528444612839030810) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 954873077803057159) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 8412670159695316156468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270019068054) (lf 720650713478463496) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162383)) (node (node (lf 6375612447) (lf 6715389547731715719196) (lf 6375612447) (lf 6375612447)) (node (lf 12685090977) (lf 8855464078357723643962) (lf 12685090977) (lf 12685090977)) (node (lf 15504007331) (lf 7010483400919983849484) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 1335443) (lf 10470121500) (lf 1335443) (lf 1335443)) (node (lf 8633913991695816810634) (lf 125356540198966) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 110514274869385) (lf 8855473103149164445786) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 7231817313704694988822) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302673) (lf 981879286095626284) (lf 1302673) (lf 1302673)) (node (lf 12550840499) (lf 8855256905078282829868) (lf 12550840499) (lf 12550840499)) (node (lf 1974473) (lf 6272523563778688778248) (lf 1974473) (lf 1974473)) (node (lf 16712130743) (lf 909815092638990368) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825475605) (lf 1026932871938015243) (lf 3825475605) (lf 3825475605)) (node (lf 34638576050203) (lf 7527172402059630149686) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 828737104535552008) (lf 14564384969) (lf 14564384969)) (lf 3293467)) (node (node (lf 10805829789) (lf 7896026204447548293148) (lf 10805829789) (lf 10805829789)) (node (lf 14161600707) (lf 8043735289215570313288) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820014244) (lf 828739304229896204) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 963856091493089308) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 117661166649416) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768067) (lf 1103489669972656136) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943847) (lf 7305739397988488773654) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 981883684142137396) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 9150539918246993887276) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 74773099085832) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 882796793409601574) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407194837147) (lf 981902375839809622) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 8486466144289054965814) (lf 12685107381) (lf 12685107381)) (node (lf 990912328639266970) (lf 738667307118788620) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326247)) (node (node (lf 15235080355) (lf 8855337961075482624028) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 8486529204579442917448) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 747682203089190932) (lf 135805726941351) (lf 135805726941351)) (lf 3539291))) (node (node (node (lf 109960357789828) (lf 12214919222) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 112713566560397) (lf 134700241584150) (lf 112713566560397) (lf 112713566560397)) (node (lf 974947) (lf 6789122479731647971354) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 981884783653765174) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 7379535397975390371892) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098999269854716114) (lf 675614717875765256) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3187075) (lf 8781541992974418231352) (lf 3187075) (lf 3187075))) (node (node (lf 10477894764999764770828) (lf 1117019160754192486) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325087) (lf 8043681238323460374586) (lf 12819325087) (lf 12819325087)) (node (lf 1810649) (lf 6272568601973985820684) (lf 1810649) (lf 1810649)) (lf 3473717)) (node (node (lf 125906229436549) (lf 8855473069064303984668) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687899719) (lf 8855464088253328293964) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 891800691847462932) (lf 62129454227529) (lf 62129454227529)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 117659824472116) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 8486484176279750525014) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690250) (lf 107759119400980) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 6346382602072256233604) (lf 16107266160) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369155862660497424) (lf 128658296356966) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16040714439) (lf 1103500669115629636) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 747685506053357600) (lf 2007253) (lf 2007253))) (node (node (lf 7896026205551422750854) (lf 963880280480464968) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 8412679166894570913844) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 7453223270889304653832) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 4228112407) (lf 8633850931400998748188) (lf 4228112407) (lf 4228112407)) (node (lf 104466222612640) (lf 8855491099955487916090) (lf 104466222612640) (lf 104466222612640)) (node (lf 57731139018789) (lf 7969714092754625363980) (lf 57731139018789) (lf 57731139018789)) (lf 3211591))) (node (node (node (lf 1089541) (lf 810733704162213916) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 136351656640566) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490495625) (lf 9150621013826612281444) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 7231844335302459260950) (lf 1957999) (lf 1957999))) (node (node (lf 1433739) (lf 1116987273641295883) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 7527172396562072010796) (lf 12282388643) (lf 12282388643)) (node (lf 1080977173958426768) (lf 675614712372822024) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16577781975) (lf 7969759141945038684196) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155861) (lf 1080976068271767563) (lf 5973155861) (lf 5973155861)) (node (lf 1414162721943142426) (lf 8412616117599299239990) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16711885013) (lf 7453367386077380771848) (lf 16711885013) (lf 16711885013)) (lf 3473693)) (node (node (lf 1319069) (lf 9150404801462079504412) (lf 1319069) (lf 1319069)) (node (lf 8338874188302428700867) (lf 8855392028460266979400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 747680004065902612) (lf 61029942616103) (lf 61029942616103)) (lf 3391829))) (node (node (node (lf 319495) (lf 1026906486276390940) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 128656283091016) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058123378647646346) (lf 134699569807372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 855766399552307222) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 1035926879670681652) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675319574692) (lf 8855473077860397006892) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698569923) (lf 5903633718300100444168) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 828755796904312874) (lf 2007229) (lf 2007229))) (node (node (lf 120409073901723) (lf 1026940571136852058) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548461) (lf 8855419040162426601526) (lf 1548461) (lf 1548461)) (node (lf 14832853197) (lf 828739301008375820) (lf 14832853197) (lf 14832853197)) (lf 3375405)) (node (node (lf 29140078338083) (lf 8412670146501176623132) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111478853765) (lf 8634112164368642523208) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 882790193923571732) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342687))) (node (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (node (lf 15906480269) (lf 1103483074513403936) (lf 15906480269) (lf 15906480269)) (node (lf 811059) (lf 7453205266386399789082) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 1080963975187660854) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 7527172400960118521908) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 6272586614173472079880) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 972881980096708670) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 1117021359777448042) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564831) (lf 8855337977568157040698) (lf 1564831) (lf 1564831)) (node (lf 14765719712) (lf 6051225687487578062860) (lf 14765719712) (lf 14765719712)) (lf 3408183)) (node (node (lf 1026919682161262724) (lf 102266124582956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768226848774) (lf 8855491109851092566092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757368004680) (lf 765702099425329172) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3441003)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 90067113590792198824411146) (lf 128654940913716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745221) (lf 9150611998930776129622) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071985919098699946) (lf 108858631045140) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7527046286980775231620) (lf 16644137080) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 136355146301546) (lf 16174686381) (lf 16174686381)) (node (lf 1695945) (lf 134703731245130) (lf 1695945) (lf 1695945)) (node (lf 8121147479) (lf 7453313356075991760928) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972877333) (lf 1035937874786959432) (lf 5972877333) (lf 5972877333)) (node (lf 8120639541) (lf 8855419039062914973748) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882121) (lf 6494019600652427411464) (lf 66526426882121) (lf 66526426882121)) (lf 3227927)) (node (node (lf 10805829783) (lf 7379508363183486566428) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 7896125307828606435400) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727093284) (lf 7969732107153134878732) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3342663))) (node (node (node (lf 4630585349) (lf 900805696441352220) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458404) (lf 117660227125306) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 8855491124144743727206) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143398363182) (lf 6272631657866327261206) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695879) (lf 900818890580885556) (lf 1695879) (lf 1695879)) (node (lf 6863008549520194945170) (lf 8412616112101741101100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 765686706262409224) (lf 6107619411) (lf 6107619411)) (node (lf 8121147497) (lf 828752498369429540) (lf 8121147497) (lf 8121147497))) (node (node (lf 5973155849) (lf 981901276328181844) (lf 5973155849) (lf 5973155849)) (node (lf 105015911276699) (lf 9150485880549023481910) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 7969885227341442498568) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 2885984291) (lf 9150422815860589019164) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 8486466154184659615816) (lf 55530505183301) (lf 55530505183301)) (node (lf 65428391780423) (lf 855766396733407252) (lf 65428391780423) (lf 65428391780423)) (lf 3539285))) (node (node (node (lf 1368199) (lf 1053928084040663068) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 119860458373196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 182524098199564) (lf 134700509380628) (lf 182524098199564) (lf 182524098199564)) (node (lf 1974385) (lf 7453376400973216923670) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 1080962875944468532) (lf 10805715081) (lf 10805715081)) (node (lf 34638441930775) (lf 7527091336166825705524) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 6493929528659879837704) (lf 48933972254741) (lf 48933972254741)) (node (lf 134156258083004) (lf 828759095439196208) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 8043618172539944263818) (lf 1117012563684425818) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12684992669) (lf 9150611981338590085174) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 909804095509004300) (lf 1810589) (lf 1810589)) (lf 3522861)) (node (node (lf 10773132750418740527108) (lf 9150539909450900865052) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125907840311429) (lf 9150639012831959007304) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 84668703784980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613))) (node (node (node (lf 1269899) (lf 14228217940) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1103483074781839396) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 6272631660065350516762) (lf 2007267) (lf 2007267))) (node (node (lf 3557007381) (lf 981886982677020730) (lf 3557007381) (lf 3557007381)) (node (lf 105015642841255) (lf 8412616116499787612212) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 6051252706886319079432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 909834883848290372) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853224602) (lf 109961632350236) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292319) (lf 8412670162993851039802) (lf 12819292319) (lf 12819292319)) (node (lf 6778806339) (lf 6789095450437302304780) (lf 6778806339) (lf 6778806339)) (lf 3391803)) (node (node (lf 10846928735012479320070) (lf 117659287601196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486189767) (lf 8486466160781729382484) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545429098570) (lf 792726996127137812) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 131952938975276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486430125394151096454) (lf 8855464092651374805076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245323) (lf 909828284765110292) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 42333143932933) (lf 15301959780) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819226791) (lf 128657491050586) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 1103489672254357546) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 738675008263716890) (lf 2023603) (lf 2023603))) (node (node (lf 5838921751) (lf 1080966174479351866) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 8855355988668131672116) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 7305631303900850290696) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 972886378143219782) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 128653330300956) (lf 2214846491) (lf 2214846491)) (node (lf 12819308705) (lf 9150548933142830039098) (lf 12819308705) (lf 12819308705)) (node (lf 15369789603) (lf 7969687071156861091852) (lf 15369789603) (lf 15369789603)) (lf 3244351))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 129205167038635) (lf 116560447045686) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098123517960) (lf 9150639020528540401750) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175177957) (lf 5903651740395191353366) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 954857688331354156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 8855247897879028072492) (lf 3959857203) (lf 3959857203)) (node (lf 1974477) (lf 5682227753418909384712) (lf 1974477) (lf 1974477)) (node (lf 2040055) (lf 882793494874718240) (lf 2040055) (lf 2040055))) (node (node (lf 5972877321) (lf 1117002668079775816) (lf 5972877321) (lf 5972877321)) (node (lf 136351858475188) (lf 7379535399074901999670) (lf 136351858475188) (lf 136351858475188)) (node (lf 8120901717) (lf 7305739390291907379208) (lf 8120901717) (lf 8120901717)) (lf 3162395)) (node (node (lf 1318945) (lf 6863008536317934354460) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 8855355999663247949896) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 765688909446594572) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375437))) (node (node (node (lf 13221568645) (lf 954848888546885643) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059301) (lf 136351925076026) (lf 103915460059301) (lf 103915460059301)) (node (lf 129206509478091) (lf 1103472077786349576) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192058063) (lf 6789167513528898502678) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 954862086377865268) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 9150503889449974857772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430150867) (lf 891787497707831304) (lf 14430150867) (lf 14430150867)) (node (lf 136905775325369) (lf 7969849215037097885734) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590831888008332066826) (lf 1080980468130512980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 846779546229620890) (lf 8855392018564662329398) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 120960977617098) (lf 675616911396077580) (lf 120960977617098) (lf 120960977617098)) (lf 3227943)) (node (node (lf 15235063971) (lf 8412616103305648078876) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 8486484168583169130568) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 82469680496660) (lf 131407143526567) (lf 131407143526567)) (lf 3440987))) (node (node (node (lf 79174032212100) (lf 11543863340) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 136353133035596) (lf 3288719399) (lf 3288719399)) (node (lf 15906480331) (lf 16442523668) (lf 15906480331) (lf 15906480331)) (node (lf 16175194289) (lf 972859989864153110) (lf 16175194289) (lf 16175194289))) (node (node (lf 1450129) (lf 954863182198259723) (lf 1450129) (lf 1450129)) (node (lf 93696104703966975552176150) (lf 8486322028001467220020) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307530437) (lf 7453160220494521352200) (lf 119311307530437) (lf 119311307530437)) (node (lf 1949886) (lf 855785091249979448) (lf 1949886) (lf 1949886))) (node (node (lf 18143888236557) (lf 1117018059967332363) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 7527172404258653405242) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1576312102422429726) (lf 5682272791614206427148) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3375413)) (node (node (lf 99517413499013) (lf 8855419025868775440412) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 8855401037858544992332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243913) (lf 828750296124751892) (lf 62129454243913) (lf 62129454243913)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3424627) (lf 548875) (lf 548875)) (node (lf 8486322024707295297670) (lf 109963242962996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 8855491114249139077204) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 891817184522125332) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 95118293082253) (lf 15704612970) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842879504) (lf 128658162139236) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1958095) (lf 1103483075587145776) (lf 1958095) (lf 1958095)) (node (lf 1108019663920054450) (lf 765696606027989018) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 963857191810515078) (lf 954873081225707592) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 8486457135990288580660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 720650714149552136) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 2080595991) (lf 6862963500321660567580) (lf 2080595991) (lf 2080595991)) (node (lf 12685025441) (lf 9150611983537613340730) (lf 12685025441) (lf 12685025441)) (node (lf 15772442819) (lf 7231844329804901122060) (lf 15772442819) (lf 15772442819)) (lf 3547567))) (node (node (node (lf 1597587) (lf 774704900767711243) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 126456051843126) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564270279) (lf 8855491117547673960538) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 6051252714582900473878) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 1053936877918584843) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 9150404810258172526636) (lf 12148170915) (lf 12148170915)) (node (lf 1646737) (lf 6493884492663606050824) (lf 1646737) (lf 1646737)) (node (lf 2023655) (lf 972865487422292000) (lf 2023655) (lf 2023655))) (node (node (lf 5972959253) (lf 1026932874555457612) (lf 5972959253) (lf 5972959253)) (node (lf 32439015923739) (lf 7822320307239519846454) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 828737105206640648) (lf 16711885015) (lf 16711885015)) (lf 3375389)) (node (node (lf 1319071) (lf 8486322014807327686684) (lf 1319071) (lf 1319071)) (node (lf 15235342531) (lf 8412670170690432434248) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 855760901994168332) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 1105927) (lf 981870486713761803) (lf 1105927) (lf 1105927)) (node (lf 130304007577765) (lf 119860189937736) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043708269824413548682) (lf 1103490769484300296) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 7969822184643240591382) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214731785) (lf 1026919677798285323) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424759972) (lf 8855401020266358947884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698602707) (lf 74773770174472) (lf 14698602707) (lf 14698602707)) (node (lf 136905573990584) (lf 972868785957175334) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 120407060603027) (lf 1026938369496236043) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 8855401025763917086774) (lf 12685107373) (lf 12685107373)) (node (lf 120410617757850) (lf 747674506507747340) (lf 120410617757850) (lf 120410617757850)) (lf 3162411)) (node (node (lf 12013887651) (lf 9150485866255372320796) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 8634103157169387765832) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 765696601867108372) (lf 131407143297191) (lf 131407143297191)) (lf 3162463))) (node (node (node (lf 109960827576454) (lf 12214255627) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 14832738501) (lf 1103469879971020826) (lf 14832738501) (lf 14832738501)) (node (lf 974931) (lf 7010483408616565243930) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 1026920777309929483) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 8412553066105004310580) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109380) (lf 8781325793804024987656) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195139) (lf 909828286778523704) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 1080992560946429963) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564859) (lf 8412616119798322495546) (lf 1564859) (lf 1564859)) (node (lf 14832836769) (lf 6493929530858903093260) (lf 14832836769) (lf 14832836769)) (lf 3506485)) (node (node (lf 810742502000967812) (lf 8855491083462813499420) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98530627489893313900199942) (lf 9150611993433217990732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 909815090625380372) (lf 66527500738633) (lf 66527500738633)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 119858847760436) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745223) (lf 8855419057754612645974) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071986469458690218) (lf 909835981346619412) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7526974222789667537028) (lf 16643981319) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 131956831289446) (lf 11879702701) (lf 11879702701)) (node (lf 13893214409) (lf 134703328591940) (lf 13893214409) (lf 13893214409)) (node (lf 2007221) (lf 765699904562872352) (lf 2007221) (lf 2007221))) (node (node (lf 2214780949) (lf 963880280748900424) (lf 2214780949) (lf 2214780949)) (node (lf 3825655861) (lf 8855401024664405458996) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 7231871349203642138632) (lf 48934106603593) (lf 48934106603593)) (lf 3326223)) (node (node (lf 6375596055) (lf 8855211860285916020764) (lf 6375596055) (lf 6375596055)) (node (lf 104466222547104) (lf 9150639005135377612858) (lf 104466222547104) (lf 104466222547104)) (node (lf 1603338648727339076) (lf 720652913172807692) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227975))) (node (node (node (lf 872488965) (lf 819740897712504843) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 109963645616186) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270217) (lf 8855491123045232099428) (lf 14564270217) (lf 14564270217)) (node (lf 62129856929895) (lf 7305631311597431685142) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695883) (lf 1116987274916986924) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 7822320301741961707564) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 693629111150739464) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 765702103586127908) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825475593) (lf 1080976070084001868) (lf 3825475593) (lf 3825475593)) (node (lf 105016045559979) (lf 8486403093894271664182) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762026697) (lf 7969876220142187741192) (lf 136903762026697) (lf 136903762026697)) (lf 3490077)) (node (node (lf 1319057) (lf 7379535384781250838556) (lf 1319057) (lf 1319057)) (node (lf 1613893) (lf 9150539933640156676168) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 765694402843820052) (lf 57731273252903) (lf 57731273252903)) (lf 3424597))) (node (node (node (lf 581639) (lf 1035913685262712860) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 131954818023496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634058124478159274122) (lf 1103466580496564236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 7305793441184017317910) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 1053941278180196404) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675520925860) (lf 8855491092258906521644) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14698569875) (lf 6051207670890045292552) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 882798992432857130) (lf 1941725) (lf 1941725))) (node (node (lf 120409073868947) (lf 1053962168901124186) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548445) (lf 9150566945342316298294) (lf 1548445) (lf 1548445)) (node (lf 14832853149) (lf 855760899175251980) (lf 14832853149) (lf 14832853149)) (lf 3440941)) (node (node (lf 55528357404707) (lf 8486457122796149047324) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571875973) (lf 8855473093253559795784) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 891797393312530452) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3514795))) (node (node (node (lf 352267) (lf 13422911560) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 119861129461846) (lf 7449600047) (lf 7449600047)) (node (lf 121509793800333) (lf 1103489671583268896) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 7969714100451206758426) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 1080963975456096310) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 7822320306140008218676) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 7305604282303086018568) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 7969885260326791331908) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186381) (lf 94568469331996) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 9150485882748046737466) (lf 12819325111) (lf 12819325111)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 109962706092076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 9150666036628746534988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028488) (lf 792723697592205332) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3457387)))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 131953475846196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 8634112172065223917654) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177963) (lf 972888576092618772) (lf 16175177963) (lf 16175177963))) (node (node (lf 253969) (lf 810742500255236140) (lf 253969) (lf 253969)) (node (lf 16174686353) (lf 136355548954736) (lf 16174686353) (lf 16174686353)) (node (lf 16174932169) (lf 134704670769240) (lf 16174932169) (lf 16174932169)) (node (lf 8121147447) (lf 7969822190140798730272) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780937) (lf 1053952271081603083) (lf 2214780937) (lf 2214780937)) (node (lf 12416639157) (lf 9150566944242804670516) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 7453250292487068925960) (lf 5973401673) (lf 5973401673)) (lf 3277079)) (node (node (lf 12819112095) (lf 8412526031313100505116) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 8043699260418551283784) (lf 5033730115) (lf 5033730115)) (node (lf 130307497681093) (lf 738667311682322444) (lf 130307497681093) (lf 130307497681093)) (lf 3457353))) (node (node (node (lf 1409392645) (lf 900805696709787676) (lf 1409392645) (lf 1409392645)) (node (lf 1351104630041640972) (lf 125356808634426) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99739700883462732043010058) (lf 9150666050922397696102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 6493992586751244533782) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433759) (lf 900818890849321012) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 8486403088396713525292) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 792708304429285384) (lf 5839151171) (lf 5839151171)) (node (lf 8121032793) (lf 855774096133701668) (lf 8121032793) (lf 8121032793))) (node (node (lf 10330573028833030750228) (lf 1026937269984591883) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 105015911211163) (lf 8855355989767643299894) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 891787499318853640) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 2886000675) (lf 7527172387765978988572) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 8634040106774604464200) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 882787994900283412) (lf 61029808136231) (lf 61029808136231)) (lf 3359063))) (node (node (node (lf 1630343) (lf 1080949679992307723) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 125358016593996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495237412451287052) (lf 134700912082964) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211049) (lf 7969885235038023893014) (lf 7584211049) (lf 7584211049))) (node (node (lf 11879456905) (lf 1116991672963498036) (lf 11879456905) (lf 11879456905)) (node (lf 31339772698647) (lf 7822239241346715402292) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531272257522516036) (lf 6789077433839769534472) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577847487) (lf 7453367408067613327408) (lf 16577847487) (lf 16577847487))) (node (node (lf 8043618171440365453450) (lf 1053967664244621323) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 8855473083357955145782) (lf 1564735) (lf 1564735)) (node (lf 14832804045) (lf 972854491231715340) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 10773348923200854310916) (lf 8043744272225569259548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182341) (lf 9150666034429723279432) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243941) (lf 84669374873620) (lf 62129454243941) (lf 62129454243941)) (lf 3457381))) (node (node (node (lf 1400971) (lf 14362402902) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 6493992588950267789338) (lf 2007251) (lf 2007251))) (node (node (lf 5704491029) (lf 1026922976333217803) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841239) (lf 8486403092794760036404) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511405016791359471638) (lf 6125039683181291503624) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 8781560013969997512772) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 116558702215196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819341497) (lf 8855392020763685584954) (lf 12819341497) (lf 12819341497)) (node (lf 7181492323) (lf 7010456379322219577356) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 10847144907794593103878) (lf 119858310889516) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 8855401042256591503444) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545429098538) (lf 828755793682972692) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3244399))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 9150611997831264501844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407546245291) (lf 972878680487821332) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 42334217805837) (lf 15436144742) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1103490771766001706) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 6272640667264605274138) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 1116994971498381370) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 9150503893848021368884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068102) (lf 7453205256490795139080) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195149)) (node (node (lf 2214846487) (lf 131951865233436) (lf 2214846487) (lf 2214846487)) (node (lf 12819243169) (lf 8855419042361449857082) (lf 12819243169) (lf 12819243169)) (node (lf 15772475619) (lf 693631315408535564) (lf 15772475619) (lf 15772475619)) (lf 3277119))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 117659958689846) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512069) (lf 9150666042126304673878) (lf 13490512069) (lf 13490512069)) (node (lf 16175177933) (lf 6051225692985136201750) (lf 16175177933) (lf 16175177933))) (node (node (lf 1187979) (lf 963864884028997643) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 1679505) (lf 5903588682303826657288) (lf 1679505) (lf 1679505)) (node (lf 16712130791) (lf 7453376406470775062560) (lf 16712130791) (lf 16712130791))) (node (node (lf 5973155863) (lf 963882476215304203) (lf 5973155863) (lf 5973155863)) (node (lf 1531963) (lf 8855274924974350483510) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 7453313342881852227592) (lf 8120901705) (lf 8120901705)) (lf 3195163)) (node (node (lf 1297054836638056464) (lf 7379517370382741323804) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 7969786150348663422988) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 954848892238331932) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 112163608428616) (lf 130303739125925) (lf 130303739125925)) (node (lf 129206375243971) (lf 1103475376321282056) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194319) (lf 765694407004733462) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957193) (lf 963869282075574283) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112755220) (lf 8634031084182186917932) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14698586323) (lf 909801896485748744) (lf 14698586323) (lf 14698586323)) (node (lf 136905708437720) (lf 855775195645329446) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 85232590957989897410068490) (lf 1117009263874179079) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 9150539923744552026166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120960977617050) (lf 693631310173995020) (lf 120960977617050) (lf 120960977617050)) (lf 3260711)) (node (node (lf 11476983971) (lf 8486403079600620503068) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 8855419050058031251528) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 82470351585300) (lf 127008828350631) (lf 127008828350631)) (lf 3473755))) (node (node (node (lf 900799099506311300) (lf 12080021515) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 117661971955796) (lf 4228259887) (lf 4228259887)) (node (lf 13758980237) (lf 1103483073842315286) (lf 13758980237) (lf 13758980237)) (node (lf 16175177905) (lf 6125039693076896153626) (lf 16175177905) (lf 16175177905))) (node (node (lf 1204243) (lf 954863185889493046) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 8855256909476329340980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510599237829) (lf 7969669054559328321544) (lf 121510599237829) (lf 121510599237829)) (node (lf 991345) (lf 882806689014251576) (lf 991345) (lf 991345))) (node (node (lf 15944730714125) (lf 1117018061242564708) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 7822320309438543102010) (lf 12819325111) (lf 12819325111)) (node (lf 1576312102153994270) (lf 5903633720499123699724) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3391797)) (node (node (lf 125906229502117) (lf 8486529180390187106332) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9150548943038434689100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755017) (lf 855771894291628052) (lf 66527500755017) (lf 66527500755017)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 112162266251316) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 9150666041026793046100) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 104460584468500) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 95118293049477) (lf 16107233392) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 131956697071716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 134702523285560) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 882790196339834906) (lf 2040053) (lf 2040053))) (node (node (lf 963870385950048390) (lf 954873077803057163) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 8855392017465150701620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270018969750) (lf 6272631650169745866760) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3244303)) (node (node (lf 4228112411) (lf 7379472334386467536924) (lf 4228112411) (lf 4228112411)) (node (lf 12416589985) (lf 8855473085556978401338) (lf 12416589985) (lf 12416589985)) (node (lf 1876069) (lf 7305631306099873546252) (lf 1876069) (lf 1876069)) (lf 3195205))) (node (node (node (lf 1597603) (lf 774704907143184412) (lf 1597603) (lf 1597603)) (node (lf 8633913991695749628042) (lf 128655075131446) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13490512009) (lf 9150666044325327929434) (lf 13490512009) (lf 13490512009)) (node (lf 15906480301) (lf 6493974572352735019030) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695889) (lf 1080958476085461003) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 7379535393577343860780) (lf 12148170899) (lf 12148170899)) (node (lf 16174882961) (lf 7453115184498247565320) (lf 16174882961) (lf 16174882961)) (node (lf 2023639) (lf 87967910314016) (lf 2023639) (lf 2023639))) (node (node (lf 3825377289) (lf 1053954470104891403) (lf 3825377289) (lf 3825377289)) (node (lf 1414164371814629418) (lf 7896107283534492270646) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136903762043081) (lf 8781478916191355863048) (lf 136903762043081) (lf 136903762043081)) (lf 3391773)) (node (node (lf 10805813393) (lf 8633895967397272535068) (lf 10805813393) (lf 10805813393)) (node (lf 14161633475) (lf 8486457146985404858440) (lf 14161633475) (lf 14161633475)) (node (lf 65428391796839) (lf 693636807732150292) (lf 65428391796839) (lf 65428391796839)) (lf 3539277))) (node (node (node (lf 73735) (lf 981870490002604060) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 125357748158536) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634004080183119200394) (lf 1103500665089097736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 828744801788035094) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288473609) (lf 1026919680415924276) (lf 3288473609) (lf 3288473609)) (node (lf 1098981675520925874) (lf 9150548925446248644652) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430134467) (lf 1071931485487005704) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 7969786166841337839658) (lf 2007277) (lf 2007277))) (node (node (lf 120409073885339) (lf 1035945571099918422) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107357) (lf 9150548930943806783542) (lf 12685107357) (lf 12685107357)) (node (lf 1810651) (lf 765688905285664780) (lf 1810651) (lf 1810651)) (lf 3195179)) (node (node (lf 15235113123) (lf 8855355975473992138780) (lf 15235113123) (lf 15235113123)) (node (lf 125907840344261) (lf 8855464086054305038408) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 828746997589819412) (lf 135805189808295) (lf 135805189808295)) (lf 3277151))) (node (node (node (lf 109960827576452) (lf 12214951990) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 128657088397396) (lf 7449468971) (lf 7449468971)) (node (lf 15906480325) (lf 134700510019610) (lf 15906480325) (lf 15906480325)) (node (lf 974899) (lf 7231844337501482516506) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1026920779927552054) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 8855274923874838855732) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364932) (lf 5903651732698609958920) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 972878681561825336) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305635340) (lf 1080992562758418538) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564855) (lf 8486403096093294919738) (lf 1564855) (lf 1564855)) (node (lf 1810593) (lf 6789077436038792790028) (lf 1810593) (lf 1810593)) (lf 3522869)) (node (node (lf 1026919682631049378) (lf 98967589650476) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 98531217785703672605851654) (lf 8855473095452583051340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 972865486348091412) (lf 66528037642313) (lf 66528037642313)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 58827831894059) (lf 125356405981236) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166964745) (lf 9150566962934502342742) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 972886377069330452) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046280383705464964) (lf 16644104312) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 136354877866086) (lf 16174686383) (lf 16174686383)) (node (lf 1695949) (lf 1103500669249847366) (lf 1695949) (lf 1695949)) (node (lf 2023543) (lf 792721502327144480) (lf 2023543) (lf 2023543))) (node (node (lf 1543675913) (lf 981894679258415176) (lf 1543675913) (lf 1543675913)) (node (lf 66524279136309) (lf 9150548929844295155764) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 7305658325498614562824) (lf 66526426882133) (lf 66526426882133)) (lf 3227925)) (node (node (lf 6375858207) (lf 9150359765465805717532) (lf 6375858207) (lf 6375858207)) (node (lf 104465954111648) (lf 9150666026733141884986) (lf 104465954111648) (lf 104465954111648)) (node (lf 1603338648727339044) (lf 6272631652368769122316) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3260743))) (node (node (node (lf 1409359877) (lf 819740903416971292) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 112162668904506) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9150639028225121796196) (lf 1663051) (lf 1663051)) (node (lf 13503521126143666995246) (lf 7969714098252183502870) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1302663) (lf 819754097556504628) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 7896107278036934131756) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 720650709317615624) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 7969786163542802956324) (lf 16577650871) (lf 16577650871))) (node (node (lf 5972959241) (lf 1117004865827602443) (lf 5972959241) (lf 5972959241)) (node (lf 103916399583387) (lf 8633977046484216512566) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 882780300735184904) (lf 16711885001) (lf 16711885001)) (lf 3522845)) (node (node (lf 1335331) (lf 8412553052910864777244) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 8043744296414825070664) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365607) (lf 792716001010696212) (lf 61029808365607) (lf 61029808365607)) (lf 3473749))) (node (node (node (lf 1122439) (lf 1035913685531148316) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 134699570495500) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 7453367393773962166294) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 1080962874132037639) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 9150638997438796218412) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 6124994647185017716744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1941693) (lf 909820590197129258) (lf 1941693) (lf 1941693))) (node (node (lf 6862900449933387776138) (lf 1080983764853276683) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685058221) (lf 8486529194683838267446) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 882782497342128140) (lf 1810645) (lf 1810645)) (lf 3457325)) (node (node (lf 55528894341157) (lf 8634031075386093895708) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 9150620998433449492552) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 909811792090447892) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375461))) (node (node (node (lf 614411) (lf 13690830859) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (node (lf 130305886822541) (lf 134700912672800) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 720660609754202138) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 1116992772475125814) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 7896107282434980642868) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106488855) (lf 7453178234893030866952) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 891820485338775620) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682637) (lf 98966515908636) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 8855355991966666555450) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483)) (lf 3522871)) (node (node (lf 1026919682631049348) (lf 112161729380396) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 127007083520195) (lf 8043744303011894837332) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 828752495148040212) (lf 1925227) (lf 1925227)) (lf 3506539)))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 136351522422836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259970569) (lf 8855473100950141190230) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726117) (lf 111057654333460) (lf 15906726117) (lf 15906726117))) (node (node (lf 647185) (lf 819749699509993516) (lf 647185) (lf 647185)) (node (lf 1080961229026328720) (lf 6715425585324827770924) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1974479) (lf 16442523742) (lf 1974479) (lf 1974479)) (node (lf 7986798679) (lf 828750299346173984) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475607) (lf 1053952273296474184) (lf 3825475607) (lf 3825475607)) (node (lf 136901614297269) (lf 8486529193584326639668) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901719) (lf 765686709752250376) (lf 8120901719) (lf 8120901719)) (lf 3326231)) (node (node (lf 10671579287) (lf 8486313007608072929308) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8412634141893413404744) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 6789167508031340363788) (lf 125909316706469) (lf 125909316706469)) (lf 3244363))) (node (node (node (lf 2483134469) (lf 918820090991050763) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 126456320278586) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385855918090) (lf 9150666053121420951658) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090855) (lf 7969741119849947774998) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695903) (lf 918833289358835764) (lf 1695903) (lf 1695903)) (node (lf 1387139475112869924) (lf 8633977040986658373676) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5839151123) (lf 828737101985120264) (lf 5839151123) (lf 5839151123)) (node (lf 8121032761) (lf 882795693897973796) (lf 8121032761) (lf 8121032761))) (node (node (lf 1269787) (lf 1035944471588290644) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 9150503894947532996662) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224209946) (lf 891787499989942280) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195173)) (node (node (lf 11208532131) (lf 7822320292945868685340) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 8855401035659521736776) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 891795194289242132) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408215))) (node (node (node (lf 1122313) (lf 1080949681804935196) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 126457528238156) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 182524098150412) (lf 134701180551188) (lf 182524098150412) (lf 182524098150412)) (node (lf 62129856913457) (lf 891795196571336726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187977) (lf 837769595577647158) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 7896026217641687826484) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 7010438362724686807048) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2015470) (lf 882802290967740464) (lf 2015470) (lf 2015470))) (node (node (lf 8043618172539877081226) (lf 1053967666459263076) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 9150620988537844842550) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832803997) (lf 76972122341388) (lf 14832803997) (lf 14832803997)) (lf 3211569)) (node (node (lf 99517413499043) (lf 8634040082585348653084) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167502018) (lf 8855392030659290234956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500755045) (lf 747685501624123412) (lf 66527500755045) (lf 66527500755045)) (lf 3506533))) (node (node (node (lf 1663115) (lf 14362435670) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 6789140494130157486106) (lf 2007219) (lf 2007219))) (node (node (lf 5704687637) (lf 1053944574500093963) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 8855337974269622157364) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 6493974564656153624584) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 972885278631592004) (lf 3227913) (lf 3227913))) (node (node (lf 990895282651873420) (lf 119857237147676) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819341489) (lf 9150539925943575281722) (lf 12819341489) (lf 12819341489)) (node (lf 15504023779) (lf 7231817308207136849932) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 10847144912193109417990) (lf 125355869110316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 9150548947436481200212) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545428901930) (lf 855785088431357972) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3260783))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 100067638165556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486466157489772093574) (lf 8855473099850629562452) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307900137643) (lf 101161378447380) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 80999653353768227677749252) (lf 15435874315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (node (lf 1695947) (lf 1103500667370799146) (lf 1695947) (lf 1695947)) (node (lf 1859763) (lf 6789167515727921758234) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 918844284475113544) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 7896161325630509187124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 972895731106496662) (lf 7969714090555602108424) (lf 972895731106496662) (lf 972895731106496662)) (lf 3293453)) (node (node (lf 4228128799) (lf 136349911810076) (lf 4228128799) (lf 4228128799)) (node (lf 12685090993) (lf 9150566947541339553850) (lf 12685090993) (lf 12685090993)) (node (lf 15504007363) (lf 6272613637970259607564) (lf 15504007363) (lf 15504007363)) (lf 3309887))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 8633859947400709554314) (lf 119858981978166) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 8855464095949909688410) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177901) (lf 6272586621870053474326) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 963864887586111532) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 7379517379178834346028) (lf 12282405043) (lf 12282405043)) (node (lf 16174915729) (lf 6051162634893771505672) (lf 16174915729) (lf 16174915729)) (node (lf 16712130775) (lf 891800694129475616) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214764553) (lf 981896878281670732) (lf 2214764553) (lf 2214764553)) (node (lf 34638576115739) (lf 9150422830154240180278) (lf 34638576115739) (lf 34638576115739)) (node (lf 14564384981) (lf 7969822176946659196936) (lf 14564384981) (lf 14564384981)) (lf 3277083)) (node (node (lf 10805829789) (lf 7822239228152575868956) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 7896161336625625464904) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 792710507210866700) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440973))) (node (node (node (lf 13221601413) (lf 963856087935844363) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125901) (lf 116561655005256) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314784459) (lf 1103483072902791176) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194287) (lf 7231952421693516349462) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731789) (lf 963869285632622644) (lf 2214731789) (lf 2214731789)) (node (lf 101716973740197) (lf 8855392013067104190508) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916739) (lf 972852292208459784) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 7305793449980110340134) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 102815008792731) (lf 981902372551442443) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548475) (lf 8043744286519220420662) (lf 1548475) (lf 1548475)) (node (lf 120960977551514) (lf 720652908340871180) (lf 120960977551514) (lf 120960977551514)) (lf 3309863)) (node (node (lf 12013854883) (lf 8633977032190565351452) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 9150566955237920948296) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 738675003700232212) (lf 135805726941383) (lf 135805726941383)) (lf 3490139))) (node (node (node (lf 900799099506311300) (lf 12080734260) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 1103489670912180246) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124990128) (lf 6272613645666841002010) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1543675923) (lf 963870385144250422) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 9150404814656219037748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 675614717204676616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162371) (lf 8781532985775163473976) (lf 3162371) (lf 3162371))) (node (node (lf 18143888187405) (lf 1080990363735162982) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 7896107285733515526202) (lf 12819325103) (lf 12819325103)) (node (lf 12913148743045081579550) (lf 6051207673089068548108) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3424565)) (node (node (lf 125905692565637) (lf 8855464061865049227292) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 8486529206778466173004) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66528037642341) (lf 882793492458504212) (lf 66528037642341) (lf 66528037642341)) (lf 3178857)))) (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (node (lf 25841543503907) (lf 116560312827956) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729259987013) (lf 8412697199984778100822) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 909834881834975252) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 16107044875) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 136354743648356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 1103490773510832196) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 7453223284083444187168) (lf 2007269) (lf 2007269))) (node (node (lf 963870386419851398) (lf 954873081494143048) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 9150539922645040398388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 6493992579054663139336) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260687)) (node (node (lf 6375596059) (lf 7895981168451274506268) (lf 6375596059) (lf 6375596059)) (node (lf 104466222612656) (lf 9150620990736868098106) (lf 104466222612656) (lf 104466222612656)) (node (lf 55531981545509) (lf 7453205258689818394636) (lf 55531981545509) (lf 55531981545509)) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 810733703893778460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 131953610063926) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 8855473108646722584676) (lf 14564270277) (lf 14564270277)) (node (lf 8855504637150434525356) (lf 6789122477532624715798) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302667) (lf 1116987273641295879) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 8855274919476792344620) (lf 12550856883) (lf 12550856883)) (node (lf 1974417) (lf 630578721601978376) (lf 1974417) (lf 1974417)) (node (lf 2023607) (lf 7453250307880231714852) (lf 2023607) (lf 2023607))) (node (node (lf 5972860937) (lf 1053954472319729740) (lf 5972860937) (lf 5972860937)) (node (lf 1414164371814629402) (lf 8043681236124437119030) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14564368585) (lf 7305793433487435923464) (lf 14564368585) (lf 14564368585)) (lf 3440925)) (node (node (lf 10805813393) (lf 8855256896282189807644) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 8634031099575349706824) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 720658405899026452) (lf 61029942616135) (lf 61029942616135)) (lf 3375445))) (node (node (node (lf 188423) (lf 1026906483658555403) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 126457259802696) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226456714) (lf 134699302060040) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943823) (lf 7969849206241004863510) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288604689) (lf 1035926879402246196) (lf 3288604689) (lf 3288604689)) (node (lf 1098979476296319140) (lf 8855464070661142249516) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430134419) (lf 5682272789415183171592) (lf 14430134419) (lf 14430134419)) (node (lf 2007261) (lf 792726999885283370) (lf 2007261) (lf 2007261))) (node (node (lf 102815008776339) (lf 1026940568519524363) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548469) (lf 8486484158687564480566) (lf 1548469) (lf 1548469)) (node (lf 14832853205) (lf 792710503452540940) (lf 14832853205) (lf 14832853205)) (lf 3309867)) (node (node (lf 1351717) (lf 9150503880653881835548) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 9150611991234194735176) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 855768595756695572) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3318163))) (node (node (node (lf 106507) (lf 12483387450) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 131955623329876) (lf 4228243495) (lf 4228243495)) (node (lf 13758931085) (lf 1103472079396962336) (lf 13758931085) (lf 13758931085)) (node (lf 811091) (lf 7305631313796454940698) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 1053942377691824182) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091751) (lf 9150422829054728552500) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098999269854716100) (lf 6051225685288554807304) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3252619) (lf 882809987549134910) (lf 3252619) (lf 3252619))) (node (node (lf 1279038238836817932) (lf 1117021358502264843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564847) (lf 8633977048683239768122) (lf 1564847) (lf 1564847)) (node (lf 1777825) (lf 675616916899020812) (lf 1777825) (lf 1777825)) (lf 3359031)) (node (node (lf 1026915284114751620) (lf 100067101294636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 9150621000632472748108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 87967909806100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 58827831861283) (lf 126455917625396) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259986953) (lf 8855464093750886432854) (lf 57729259986953) (lf 57729259986953)) (node (lf 1062978719843958954) (lf 108857959956500) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046286980976582794) (lf 16643981323) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 131957099724906) (lf 11879686289) (lf 11879686289)) (node (lf 16174932173) (lf 134703462809670) (lf 16174932173) (lf 16174932173)) (node (lf 8121147495) (lf 7305739403486046912544) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825393685) (lf 1026930672914726923) (lf 3825393685) (lf 3825393685)) (node (lf 8120639543) (lf 8412697181293080428596) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 747672311913824264) (lf 5973401685) (lf 5973401685)) (lf 3211543)) (node (node (lf 10805829787) (lf 6715425576528734748700) (lf 10805829787) (lf 10805829787)) (node (lf 103366442483872) (lf 7822338331533634011208) (lf 103366442483872) (lf 103366442483872)) (node (lf 1603336999258325028) (lf 7453223273088327909388) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3293511))) (node (node (node (lf 2483101701) (lf 837755301926486044) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 116560715481146) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081294923) (lf 9150666049822886068324) (lf 50033081294923) (lf 50033081294923)) (node (lf 110620845065368920025317422) (lf 720658410730946582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433735) (lf 837768496066019380) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 8043681230626878980140) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 747672307484491784) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 792723701350400036) (lf 2039929) (lf 2039929))) (node (node (lf 5973155873) (lf 1117004867103031372) (lf 5973155873) (lf 5973155873)) (node (lf 105015911276715) (lf 8855337975369133785142) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117012018962530504) (lf 7453376393276635529224) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3178785)) (node (node (lf 2617548835) (lf 8855274910680699322396) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 8412679177889687191624) (lf 46734412161093) (lf 46734412161093)) (node (lf 56631493189671) (lf 828744798566531092) (lf 56631493189671) (lf 56631493189671)) (lf 3490133))) (node (node (node (lf 1237127) (lf 1053928081825431563) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 116561923440716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 182524098199620) (lf 134700240912404) (lf 182524098199620) (lf 182524098199620)) (node (lf 8855513644349823500462) (lf 882787997316579350) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187981) (lf 1080962874132037643) (lf 1187981) (lf 1187981)) (node (lf 34638441930791) (lf 7379517383576880857140) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 6272568599774962565128) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 972870984980430890) (lf 1810621) (lf 1810621))) (node (node (lf 8043492070650799079562) (lf 1080983766665396314) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685058205) (lf 8855464076158700388406) (lf 12685058205) (lf 12685058205)) (node (lf 1810637) (lf 891789696731086860) (lf 1810637) (lf 1810637)) (lf 3506477)) (node (node (lf 55528357404677) (lf 8855392004271011168284) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111747289221) (lf 8855491107652069310536) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 972862187813158932) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391845))) (node (node (node (lf 1155211) (lf 13691347020) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 1103475378200330276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023669) (lf 6125057707475405668378) (lf 2023669) (lf 2023669))) (node (node (lf 945853788618670227) (lf 918836587893719098) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 135802102669463) (lf 8043681235024925491252) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641372183) (lf 693629115714191368) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 8781541999571487998020) (lf 3547567) (lf 3547567))) (node (node (lf 846764701413228684) (lf 100066027552796) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292335) (lf 9150503897146556252218) (lf 12819292335) (lf 12819292335)) (node (lf 7181475939) (lf 6493947545257412608012) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 8412679184486756958292) (lf 118211393167559) (lf 118211393167559)) (node (lf 61030076604459) (lf 909817289648668692) (lf 61030076604459) (lf 61030076604459)) (lf 3539307)))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745161) (lf 9150621006130030886998) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726093) (lf 118754235842580) (lf 15906726093) (lf 15906726093))) (node (node (lf 647199) (lf 918828887084204043) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 7379508371979579588652) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 630578715964833800) (lf 1679561) (lf 1679561)) (node (lf 7986798647) (lf 855771897110446112) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959255) (lf 1080973871060746312) (lf 5972959255) (lf 5972959255)) (node (lf 16711622839) (lf 9150639001836842729524) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 765686710423339016) (lf 66526426865737) (lf 66526426865737)) (lf 3408153)) (node (node (lf 12819095707) (lf 8855247889082935050268) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 8486421118188385828936) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 7453250294686092181516) (lf 130307497435301) (lf 130307497435301)) (lf 3260747))) (node (node (node (lf 9463472261) (lf 918820095219302428) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 128655343566906) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 134699301371912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 747680008495218710) (lf 16175194347) (lf 16175194347))) (node (node (lf 1695919) (lf 954862086109429812) (lf 1695919) (lf 1695919)) (node (lf 1387139475112869908) (lf 8855337969871575646252) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 6107586627) (lf 855758700151996424) (lf 6107586627) (lf 6107586627)) (node (lf 66527500640313) (lf 7969822193439333613606) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738724379) (lf 1053958868151468043) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221082) (lf 7896161326730020814902) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558295504352788506) (lf 909801897828368392) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 11476967587) (lf 7896107269240841109532) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150469) (lf 9150548940839411433544) (lf 55530505150469) (lf 55530505150469)) (node (lf 108203214782563847118798886) (lf 909809593067159572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067))) (node (node (node (lf 4899086345) (lf 1116978478823964700) (lf 4899086345) (lf 4899086345)) (node (lf 1433647) (lf 128656551526476) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 134702522892308) (lf 13758980293) (lf 13758980293)) (node (lf 7584161841) (lf 7969903249436533407766) (lf 7584161841) (lf 7584161841))) (node (node (lf 11879587985) (lf 900819990092513334) (lf 11879587985) (lf 11879587985)) (node (lf 93694038668630720082395158) (lf 8043600170231632674868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531270608053633044) (lf 7231799291609604079624) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16510730430) (lf 909823888060923952) (lf 16510730430) (lf 16510730430))) (node (node (lf 1286173) (lf 1080989262411497483) (lf 1286173) (lf 1286173)) (node (lf 1432179320012783646) (lf 8855491097756464660534) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 14832738461) (lf 76972793430028) (lf 14832738461) (lf 14832738461)) (lf 3244337)) (node (node (lf 125905692565667) (lf 8855401011470265925660) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 9150539935839179931724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498697) (lf 765699900402040852) (lf 57731273498697) (lf 57731273498697)) (lf 3539301))) (node (node (node (lf 1155085) (lf 14630871130) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 1103500666968145956) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7010501423015074758682) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 1053944576715079738) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 9150485879449511854132) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 6789122469836043321352) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293449) (lf 107759119614020) (lf 3293449) (lf 3293449))) (node (node (lf 990895282853224588) (lf 125354795368476) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819341473) (lf 8412679170193105797178) (lf 12819341473) (lf 12819341473)) (node (lf 15772459235) (lf 7305604284502109274124) (lf 15772459235) (lf 15772459235)) (lf 3506491)) (node (node (lf 88859811120685952352403462) (lf 126455380754476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 8855419056655101018196) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630361895557480490) (lf 882806686598234132) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p28882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2522d1c68f0b450b3e34982ce85a31a4c168420380b2080a226c07d0899114603e845084170164105420780b2081a102c0590409082602c8208845b01ec116422580f60892113c07b044d08a603d82289e3f01ec78f422b80f608aa274c69109d1100e02d84028213015c084410f80ae043a088c057022101ae02a806a812701dc049409180ee024204bc077012d043602b810c8217015c08545a18d1e16822d4c68f0b51169634785a48b4f1a3c2d344ef8d2213ba275c69109d5139e34884e689db1a44276406780aa019a166c69305990b4e34982d285971a4c16546c98d1a1b22786c0791e19055e03c815682ab01e40aa415b80f2056a202c05b0809101e02d84068803016c200500d8d4a1b1279fc6931e7d3cf61d38f3c9e0f0164783424f849e1b62805c2871f81050603880e902c20502804c61f0db1401e3b48755900a1d52802c35104a9400e31486d8a003015c0cc810882ef0d4c0bb4deb9bd6058c0b08d589bd7363c0b28dea9f230994067828a9f13015c0cc8f888813016c20447878c7e1b8a3c1c0e109611d1e3e787868e8709bc02887428e531ca43a34743831a0ca47c883630e86204c3c14fff8d021b823d0c7890f411c8e41087229ffb01640cc82f302113fee0cc80c08e9b1d3410e4f2180f63c827fcc0550082019a7e6c7ff0f9a158a051c56301463f343e6470f8e1e028a7ccc03f00aa3e627fbc0411e713fd60208f4a9fe700fc7a54ff181c63fbe24480c080c7007c00c80629f13042400b8f8880db010c0364fed89e215927f5c43914951e3e3c786f89fd31c943c84fdd873a3f723c2c78501453f9e1348f909fcb038c7f1c07b04ea0302227c07d089d1c2602680a30e12208437c8061000607d2229c07d08a53f8602c827701813f7e2788faa9fb7033424085b31fb51c4e38980a29fbb17dc21f4fdb882e1bbe02686ee9fb31c2405141f583ea07ea404c825101219d23c9c18106c11e163c981fc8e171ffc3c246eb8022028c38586ea9f4301ec7d04fd7837e09623ccc7890f311ca63e787289fab3dfc7e14fd3837e07aa7cec32901463e740a04fd180f203940ad4219865208627c6c0591f191de641287788e9f0d6c7db47078e9e1f3c3834fa980ee03541248fa893ab03e407e89d49f9f09dc1014fcd8ffe1c3a7c6c2771f193f2e29583228f8320943e047118e22028a3d8c8250f613f2615182be9f8f0a8c1974fc583620e4a7e1c2a305793f0624580c09f7f04fc7db4f9380ae06847c94fb785463eda3a6c0a30e161d323a5c8210e953ef640987428dfb204c37e4fab809e028c7d581049f6f0af47bd832e8eef209c3bb470590461c127b4c6751ed21f527d4c04501213e96411874c8f273ea43a1473f83620e5a378c0511f6d1ba639f87470dd21bc437c87971f491c3638680a28ddf028c384870d0dd21bbc37c87931f4b3e940304fbb90261e4a7dcc7470f9e1e5a7dbc1bb03f53ed61ce84f707e53ece54b821314813e9e7d380a29f63021c145870510461d727d7c07d1f5b121c060471990261c627d5c7191f53204c3864fa78e220a3c3b0c6f10ec13e9600283ec8e4f1ffc3934f979f2e1cfa7d1c8210e7d1c9641187249f4306fc116478f90421e3a7cfc0a31f3b1c94385c8230e153e6e39387ff0f3d056603c81589f330344031471b8e361ffc3a24f9790421be27b4c827100d3c467888f690fe13e5637887468fdf20943f74f9385e204220fac74701461bc438841ed83da00640fa415d80f205727c8c1bb03f10576076815c9f1f01641418f8d837a080a034c05500d13e2e00d802d03d5019602180649f1303640314f878a4a27ca7c2c07902b91dd632086de8def1bdc3ba4f7b9ef61dda7c1c1c703921a2a7c0c13f02d53dfe40b8765904a1d927bec693054e0b323b7c8270edd3dee41387629ef312dc26e4f7782060b82405c80b0ce91efe39787b390321eca395c7bf104e1caa7bac6a30dbd1c8635186c78d1a1b1a37ac6f50e413dce35186c49ee31f1c3e9877e9edf1ebc7b6c8270f7d1b1634686c49ed715640bd4f699032202a7b3c7af0f77209c3dd4f65867e0d0415a82269ec70afc7b0c72f0ecf20643b34f5f85360a540604f5d8cf23c927adc3530db13d6613f82249eaf09f41134f558cfe19e429886c49ea7144c7a8c4b509b53d3e00b802b07bd090e0df824304493d361b5833e9e97015406d80628a1b0e9c2864bf380fa12341d3845297cf2f9c5f7cbf30bb6179c5f74bf397e617745f64be797d62fa42f08be6851b0a3439f88210eb53d261a583429e8f0d4436c4f4580b6100c35884009e871e547a0c7ff0e353cfe1a482a9059507060e081c30d153cf602d848d08013cee33f86850a113ce606c8f3780aa018a3e5c8210f951b2e29a86ca9e6b1a3435186c88a1b01f4246844a8a0f143434085069e6715b436c4f2d80fa0e847964f318912016c212839f08053cbe02a8489085a100a032c05501ba10c40324f2d88be121c2254f2b891210b42004f2983d207840174f278abe0d6436c4f2586a63c8e2af86d89e430a041144f1f838a089278ec4390bf91f5e41287d69e3719ec78cc62d1e2f155c36c4f15887214fa789c0f502f13c462bb86749e1f126425580c09e1b03d40ab4f0b8d0a1a042ea85cf050a080a784c4c7099200ba783c1c504fa082a782c3e90841) (q (ReplayFast.packedGroup 6 0x21b26c4d1291bca05946c44dcf9b9e39aa734c07700f239a46bc81671b991bde37b881ea2631a4c85c512f862a219a896c6a70d9144ae36b83969b9f373c0b38d7aa25305840b18d529b2305946c8512784fa0714102512184ee448252bca6914ae0ee4523512583960734345512380e609843885121837a081288fd0d106b2024a373c051036e1b9a88ec5bb07e1446e22684530aa2437a88cc07508fa1f4a88bc26f032a1c3288ac0d5047e0252889c19b0181444679685690a89443e2488406a21b09d4113829d0c361842885c275047a44260df8224a20f17ac2f38bd2a20b17842f285dd1799440e2bb8596a047012481151019ab6048c6a150ff8c32187c22550fd8d4e14ac36242e589221b7216fc2df0cda0b9287dc07b04fe0302073c0e701d6351287cc47121a143de0798f84a1eb012401750f38b0e1acc34550f184c206e4118821aa1df120c2d783eca1af123486b50ed86763d62875c5270a520f7a874c24d01aa0252873c55f011e05fa75fca1b143a179c50a4e3d9d7e0b6471e50e58aea1652871c5550db1438635486c6a1bf132c2a250dd8f7e05ba86dc5312191436630d86d8a1af0e9c20150d58c561b62869c5930fb21fc21f3c58303be168a1eec3dd00360f9a868c0d70129433e1d083dea19b1db415e50cb8d0e169a864c54f098a13a2863c2a9068543163d887d70b2619bc26d50c3898a13b2860c1e505a142fe1e784eea17b1a142d185a100920e8c1ef50bb898613a285cc34f0db142de1a782cca16b1fb43a850b387aa169a858cf7b1f9142be3d9877aa15b15fc30850ab83620e42854c551088e150a853c583005d429603880750e6212dc3e187b309b9428e2c18581005d42862628542a13f0d2c36c509d8c8e191425780c0835f191c06041a9835e06a4060509b850e195a84cc0ff02dd1d663ac823aa12f0a641c950958446184a849c2a306614246140908f837e089a846c07500e64222845c36b0dc142262bb85fea10f189c7a34731896e14fa0b4c07100ea01bc0b484590f521cc2842c0510f2e3eec7ca870d001207ea841c07508fe1f4a840c2b920ff005c0f5507d808e024a83dc39d082e1e3e1f6878f00c13d0e02784f710023d0c082507982ce021a83bc6930d1e07c283ac039019a107403050738b0a1842838c55902fd363e8388d05018a363a838c0cb018e32b2837c27b0cc6122c32b506d8996150a835c19d01da0552834c62d08ed419e35686dea0cb03cc1548154a0c706740845061899615342a1501f8c3a407a82fc15502b203d42a1505d853a02fc258505b8df2018282cc43300d5415627f842b021a415480a45c78b82171c345435f8e160d7a82bc6af0db9415617682f707570eac1d4868a9f3b01cc1358f9c8e9b01cc13583290e993e5e7cb81faa0a709ec371500fa01e0cb2828c3a507bd413e1c586d8a09b1224201504b8eaa08e2824c6450db9411e13d86dea08b0a9c165504380460422820c39f09fe405281fc3870db140f635686e0a077187c30b50398c9e1b7281bc0171e6d40d62bf85a0a067186c818c63f0c293fee02b8ffaa05f10b4033502d8cca1b62815c539028940a61b480c0a04f13c4085500b8342015c8055025821600ac2005023874a0f8a810c2d503f9407e2bf8616a03b186c30b501b8e1e40663e685648e0f033c0b3803b0e0d405e151832c8e0f08cc383501589121002809c39f07bd1e3601683e08be31a3436c428d84c616c432e828d03f50f060fd87410e921e343cc87eb07820fbc28a85f0a02313dc082500f8f0219d27f8c55b0db13f7637e80609fb71bcc3b14fd98c4209527dcc28704af1244060425384ae1b5412941c383d6070c30b4fb5885a3fe27aec3cd0c523d742d04fb181ae11bc04a482781ae0242412c62104b11c1e043870704350e961d283a30d1511d6022825108ea0252127c251049d208e35686dc90431dbc3b148198aba20461a9817a807b098c064803d046e2042186c0411e6d0c1618286830619204e7dc83ec902301bc7d841f580a207d23c2c0510f09203e1318fda8dd3014c374421980e60862405c2650521201603a8fdc900712142b3480188fa3ed23ffc05b1fe11b2e34686ca80c3013403041f980a207e210dc0730435050e0388142828b01c40a243ef80a60fba1f6c05307d9021e037808687d7014c1f543f380a60fca1f8c05307e107fe02881fe83f701440fd41fd80a207f2082c04f020910ee03a843a887b01d421e408980de022210ec073043910fe03a843e8ff3206440547e390321f8a3b9c8190ee51f6640c87d88f4b20943d2472d904a1cb2376c8130dd91c5640987148fa720847ec46e790421b9a3c5c8210ff11e063c587808edb1e2c3b647598f161d6239ac78b0e691f1e3e987c68f6f1f4c3db47ab8fa61eaa399c7d30e651fce40287f28fcb20143f247a9900a1ea23cdc8050f351f6e40287da8de7209c37947ed904e1fb23c4c78910051fae3c487ea8fa31e243e847cf8f9e20023f4c7cf0fd11f363ff87cc8f1b208c3c6473d90461cf233ac8110ce920364078674900f203433a46f3900e19d2008c6f300211bb637680108dcf1b9c008435d86520634135835c9fcf01447f34141830605027e7c0591f9d3d5e03d8f569eb301ec7ac424380f6090a795c05b1e55112e03e844a813301dc04c409580ee) (ReplayFast.packedGroup 6 0x256409f8d73041623a62c286490c31239603b807b00f235d409f915512b123861ad87758d561dd2463c35b0dbd22f603c80771ae6399473482db1b9636b2296c52d2259227635286c6906b02c40128202838720fc47a82e1208622f40e183e58a623cd20e1d147106a04fc44e807d00ee009c00a807b00f223940e1855711c202146ba821311de407c47683e52175070e4729147106a04fc346889d014a005403c81c30d461b2429a806701f632cc0908dac90ff14ac896483f90c6451c41f883510fe22f68aa88e890ff04fc03b807b00f21b944798d9f11de084c6ba8085094623820e1c07d00ee005403d80791d0e35e41098085046a23bc4708e7d0c3e42e40e1483fa0860b84431883f1265130e26186ad0a1120fe8a3882911ba1a448a3887f0aaa451c41f86d890ff2374464861b0c4a231a41fc6d5069e21fc372807700f220fc45e84a3125e02148188de51af124be735892e917b01f403b801500f601e44ab88d912da04fc18a81c31af208d473e483f8dca01ec03c883f12ae236409f83151d0d20fe251883f062a367c469483f80ee01ec03c8e871b3a021441f487f8dca01ec03c821310fe22f418a8e87027e20fc2518956917b236425188bc9267218c8a3896110520b84821914b12661b94251889092671b9405980b100fa01dc013807b004a01e489c893312ae021409f8d751ae6084c105896d0c92161487f8614a273367c463c8772272231c109887ea27302c403b802500f202141018d729d1301f403d901f00ee009c00a861f1d113aee31886e29b3f186c735496190c6451c2a6855712c220a4109887710ff01f403b807b010a367c21c887e92c3218c8a385570a9a1b4c4b04d739af2358c16d8d7292c301f403b8027002a01ec03c86e51d7621744b6894312ae24cc80f813f010a0f944b090bb877a35f2818ce6b118d3aee735888a901b203473fc7b709b5213631186d885c30b8444c884d1cfe218a744c477093e0f8a73fce23119139e629784e69cef1654712c7db0ed1388e1a8807700f60a648994db9854203e415f4dab85420afa426c84d10dd36262aa8527217535ee23f86390f9e1c42629c1d51ae121368219147109a314c4148c6b10520e0c744813f0a9a21fa629c84d0da6410c1708899228e02c40128203045e029403e8077002a01ec1098c5307020e3414e8d89203e18540f7863d1af60ca46d588830bba22226d5cdab046a3aea6bdc22f004a00540f780b1040601dc03c886d1af608d47128e7e9af7358c6b982dd1af5362647788591b7201dc03c91391b11372e0b38e2298a7084c42682e111320094117807d002a01ec6e58c531cf207bc80f888a9b97451c10986d3045e01f403d80791b9636e430b8e6b0d0a152c73b8557107d372e03e801500f600940f7901f1b731534463484da0860b8444c822f002a0094426838d0706372c744821318a639e483b8db89d1302c4012820300f601e47138e851d120b744364dcba28e01f403c8829027e151c43f4db987121b6403e801500f600940f7901f0c461b944b64d7786b60e4a41fc83f027e249a629c07700f208d41188d76909b0b84426834f064521368a38c53109a20a46358213111608bc05880a500fa005403d8025203e186c30f81ef053a36e443b4d878aee1652426d1471b0e452c4268953042631aa6c3c2e11132451c629822f0162029403e801500f6009480f861b0c3e07bc14e914b1cee249a635c07b1b9631ac0b181651bbd31ae6e5807700f635340b08d8698a701f403c86d90cf61524414887f00ee01e409f8c5318b2059c6354e7790fe36e4372885c9b7301dc03d8079027e021473c8d77046235d2473c6e512c123263728890918f40c442c42e1a28e0b8241bc4390bf11a9e2bb82130bf50b861708829064203e443342e191920c84188904300f601e44638835106e20c415282bf0ec61dbc29882e110921a9c36242e1854a0b8246ec07d00f2153c73b48c790de21b446490db118d232600a8321014a3cdc188904300ee01ec03c88c322b2237441a88b511ca0a8c15f876b0e661edc4648db922b64544473807d096e41844744db9906a01f403c81a302d604fc474854d20c2152447384b3229d23264649157070636e2461d15d01f603e4461515d906203f442242e18d42040c46482e0a2b320a48ac886ea2b7137408f8123196945668aa88c6a2af36b46a181631b5d231e8218311064202c4012820321fa0a9403d8079118e0afc3b191571192040c16e8949027e3722464cdb3065236b2463c0791192231c09f81031b59455e152876f0eee0cbc09f89491eef1a847bb515580fa01e48a9c54d0a8d454625a914f8a2e13728a6c959229701f403c8546a2931a84081851701f613e47b3cf6709b9451e2ac8353228b01dc03c81b102f5450e2bb8213228310e42ff513f89ba44f615f913b8eda1ee273dc07700f205da73cc07700f601e46b88e79046639ea73bc4c50a91389673b82dd1c4944e673282dd1b5a388c0b38d62a08702bc8214e6580ee01e47328dc902ce35ca89bc35100ee005403d80251e8e44d683b825aa267189c12c512f84260cc42fd91298fe61df2745c7db0b25399e109813f1d15372e03b807b00f235d473381671b9541ee23d907aa06304fc4a94e6b80fa01ec8184dcf8bce22426c4c07700f236246e74de5a25e))) (q (q (ReplayFast.packedGroup 6 0x3a8402d805522ba15bc69c515d80aa016c02b811919c1406601080130aaa45fa750c1131a05394e34284ec9c2b38542b78d009c2b01542078d178ade342a064c06f04c60324389487b9c2a016c02a887b1985330602d80590d62175243dc87b1c2a330268ac05700aa337c2078ce89983345402a840f1981345602a8cca9a273454689840f1a2d3856729841d2032385402d80571cba15bc8ae4e5380b621ec80c8e1500ae394c2b7811b1d41461e3118936a033105c208887b20323854208887b082e15bc08d8ea2a2d7046c72b501980ae395a43dce1522d6015c8c3901910f6105c8c78dc490f70154010801300ae32c427b90eb10f5463602b80550312064c6685019a2d6461c70a918d2032105c8c7c56f023637ba80cc4f70326120402c8055009632dc665845f0b66331440090190f29463602a8057231732c48c4c4171b89461e70a805b00aa15bc02b9185998636f408d8de8a2db1ee43b682c49cb719a43604d2f9cb6107c72e44198826106469751698db20e242b84e1580b6015470a8cc322d2331a70ace15082e105470f4e1580b6015c6de81231c293bce8b68ef3083e3bd28b6c41b22d9460e2088417082a3bf28c0c1bb03e9458671285988de309a437840b98172029c2369161096145fe2ab83dea2fb0d2c0aa475d8e7a1d728bdcd3d081a34d28bcc6270db145de6998d38a2eb192436f51738042004c348868f07c545c60a682af067d45be010801307c618a41ef4d339a66103c6a0516d883a3c0a8b5d16b00b6385a8b5d16b082e38828b5c055199145a62098ccaa2cf1b0437988148baf15f42d145d38bae19fc2e94e6f8c5a3d1a6c6c54302ad35fe6bf8e6f02ca36326bfc16702c235fa8b2c05b00ae38cc08a8de8a2c7111c30851618042004c312862307c133b6676915f996a327c0b18cb299db457c652816519d9457e0b3816119451e3e312861b0899000e00780030f1d457608d8ea6a2b70b6c43451598c4616828abc5750b25454e1a88299072d453e2a891309bc7015c02a8de2a29b18ac7a3514b8d520c7c363506d81fa138218ec6a9063a41b289fcfdb057920fe41f90e4a26b33440928cfe9bc7233c6f19135197a44e608e8cb0a26b015c02a81291e47044c66d4de380ae233c02a8cd1196a045c67f48cf919e04cc08d81271b6d233e4678de3024236ba467c115025a38ba082c1ff0e360412429c8cf1e46214a684c05700aa339c68481131991439e1ac90e6a25b1d9415f4f2386ae3c8a87fc36b21a70d1c1c950cf8aa61b62866c0fd1f921dac3db9150a17744ec7e450b98c56079486582caa0db016402b82a7061540c631585a89f8b016c02c8f978afa17527b5c05900ae0db41824ee98da244d2773cf371d0f00641014e8584c607d2374c6e903f53a0e1168227055e39f61a5833e9cd706dc734c27103f52d7e01f8b5e880712442014e658b0a1862723c4690742112a721c0e902ca050a713c6af0dbd37967c182029b970d347914dbb8a7605121b1c19504e60d8a6d9c18b01d604126cec3af0d1535e613481fe9aeb1544220906c96bf034403349d186b241c2478c48f0c120ebc22647c58fe61f1245fc7ed0ec519a634b86990d3619b433486e5117e1fdc3c089d1207a0d6c478895906d62d44592854d21be04f419748f1a07a208c143835b12b20dc41b58b5b11e623c459286530c920cb419780c116be084c09e813f03662aa44d7835901163daa45fc8bf13a325645a548bfa07a208c3188287117e25641b88b5b11e623c4329864901822d7c2fc8439094a2cea45fd03d06da208c3188b5b16a219248308b5f086a17e2420c84101f203f44e84841933603ec584482f917e20bc07e8840917f03ec07c88be9ae70d1c36c4d2d8c8225a635586dc85830eec27087b50f721f6c3b685970ce20b024b2c3bb12c315dc2c9466b8cd619b489f49598d5e254e1b686e09293132c2a190d70a1d24e636a8fc4926f15f42d049338bbe15d42c9892f88ae1eac3ee49278b46168402490ce91eb1ad428248e58aee434c2fc48bd855a0b42454c6330af617e2453c3c307a600ba451c047013121667738d2d08223ba2428c2e110a21b1c35188518386388c44886e5113121262bb8595107f43343ef483580ee01ec31581e504b520b67cb8060838721bc17090430386451c41f887f106a229c79a882d00fa01dc03c8531114612d407d8103229236b46df91570a7615ac2a388a8906b0b8443f9147208620d4424885110b2084c79a80a5002a01ec29a8067020636cc721812d19ad214643f8849014a01f4013801500f6407c35188510d9214c429a88451076019c1f18103077636ec66f812d1c8d20d617088352086239409f8f350ade22f2472c2e110fe23bc472821311ea1a8c36485310ad23a2482180772296252449c8927010a03ec0818d4291eb01f403c915312a5239647286a30d9215ac63548ef86b623b635186e091cb21fc152832d0ef61ecc351914b0d922524298893911b703ec8a8483fa28e070c41f82e1208622cc42f88e50aae4534459914710be02c403d802500f204fc46d897104263a1c71382db04063a1246dc557116601f400a807b004a01e480f861f1d12259430b8691093e161436c892312d20d3c2ef88db03e6075474148e5a08602c403e807700f6009403c8937010a2394109897122aa) (ReplayFast.packedGroup 6 0x1c1a05ac6210169246e8c18ef2922f063c6dd48fb89064472458c5dd220d22b625a9148843309ac10c480b819e202a402c47b1009200e0ca88029003014c40048ab8aaa39e2450c5571d1121d62ed90e490af03b48314835868e3d323d6c2a91f891d5e30e90ac848709fc121475186aa20d2123c27d1e3d05c634086de82d305c430d81690c3a257c432875100de01d403986210eae22b20b8c169111e05c4123806f00ea189c31188650f5a07b46cb47ad8c46189c3d6424782d2091c44747a7889e113426283a109d91e8e3fb88fa848f091c0b8806f00e621940b488570c4607b43d68d94848f21940b488570f4e1d4422a807500de01cc4178661090e116422687a3074e174c3f688870af617fa0b8c86502d221d406b87a7048e223c3a8862308aa0254022803f012e1eb403880751d0234446fb8171024e3a3a123c7510da61b3403a806f00e618ac313824f048e257c757908d0fea1eac22d85911da921d6432816901ae1d4422a8857012a006c435c487089921862a286890685215e3d3875100ea01bc315862712be21ac84647a78ea201d4037807312d61e9c311875712b51fde038807321251eb644081d510c11e9e4b58627115517f61ad893882db1a0c19e416990ca17f43a886d300e201d403787a70ae2068c07081ab036211643d6873502d21fdc43a816d10ad21d63a884550da6188404b807100ea01bc27484ef21923c347968d8082d3115443284d702d2188404b80fd00ea01bc0398d4d0c0e35620b4c85713aa05a23d3c5fd0ea222c43fb88a1122e18743d3891b0a6a21d23d3c51100ea01bc3d349178a2201d40378921122e1e9e1db87a6924314d449648a18a221d4403a806f077a1e9e22d87a70f6641b23fbc75100ea01bc039893f0c421874450893b0eaf075411d87f70ead22c62fe875100ea01bc297853110ea18744968621126224841dc84590f4e1f6445849218dca2482498c5e90bce2482458c59903aa22c2496c6e512c521d6372896e8bfb01d403988750bf9227e0de820290eb1d4403a806f10d71fd43fbc7ab08b11d6629a8f728ea31d4431488748ea3220403780730ea221ac44f86250c3e25ac456908d03aa1d643fb489f90d601bc0398931113e186c0ea892d047642d4846486b8c4e18b449847518ea2218431688748ea301bc03981d504761d4c3a887670fda423443586710aea0af444386e50622227449a486b80e601bc0ea823b0ea21fb484687530fb21d9c2ca85db0bce221c49a86a50d8e0c4415e82a1229621aa49ac96f0c3e24d2458c6e5116142e607e9150a0f306c42b8501986220e5a2fec5fd115218c44b488869f8b0d2419e4f9b84ee08227c8c029002e07c27b3c1bd040d3d5e34385d49d4315fc30e85a29ce70aa41a4833e9cd30e641f74e4381ae025a70ac2311f211ba624782810c1a195a001c0030dd135e60dd8d789b2312d46c885151ecd364628a84b509f534ce6998d911ce534e62aa84e8826304c46584d098bd23422618c5e90bc617b46184d2f94aa17845274d1795f22eac07f89c29a2b2934684c5ed151d33061de83bb1489328e2ed85e90bce2f52650cbcf220a2f22626c54d098a1512620c68b074a25362c4802e927b0e7c80a487b8c1a446a417c1c51ead1c0e0768f92888b0d5485c42c98c3e162c222861082e725cc4bf81d512e903262ac835922f102de2e985cf06061ac408840b584460952053c2770409024666381211b8100862dd8e688027015c0b980210026024420a84171cc5024602b805519ca104c6744013804205cc43d8013082e15bc02b81271c6d004e2b7805700aa00840b9887b081631046688ce7231a03241998013016e02d465040138902015c02a80a7002634bc88f809119be11542328ccf0732338c07481610a7610ec7cd8142816b015c02a8021188205cc06483330ade339c8c68cd10ad221ec05a801d0076031c674840f19be0b24117835906960d5483c882f02aa1c0c2718ccf0e46444472188538a76338a164c0550042015c02c8cd502e616cc2408c411a720b246698335207e3362164c2c91a71032620580b91a29008643d81150042313443d817300aa044c70a404b896e136a010c40b189a34e40b9887b00b2015475081151a2e214c010856f19f616cc6c4894d09ee3422010c40b0172102c01080130096328c1f0404b8b56102c8b9811510a6139436c805900aa012c1c48cfb1a5e117c6528d051a1240fc23d8801032633f43cc80c890a745cc010801307c60f7c8b788530afa3f1466086c30a6d214e02c80551a2e214c2d9856f19f5214e49e80fd01f6214a68bc0551a2d3a86089887a99471aac7e24335836e3a12199c5690db1090e1998242816f01c40378073016e02d402a801d003e3a846518ca9066a08941ac81549d4301c403a80a700aa004c048911f08ca33d2697d1731a5d360e26a868a9a67059c0b08d82989b313408a887a989b21ec08c805502e634cc2058d3900aa313405c901922d134e643d80551a723a8408a81191a4d3a8669c817300ae015466d84151c9534e62b78de29a5f02e4053801308de447c80c86d882e705cc43d8d39022a016c02b8d2e82e715bc0b94c8f883a323a0b9cea122ca34e2048c0b5014e0074009817322fa0242750cd39024e21ea164c013003e0b240f54d3980b6015443d805719c2)) (q (ReplayFast.packedGroup 6 0xae434552bb8ab217c295cc6210db14ade2af9068a56b154c2a1474d83761d32959c08b02f54ac60d480c101162742883c4d30a8921861ac8223220e05342a98860a20f47e42bf86210446184c30b848f220e112a814c5590db10d9e1b39028a55f15647a352ad89a2113283cc55920f14aae35183210d914a9e589851915f9309695385210a2e2efa606cc0d0a2e3092954c5230a4a2aca953cbfd0a362eca8b0d161057949b693687d4a54b075450252a38cc21b72950c39f08094a7e2bb85f89877177c61d529d8bd6179c52949d5869a06c41b589d4a537205c360529989722fea94bc4b7096a304a94ac4b514e54a4e8168392a523040c7255271877a4a420a3c1470d06422a160c0fd058149b625c86f29dab18cc76a52198c5e1b6288ad271009521d62bb81d5054249b20a3c147069a48642ac81b106d60e4c19e8275044e006400f928b222a05fa1bacf6910e9051e1a68375028e0cfa948c3bb17494a3e1de83bb1735427684e86dca51b12dc25c8bfca517129424a80c08f8b1f1478a4a2994520c5c57051a783aa469c88152899ebe0e5a943c5f90f8a14f2942c6b10d1625362c3894c8b131624017528380920f84940c02d03dd49fe2ee8f6921c944fe1508315227d49963eb92651b0d49f621a9088a4f744ec26f5279877a0eec5d1527785420c4c8e052759ee61f74939c5110f6e012a938d11d220549be38787cd0ac149b637987d51b0d49ae150831324d303f415f526785421a843fc479d827a05e221dc6ed08fe1e7421d52638abe498a932c1cf05a1498e31285f0a4c315dc2fd500783aa08ec80382c4a4bf0754424525d81b205fa38fc7650e3d1286220854687ef0fdc28344938926128212bc05b04ad496e01684d4a4b30fdc32b525789be44744b052558872115a929c1d5238549461d283e0a49f0ef4025911d0b3139fe1de8e7ea49b0a04113524b81fa3652924c2851bc9491e07e913ca48b1a7425a880c9e070fa4781524381e20432920c6ab0dbd48fe1908720a47b13348c7523b8bf248e631891bca46f0bbc19e523587a616928e0c0fd238148ce0de85d49ecb0dac7b252318c621b72917c1bf240148b62be85a4a457188c2eb52298c4616a2913c6ad2115485690a853ea44b115c911c7a90f69034e0bc817d01a6025278fc4391e3d488625b8f14a43f006401683dea43b29ac2f28a4696831a6c34b8b409173004c45c521b856a0cf290cc079004a47ba90bc48f2379485609e919aa42715ec31985faa4231a6c34c8adca41f066c0bc520d943617b4505520b867e0d0403d82b4a41301e403d8340856b0ad415b802e9ecb0d0419f807b0d063d92903c0bf015a0a728cdd19b211548161b58390a4070d6c370517da2fa11da900c275044d3d961b58f6506820a0436f484d8d1e21328ffc3a1089947f62ea85d123f7124420050638c52418a8fcc68f0c52372a8fbc1c103d531063558c4088a30e8422851cba396179c2f68bcaa39730cc2f58bd69a230d1c68891ca9d1303e474451f58c4e427a8f9c487222e11328f8c2770ccd162635985890d1547be1a1833f04fe089a514c315145147b634886250ab635ca8f5c1d513f547a6343833ca3cb0a8418982bc8b2f1f648f285969ec70a8407c83131ec605ba8f3c7f50f56021422d91e5876613b28f1c6b31881478602484eca3bf0abc1a24e7f9cfe25828eec3bb12ca39fe73f87dca3b712dc8ecc4b51829475e1de8f1ea3ab1a0c36351d3877a43128e8c6770cf2173a8e7c4f71ab94736084850ea3970dac0b6513da27a13823f4c7e90f2d467e8cf87dca393073c1d98d94a38f14447b951c585421a7c37950a78b52168c1ec90a69217004c48551c385420af28d7c34d029a46ba8e0d13d217146fe35883fb0a0946f635186dca3770c4439051b98a6a1b128dbc767057a0c4436351b5808a02628d9c2a1062a0af26cec3ad1b3946c6042845aa35f151433d86d8a35b0d1c1578365067d46ae34085449b23364411351a9808a024a8d3ce250585469612a8259234301148d051a38ce6137a8d0c0d70125467e3db84e0a33b18c41ad86e2a3371a0c41a4e8181fe3a028ccc3730d5e1b828cbc3bd1ea1465635885cea3270e9c246844c82db05b437051919e920cf40cf8156a12f0d4484b472b8e561cc28c7c6ad0d15463635285d8a3071794544517f862a28ba8bec48708a545e62f385e917b10f5e2ad83d709d945ce1a885f09ee33dc4198516f8fe642228b6c01b03e145960148f8489431284060515d899a00ba8a4c6770db93dee7bd9016a23f137c88ec7b70fb9441624782812209445e1d7910787421682882c22d005a114a85ac5571e8d42b6342867f0a09418e1e689369f8b067407681569f3b205c3b287b1057e3dbe33984dc9a230dac6884f4d8afa1a942e74f43899e1a2a78fc4b70e623dbc26d472b8e564262779c1970725364613a8d909dd3424c7bd8fc29dab0fa42de4eaf8ff21fc42ff4e8f87763d4a744c3151b553a063b68daa9cf3079c2d34df78ff21fc26ddc6770dc1365e3c083309b2b45b42704d918502199a6bbc1c504fa08b2688c6e30dc21aac37449d586460e424b7c1a31aed25ae2ed883e92c706347ce474d831a1d3249fc6991b2121ee247887a926b1b34774493381b201aa498c3b9126524b602891169243064c7a1470784c2) (ReplayFast.packedGroup 6 0x15542b8428fa24a3d620afc0651b12058c0b3913900ca057c05c840b0346155434885710a4e138c49e8dbf051e0e1c81f859b08da02fc05e84870a86417c0ab8029002e00ac9bd80f307c20cf43158226851f15540d185710a4e019405c8531081624f46df92df02be059c1c98351068e32fc14785619986046c6de428f830e031c03780531c1632c46648ccb1976120427b82650fa615843ad8247197208cc56685ed051d382e20b8dc78236371265fccbf1c16105c706456180a6061c38787cd0236332465b84f705ba15847d585391fa136fe0b181671b1b32cc373cdd3082e376a2cdc3870db211b481680e309611096212893c8173059c0b18065076615543488d89270634e42978531017235cc36c8f472262166c25183d508be150c3738b7315822bfc5ed8bcf26ee44e415181d506f625ac37086ab17a91b9e3728bbd157e2dc457e8bcd178a4ddc34c8fc9054607548d384b90ec63ba45eb86f3041a15cc30b459b82ce058c9bb913906f64dfc37286e70b362ac45b18af11f921d8c3bb87872126084c5d0459b876602145568a9f1f921da43d4878708ae47fc55e84390a862ada05cd3831a7214bc0d180c700ca36240b3816300de15543488dbf0b36371c05c846d0daa059c0b1815f034636b403c93890c4e18849c291ff1b194e2637286e7205a1274257930507254e1e34d869916594e1605480bd0961371e236801700560f8431586230dca1b9e5d18085157d166e23686d525be32cc8888dd5270a043c08580170056039407783e1202a167c2cd8dd31b8e1a2c1ce86e7060637229c2c0a9017a068494984b0a707068c2aa84e30ae136fe0d185551b7e4e0629885709b7f11b40b38163034615545d28085158215c4236862123fe2f645d28d89177e155427189591672040c2a18bc70872375496f8dbea3ff121c8ff537f958202145d2537d82aa4dd600b9374a6f700ac00b861f0c3a0f829bcc2a5065d44e69bb913925be37329bbc311026644e496f8cb29b6b04a489c4cd99b6a336465d4dad9b5a046c65951398346233c89c8cfea6eb00ac1f05373805a00ac15c83a4a6e3044c08e8d50a6df0984148505981ba41629b6c62b0b414dae4e285e913d14da60e2827d04054b7e07692dea6cf043c08680a9002e019a9b2c48d074e10229b1c2a7063642da817c0e3205d4d862d88e6b0e921fac2f7535fa10a0fb49aec00b001e07d299cc61d26714d6e242863aa00b189c80253598a9a15129abc1a1021d44b607e912ca6ab121c2a1535381fe36aa9a8c2a1062a47029a7c04903e5080610081eaa69b0d2416843fd8b0e0ff42ea534b8d121a0c2844f238d263c8a9a4c61f0be14d161a79344a68f0c6c7be5345863641126d0c0491b414d0e5278a510c66294a7d6c19700f203847d65341832e055299fc07b00ee094c431533d80f609f406040e981d2060c0a141cd845208940e68610a6770dfc36c5011832640426dac127023636d299cc57f0c254cde31f8666a66b18fc3094ee185ba3b82999c0cd00c14cc62c29094a65f04f47e3532d822a4cae0898d0aa0b70a8c37946e7806e1b9c82d5329853e1bca993c6270532199a960c05b00b2015c35992c10d0e0c3a992ce530b4d42563109094a647172c95f4eb18c363ac295bc08f256d12862a884a0a20b183488250b38c5242ca05ac34b01694c862a690de8297154c0a543e78c560f9a8d6c34923591e4e13987929af701d46bd531f8b76204c010531d894618f4226531b852e0a4c06053198d461b7414388eca62f12bc98246558d56195436f53158cc61b8a989d06f0dc54c4607f8fc8a61f0d5436c530d855a0b32985c0e11f813d867c08f611f914c260d99304835f19140d753078dc24c161b8836f01814c0e1b786df04f624e2902c34724094c060488e051a4e045472552ff84ba096c149822ca5fb011c0bb52fb8c26091c2ec52f9a5d20a7297bc07700fa11da8bbc91b22ed4bd6340868301ed03460688094a5e716041e485a099b3049c0898cd8922714742928912a5e3172434552ef86a606c483852ed896e137a960c6b30ba94a361ed92c0a2cb160c96d43b1899a0ec27a1c1e925193c8e15390f28473084c11c4cff919e33fc7918cbc9d9b1db440f86c09d6b0f2426384ec9d6318f43094dc18d623d0a1a1c07900f60d0a6d2d1650449368603e8dc09b3336647668da5046a3ad26cccd99046208dc6d04d999b3208cc7585107889a1604493414b8296441a975c27504514ba613a827b0c254b9e4938756a5cb09d411252e384260cb2970c04300d14b7e0ce810aa5bb0b441568f84a5b7188c2d151ad85520b32096d1ad070639cc1914091812204b408b8ce4a5b3067c7c252d784263ba283fc02920fd4b4e02485a09b830e840174cc7a5a637b4663811b1b814b5614c825ca5a74b4467281271c694b4608981151a0d4b3e1919152a59309fc1164b1f963e2a9210dc5f704350eb61d6844aa2bb015c0d080f122ba0442946c3572591476694691d918014b360a48544a5970d3481452c9a5860b32963c6b305621a2a4b1c0e912c52c7e5778213163d1ad635a8f42a58b168c34382caa5870aac156802ea5830d5c1e488f485630ac49604fb1808e3ec295ac4cb25694b06159802e90e3004c43852bf850a081247ac8bd05a20aac017430791ea1ad43448306a57b)))) (q (q (q (ReplayFast.packedGroup 6 0x32ac461886310de17b407c883a90df03e442e48638aaa14bc85f437f9bda00547c18cab0d6e01dc03d802500f20dfc0968389071a343c0f5886f1bf237c46a6823710c50dfe7c181b122aa32ac47b837f070a343c43b48f780fa380c03d8dfb00f237347608dfd065223e447b843911fd373e7e88dcea07f1b94655501b802a00940f84fe98a5e34e27e8cfd1195612a443985eb110521de03b8867105221dc431831901f202146a84fd18d1e188c7118fd11fbb25640e14fd1868e3cca7c1c34f268e3e0a48cccab0bd6177448c48c9919232aa7c1cd0d0386388c3a88dcf9106373c6554df3846a08cc6f94f69868e0d0a793c62d1e4d399603e807b1cc93d5e34186870b9d1fae01985f3018a1c063f587009e9301dc03d91329aff12e48e24cab99562262687c07700f6096403b801500f6009431581f104a532ae8a5885119530dac76042f59afe0bd2653cca91a1e329c1188caa9a1f08cc11a8d0e9e5b1a0c7ab4ee39a9216446aa4ed580f601e41b991de9b933724760c07b00f234661a383409a1b01ec03c8349218d20064008fe9122d21be445933f042621ba654cca91a1a08dc68c4cd78d56161466b4eb18c52429a73cc02d00560ae2736c6290b4117c631385f09c4312e421c92670fe217e270ec55d1c2f0d4c4264e13869e22f2706c55b07aa394c8594e0b8882150a15bc57f0056088c15b9095203e3d242478153089537b603d807d203d379631583db1cf102d6111834b016a096c6ecc0d50125375e2c181df216536f634786931b79374e2488ffa9b93388c0e14dc38cfa1b44012807b002a01dc1a18935038536fe7f085d09b7b09240f64d8d8ce20af268ec1b102f1142e2858d1c88cb119406b848709613476367903d104615c41438d1d2615362e2ba8d7d9ed2164a69fd03d104634ee2b88d2986de0dc49854d2797621b945d9446f88de41f2692c0ff1395347633b867b0332142268dc9d901fa2682285c6770cf6015c02d850a99ef10e49434cf58546084c1984cf38c4216143094cf18c7e46f2677cec11c9a0b7477145d9832e466a17cc5d919ce0be43454ce785063792672c36b071d337631888c6999f3e0c6674cd78c92173a3c6c0190f19333e14182f9040533363249056998718ac0f285d6997f18ac2d14cbb8ab60f542734cb98c9246f23aec6ab0c921742145c5e31da907660668261037200dc118828b0eba076227ec4fd1bc905ee36986d502f5007e0168025003e00641a6921a9967179c4f24c098a9a15640ab40d18da61b5c12c403f807e0342429c04521a11f2e2c28eb08e77157427647398c7a41ca39bcc1f0a2e302238ac2830405031606280608e0b0a0411646ed8912101a373c55b09dd166e1dc85928ac703842b841658a621b120b0c56302ca05846c545639afa059c73642f585ea355a108c2111a95158600d8066886f356c6eb81631bd90bde6e881631bcd0bd66f481631ba508466e481631bb9083e6aa8d4b1aae120c0db8399081a4c7a0a1c0eb028506960b381651ce9050e5478a9b0bb62a520a0ca8f254a287209bc6e5151903ae0758a8d0bc22a22094c6e5145d04063728a4081d717742f38a9281d303a4075811f023a349a075c0e919b604dc67240e9826a04cc08d8e4a818f082410282f51f0502e601383e081131b944c94087a24a089201dc1a30aaa15c4271852f01d604a40638065017201fc977803b0226050c0d18d8900de1554348893d0112339c6708cff0312014c24081a50e721cdc39287050f961f4c04380e9199e04040a08cd703a23374139826519d63364245859a83a3067c19d905e828309ac1198cdd07023362080c1891e5a14e42b140e999ce04f4074911110a502262978d89127a138c0758129018e019405c803b028601bc34892df222204040c181a50e721cdc392870501d205040448087041e084402987d303a2349429d8d28842334ec29d8d36841f10dc69f84811a6d0746117832504be08440e88d1d0a76346a0e8c2250052449417b810c8203031c0328d8925be03ac0a1803b017201bc2aa869109ae33dc6798cf50312014c1ce81a50e761ce439b87150e0a4464043825f045e33343768101036a083c0e882bb19e233bc112934f0b3e35ca0afc5552701050e09380eb9b1203ac0c1818919764b7c6ec40eb818e019405c807f25de03ac0a18033034a3f7439d4143834636242aa8571199214bc271893d137e330c27b8cb125be32cc6269111197e2702075c0c700ca362405c80eb25be050c65d81a502be1cdc6588cc90f96120427b856482bf050c20b92df1b8d050e96f840b127a1582075cd89081624f406380650172057c0c181a50e6e1f2c0758c4d1c2e3cb4709847d0dcd03ae06380b900ca36240af8183034a1ce43928d8d231603ac0a185391e5a32e26c6c0c7017201946c4815f0306069439c8725189a3cb465c8143199b03944ac810c997332e420b8cc9197f14ec6624cb99c4214ec70e46e78a76158a0afc40b127a363205cc15f0172102c6c4893d02c6059c65c86e6997706240c28dc29973059c96f840b127a046c8c48dbc82bf02e42058d89127a068c063806502be058c0b38691198632cc96f8cb1030a0e1c66484f72272102c49e8cc319921204029806f06f60e041998cbb2036097c130826304ce32e465b8ccd06760714302822c870f) (ReplayFast.packedGroup 6 0x14b410292bf04ee35842f78d4e8a5b48b42838a748827357c1e08d5720b2356c20983051286354c6a886bf0d923e246a184f505b22884518852d14491b266af90591ab6354435f83c11aae01941828ff71dc604946a18f39060600643648a8f245a4afc54a85af1ac125461c68d4e878303641e04561885a1584797430785ba3f9c3a4879909ea39a2182cd4b01b20c146b083071a9e3fd40358f371a92010c82c8d5b085a083a183c3071aae357c32e80d900d63fdc20584291a923b8c9b043059a9603641828d4f060e355c1e0c42d00d50c1e6af90591ab601946aa8399082616cc13180d91e6e3fdc0188d491dc606dc1e04305a0b209ec6a58d5f00f203644a8838d070a0c146e9830692a3356c6af838d1e6a0e146a88d5305ae1afc5184307860a066479c8017060e042a4a1c9431e7117be32e85ee9287357c141801904060bfc6a182050086355402089511aa2250c771922d1aae103c5268433024a356a4a8c28305de3a1c79c494380aa03640cd807905063fba0ffc0790b6616c46ab8fb91ac106462d5827d1a9a09dc6a782851ac2013c12f91230f9e18e4082c65d1abd00260c8804f05ba001c3868fab1f7a00340ff4007800e0024082492b83fe1c6c6d9491d9ac224662428d5c8e7b06140c386fb9a860bfc6a941db83b6037464f41db8372073c2e58d571abe16ac06180ad006e105c030907b0df21bec6ac874b01c61cf46a7823121e2076c2fa8ee30742117c2264913823604246a14907882e357a481c13511ff03846a348f981c203742158d47193e04d46ad48f78bea08b2479c5b11abd237602a80db01812366039826b0e1909a613182691a9e3f946a648d3874e3caa468c3a521e9233e6a882f31a8523362d98d5e8fd3037403147099a9a35246a78253046227f2374c4811ab91506140848f0c1a1ba4226844f005a150411691f5044d17be2d78d551dc6103c87787e90bdd07d6028871303ea1e84007843e8c6f01cc8c0463581ba18d42058ff88c6b357c32e8271090616ec31a87fb0c7118d62dd84831f763ef41f6800f00410cde22f91fe8453033c0c48228851b01e46af409b813616c437887490f120a342fb88cd1ab10cd632e85b1036a00240dd8d4d04fe08b419d8d451aba12140c78334851b19742d882630c6908a632e85b104c60cd40398071001235346a2828d03f60cec13f822f0e9208a43c485f50c6d0cd6131805103ea1c4419a8fa7036a06ec3e78d49045e353431b824321da3d642fa833723dd00062d880010e1123360c0809f119a03846a381891ab92336246805b0cba16c413190fb1a9a06ec378828d0e923e8c11887890df2352431b85f52326117c6aa90751f6a327a464c1951ab920b66a286ff831e3572000c001001220b2002c7970dfe43bc0028060918701e432e8d4f04f21ffa45dc5bb0732120c1f948b7a1623f1a045c359011605fa44dc89b1a0e3a6c0908e34913744d409181391c5d222e091812f026a36ba444c889046a08c46b548899ace08cc71d48838a061a2a43cc553259921de194821c90e73cac00d902e8e1309c4384486f80ee406c12d486789460f7242ec3ad089639e4345485593a603f44ce4845882e1faa41dc0f302a9045e4678cff1b6a32d408b8cd0906f036c036483181b601aa414c92707b920662bd88368fcf04fc89745e78aee10de34d913e86ff0d5c2ae914480fb01f403d901c842312d428a84dc80f301e446441678c52179a058c4b701f6137203cc37f1cf60dfc03c8cab00f63e0c4188c6b1c46226c65488b70426234c6f687cb119a177446840af9a6610da03cc0af01620054108837f02ce1f9c05980a500ee009c03c80f9086e128c6c4852f0802019c17a88191052105c8af4829907610e44834819816201e41bf80af04221f9c03b80f9086e14bc655807b103217ac48c87cb123920664458ded11051f9e6558d890952244a0b3c07d00ee01e46f588551ce2059c6c0421181620dfc03b8079103220a2058c37f00ee01e40bb882919561aec057807d00f640cc03c837f057601dc0bb88c3086e02c4057837f057601dc03c8177118621541088cab0d6e128c2548079123a14dc483932108722452108ccab0d6e01e420585eb0a6e25742519321125610e44a840b185760dfc03b8079002a05dc46180af19561adc0138319042202c420585e5108a10dc29b84a321d6461c44442118d7632aa058c7e70b560aec1bf807700f205dc46180b30162009c0128829086e21cc10282110b660bd4294840890ab01f403b80791bd637523f3c58d06fe02bc32c8cab0bde1f9c7d186bd057601dc03c81771186211463586f1042221e4058802510ba0812422c855108a21768c391c9245502be65586e5015d20ee46e852f1229179e2ad83d525ed02be65586bb06fe02bc03b807902ee21ba057ccab06fe20ec03b80790bce1d8c3b587770e6632a448182a3103223744ab80af014a01dc011801500f2217421b813f1f020cbc1ad903d0a5e042c0338dac8bcf0c642f3483b8632250c29180fd22aa255c25b84dd0f721db42f3cfc91b56240c76a88f286ff32ac7c18fd106fe179c81f83191b9e18a424f891f0bca14944b3857d0bae39b40e783b307aa492c4a145e7995623642f385ed0bc2233445d906311a10dfe7c18867195606c46e7883b06320dfa41dcf831fa2)) (q (ReplayFast.packedGroup 6 0x2743fe879f26b62014181c5f504e6353204ecd5d090e356429d809d1f990ad66b080ed1a8a06341308d4b00a201c40ed82b512321c3c38687cd1f760c0c278835d1aae22ec47d8d5508164b844838c9e86bb13c40768d4500560074011800d1aba200c29c853b1ab24134249850c860703b46a2807103b606341308d4b00a2246438887cf1f2a3574479835b04c2352c07780ed03b600a4006935b0bea09cc6a68d7905aa043a15ac00d118e1ac4359810e84e708b473e822684c303b46a2807101e203bc0ed8c51056a0b5418182ff0d16354c0c683651aae014c139845f0b0a35841308d770906353419484330e221d1c1ae44339aee353400e8023001a030c06084871ab217dc51f4365856a03bc0788c5106061a2c01485c504090d162e285cd0d150ace21f826b864a23da134c0e101ba259c6a341db84d635840ed864904d2097c139c029040909ae0ed826904be00a4318827304da354c6a6826b04060814839862106ca0892135c26904be00a410181db04da353430782731aa618c4135826904be00a418085cf040909ae1a2826b0866354a135c2b303b609a40158c5104e609ac6b08d4d0b96182c35a852c88670d1413482ff05de350c2198c9f060a4dc46a344f381ba0302219c34509ea09a21a2c26904be0ad6014820283b709a412f8029040609a40ed8d6104da35346bb827306e6354a0edc48b03b5098615980ed05fe0d120edc26904be00740118029001a030415a822d1a9a09841358d4f1aa6237464f820503b6352427a8f8c856b008c12f801d04d200ac00b802918a20ad4219820508bf170c978443380560c94134825f01ca00a407884d301ea350c2298d451ab210cc2d585cb1aae20046ae43459cfa20bc1a2443384160dcc74191de84d300746a582711ac20034245826888631b6c305868a85fb1b7433f861084df123c304911a826b356c09c81351aa20e0c6a3421b801a042a10cc2db05ba35440fcc3811aa5072613884f70b7624aa0c0c491001a09ec14688dc81cf09ec7e040cf84da086a050c0dd00d500e6006825f04ce23746a7400d801a327c1828d470302356c01c811f1a8500e60678d4f001a327c01c8d5f01ce352c05481a11fea354c6a48f3704de06dc00d80a103f506060678d4f001a327c219883080731d243cc80391abe003464f80e71a96102c219842d0862356c6ab8d550b6639a42798d5c819f357c0068c9f060a351c0738d4b0302098c0678039081610b46ab85b30dd24d7a050c5ab0b663cbc6ab4039801a327c054806a801b357c00680cb1a8e15bc4a1400d8142039c6a58181001a355c2d9841726be09bc17e8d52801b039c6a58d5d0142060462880391ab201d410c81c91286358417e8d53125a3ef40068d43033213fc6a391fb026600ac82a8d50801b09bc16e878503f216ac0068fdf221d00e601c82198856250a0fec271000100e61d380e71a9602f405d8c5121ae3cf47a285ab03fa355401c841d00c21be47d186f11a9a08645f9911b09960544209d125045908662c2860d0ba107f679e90d7074e02f4054845f0962464c6c4878f0b0a20a2050c0bd015224646b08d5d090211f46ab8d59074e0284205841d21ae355422f931d0961028648c8d61013a35742408d5701421be423e8d59074e01844a18031007210ac6aa8f3d08be43aa050cfa30e4602840738d4b043216ac37881fb03fa35340da800d0826350c16e8d53033613f608d8d468827060405e80bb033a35146ae847d1ab20e9c30683f1845a114c192902a84331d2c17e8d530432357217ec19b0342351c08d8d42843302840738d4b017a11f46ac90d7074e4d942159101033a351488d887b0bea35340dd8876819b033c0668d47060a327a0e3c2670bdd039e0738c9f12b22572073c0e70332351c05d8c510392250c0998d611aa20bcc10484130b9213f2073c2fd01ce35840e48c9e81cf350c05d81c704064c8c16a8d5705fa327c08d81211a8e35440cb819b1a8a039c6ae8d53043240420e3c0a900323cdc6a18c9f038e259c6a141c7837a07146a681c71a8e065c0cd81211a8a0d146a98d5106520e346a68d491a9e094c11889f084331c5c38e8fa50f320fc40da81bd038a35246a68219046225421f8c205264616ac6ab8d5f0902105c1f849678236327a4aec0a901763b9a4a1cd5b220204d40cc8d468f27155427641c99abe1e4c6a381991a86440409081c91aa11e4e09981351aa2356c0e4c9190c6202ec3c98d4b1286350c17982030412104c0e484ff23291e4e2d8827103021e4c6a181991a8e032c000840b082e10746ab90411aa91e4e138811b1a8e066c6a982dd03fa1d1438587929287046c6a3819b1d750fc627b83f08d93002c6a683f30b56449a35fc23d053917be32e829083ff0b54101409b80b601e406090fb050609e46a68d4b1a9e01cc0dd81ff019a026c742452d89221022088c1a10221099603c82651aa614b46a68063193e4da427ac2ff05de350c0908d5080c74da403182fc84cb099413984f48a5b098413684f59a9e3584071848b1fc10bf66a183051a8e416408f8d5a80c7019407182771abe0bf41798d5100c608147a580411dc60b3c9168a1522960c645474413840600a408643c181be3fea182c3c11aae0c146af90591ab601946aa839908263fdc79c8ee30032005c7fe8d4309ea) (ReplayFast.packedGroup 6 0x350c00780cd01e208646a7400f83fa355c24180a71a9616ec04e8d43031601c402781db0e221c4c7ca8799020e0084007810307e507e616e81f8820f07f46ab8483013a350c0c581db00e2029c6a585bb0f0903c60fe8d57013a350c072801d0046003406180c1090e35744908d58814f00a408380f1019a029c6a740f1820e09cc01480f104dd09ce0fe86e91aad09be0fe8d57013a350c038818b01ca076c8e78faa820f04f40fe809d1a860074011800d04de0a14083847904d20302083c09d03fa04f41378285056a350c0c580711aae013c0ed80e50e1e3d0408390111ab909be97a8f570b9e1a1407b421d84f209fc6a78d4d019a18da0fec489002e07f410e8069193d087604e8d43043a09ae08d82618ade351a10ec02b03fa10042678f45013a14220fec09d085610b48808c9e831b1c6c6bc4183801a1ffa0a2c277020f00a40ff40f185aa081a076c285123902760ed80e50056314407680ef01e23514038809d0306041c6b0827b050e0a041428d4f1aa635346a580cd065201440fe81451aae35741378d59122e11f47cf4145813a041c6b082851a9605141408d4d0376076c46681fa828b02740838d61050a352c02880ed1a8a0a1c6a982811a9a0ca40dd827b1a9e03340c180bf00e2076c072802b0e823ef47d287250e1a08740a2847b0bea06320fec09d020e35841428d4b050235340dd827b1a9e03341438d53017e03b46a280f101de076c62885ab0b8e355c219872903f5041e04e81071a9e09d413b8d4d1a9607f43a082610b561bc2130c1fd0e8202740838d4f04ee352c13a8d4d037609840108d5684c302740838d4f04f218c405f802b20ce10220fec0ed1a8a02740838d4f04f2354c13a8d4d065209dc6a581bb030602fc0ed80e500563e94392821d028a17d42fb818d8a72114c6ac4107813a02fc07880ef005600a4628818d1a9607f46ab83450812041c10341fd81da351404e818d1a960a0c6a9827d1a9a0ca40c180cd00e2076c0fe8c9f009a120c1af870e83fb02740559036831b03340c1809d01da351403881db1aba12140fe8c9f11e60c146a38051019a1c443b086371a9a09fc0c68d5283fb060c02880ed1a8a01c40ed870d1f761c447ca800d03fa355c2dd80210f0a003c16a83f309e2043a0fec183013a02fc006818f081640946af84ff083e356a0c7c1fd1abd0636082880a830703b441640a3801a026c6af409d8046007400680a3018223fc0c68d61123203b46a28183031e02746ac818d1ac2008c00e800d0146030406182611a96014403881db01ca00ac014870f0e221c9c3e786370c7635342fa83f0831f06346b0826111e6352a04ec18d1ac2008c00e800d0146030406182611a9601440768d4500e2076c072802908fe02746ab85bb01c2351c0c1870f0e2218dc39387cf1aba353448b826b0c7502760c68d6108fe008c00e800d01460304061809d1aa609846a5805101da351407880ef03b600ac628818f081216ac355868b0b0a357c4618d7b0c72060c3fd8d471f7a0f040fd83351a9d063e0c68d6108fe008c00e800d0146030406182611a9601440768d4500e2076c2788d5d031e14ec937418d8046007400680a30182030c04e8d5304c2352c02880ed1a8a01c407880ef03b60394015802918a21b6c3458d5d031e06346ac847d223214ec38787130eb61c9c3e687a1122e159c19284f104e608b46a686370b56195c32c8f5f0522353a139c5f50b0a10fc296839d1aad06363048492826b0e046a840a384c2352c139818d1a9a02746a980ed1a8a03c40518d57091a12446ae854b1ab235840c7853b0bee04d454140a384c2352c139818d1a9a11e402880ed1a8a01c40ed82b31ac2123c6ae8d59031e14ec05142b388f203b46a281db1aba16ec0c7863684e7098407680f1056a121c2a58d45090e35646ae853b091235842e98d4b0912355c2dd8a80831b03b46a286ff090e06320fac4670db106360768d4500e2076c23c82611a96014438787270e261e840c6809d1aa603940148d59026a08b419289171ab904d66ac847900e2076c02887130f4217d43ab81350a76357209ac4790056005c21f843d073a0e6c22a8d571aaa0f842148427026a327a0c6c47901ca00a4248848f1aae35746ac853b122e0e74159409d84c2352c02880ed1a8a01c407781db01ca00a41ad818d013a0ad41ae872703ea11e4248848f0e26355c6ae8d590f4214ec48b839d06520c0c21f41f586ba1c9c04e82b501da35140c6835b04c2352c03880f101de076c0148c5106ca16ac2e38d570866353413985f50c1a35746ac84810a7607d2219c18d03b6039401581bb065218dc378814508f61d0429c8d591f4a114c2fa821c86cb027415a80ed1a8a01c40ed818d04c2352c028802b01de03c41b287130f420d74393835b01ca00a46288d5d0866356429d891706523534139860b0bea1a2c21f839d1aae140c29644339a8a10cc249c453089a15442a2443380a217d4306874d1a990d966288d5d090211f46ab8d5904df14b4137888286bb027415a80ed1a8a06341308d4b00a201c407880ef03b600ac00e8023001a1c3c23c80c11aba31442408d570b8e23e420142b5803a008c00680c31f8102760768d45031a0d6c1308d4b01de076c00e8023005200346b082b50186030424484871aae35746ac85bb0a76))) (q (q (ReplayFast.packedGroup 6 0x1602980051aad014e02c800d09120a3406040058072327c48380591abe003c0668039193e003403c80c1091635840028761038d003e6a7800f1abd00de25880e71cdd008613a86be801f003403c800f0042352c02c81350912355c2d7800b1ac100860078079001a16c42d98d611aae09ec12b400f801e2214007805b00b2015c79680210d660c2c02b8d430072014c64f4021801e01646a580571a8600848ad8d508043003c1c08039193e015c003800d258244044898260801f01546b08079007200340078d4b00c63f8c0608d4d004209e403986f11aa63ef448c892d1ab9003e02a8d6100f200e464f8007001a3f8423c80a71aae121c1328d591aba003c7c68d49006e0424065400f8072327c1ce800f0f2a1c2c03a841705aa051437780cb05fe0392053c27700f2060a01bc039193e00dc83d84871ab1018e13880790072327c00680bf08f2018c00187ff1aad000e20b800280c700e464f8007001a032c05387971f2a4084084405580f202da029c38d09f900e606e80630b56014c6ab80391ac2357c03c8055000e00342458065018235541428281050e103c1cc8d4b1a9a354c82c86f11ab61d2418387991a86409c1f7406381ba014c6ab8d5f00c6352c2d980391ac201e402a8007001a122c03280c11aaa0a04143840f1a9a354c82c86f11ab61d2418387991a86409c73440b7801a002a021c0431e6d018e01c8d610fd24afa029c0dd007235840c08d4f0922357c03c83051a8e015400680c104be0a1414082871a9635346a981bb00a616ac0fd8fbd0ebe38547da8d488073357c01c85ab0b5e355c029c0dd0ac100e601c806520b2356c0298063041e3522031c0391aae120c6af80651aaa103c1cc83ed0f2e3e5405080531a96037402a800d0c6a353c03186f11a99018e7f18275047a126c14e405380c6221c05080391aae120c6af80651aaa103c1cc83ed0f3203740298079060a351c00691271a9a09b405b873d0e2603346a78fe104ee448424d8205019e0f9c14e40b7a24e35347cd8f671a9e094c6a4823113fd018e01c8d570906357c0328d55081e0e641f68fbb00a618c403c83051a8e0154003800d0ba6018c02081bd005e161c2e780b70d66350c7c693691f1e06146a78d4d1aa6033446c40638c6200e42e980a11aae120c6af80651aaa103c1cc83ed1f76037402983051a8e0154006922d019e018c9b4933d1a9e126c066865d111e1cf4133870c819f357c0328ee31a92028401c8d5709063554207839907da1e447d280dd00f200346a6870903723f8413b84870936356414e822f019d00e62448d5f00f200340c88d4b0072353c06d8fe0807306446a58d5d1abe197403c8039060a351c02a800d036a354c14184f2836b121440586390f161d6a0c8cd5f00f200e41828d471aba06240da8d530392353c066865d0322202a0e4cd5d060a351c0c484851abe01e401c8055001a036c7f18d4d0de21d143a487cd0f124d6c2fb8d591fda234a0dac4851abe01e41828d47001a08a46a7827911b906460288d5f00f20154003875f0eb63ef484181fb1cd635640da8d49074e0104017418d800e086a0c5c04100d105160c981950df504d600680e31fc1041e08d8133119d03c62bf85a681cf155c25840e586c2354a010cc9f019a353c13b8d4b04f635842d882751a9a1bc43a287cd0e1609e46a980cb000e0034085810909e20b546ae836310061d0c19285390041032e0658d470ade4402053c00d018601e40668d4f01ce35843ff80c11aae121c007839d1ab10276310825c80433e146a2400f882e43ba005c0e301cd001e0fe8d570dd2357401480071a96008414181ff000e352c0108283013a350c0c981fd1aae13dc0078d4501ea03cc0ed80e500523144808871d0f32029c7d5807300ea002c6a68d5907e60cec2d58d770416183c180868a814f00a40784021800e352c0148021014e03346a7827701e303c42d58204814f354c05381fd1aae039404e8d430042404438e87990e32001c6a5819309ee003c6a280f3009e076c0148fab11b2002c6a683f304fa16ac10586af0611029e0fe8d5701ca02746a1802120221c743cc8719000e352c0c984f7009e076c0538fab11b21b22053c00f1a8a03d462880cd1a9e09dc06385ab01e100860038d4b028a353c06682d5013a350c0c98029040e06441014007813a350c00382dd026a354a003c0a71a9e07f46ab80211ac216ec083809d1a86064c27b81db01ca03c40038faa826b029c6a7809d1a860b6c09a410783fa355c04e8d4301ca09d413c8d4d1aa60b740c690108043029c6a7809d1a86064c0fe8d5709ee076c072827b056a00847d5810705ba351c1c28d528043003c6a2802b005201cc03a8d4d00423562083c0a71a9e09ec15a809d1a86064c0fe8d5709ee076c0728fab03f24dc2053c0cd013a350c0c981fd1aae13dc0ed801d919a0072010c48f0c1a08b40a98452803b42149ae83f2801f00840078d61003a008c006827b014e038c06040a7801e122c6b040219a9e033404e8d430316076c038804f04e61c4c3e88d5d03fa355c04e8d4309ee062c2b2400f814e352c04e8d43031607f46ab81db0b76120c00780211a9e033408382dd043a354a010c00f03fa355c0538d4b013a350c13a82791a9a354c0dd82dd03923572007c1fd1aae029c6a585bb013a) (ReplayFast.packedGroup 6 0xb6c72846378d0219fc2a286d30c2518d618990cc8c1702146b745f18be2145c2918b4c8be32cfc28e8b4482ef05dc0bf855325b117be1b5800c8b9f0ef48cf81388b9b1a0c34385d08b971e9c23f45c9897204fc181459b8bbe15d42cd45c5827a4d622e1ccbb0d0a42ca2b2c6c50a22159436345b1a2763de22d5cecd1f91165632490728173005405c430b88d20c2a2c4c11f1961161e03b82528acf0834679447d80e214ec23e926e8acb0c442a545638dba158669d86e08a9742ec7bc45499a3603ec07c8b0e8a5b37bc9968e368a132dec4db80ff15d9140e9ba84ec8a0323c42a144fda2760b0a27ac4cb21be1ab4370918f033e20ea279c94920d6437a088c6830cfa1a2420940ef81de0442132c2650a910cd62c28334892715349aa43ed8aaa0fb20edc67903b506e62ab81b880730d5401c44918a9a382a246c5850eb9031614c9004806700cc06243fd8d620ff2241c61b266910f6313843c88ff153c850447b8c3a40d223cc6ad209111be30d873882bb06740ae446981ae11ba233c35125fd110e35285d0887f0464968443d86a24b52183c307184910ce1a38f64885b154c8d7442b8bd6460a214c39f075213b2007c249001d109e02383a108d20f82141c33b015202ac0458da483b719fc34381da84130a0c10443998aea177428a839888131ab437091bf0a0a0dbc92c43f38d4a3d347cb85d7050a227a1ccc3991ea10fc61ac85f087df0a947bb43ed8a6213a21d3c62d213d0e7628e9290803b40f400e882287371a4487143999d161ed2065c35101950d962b184b086c703fc27043618b2a3894182435f86be151c2a1819f02e10d76060864f06ba0d7e36982fc86bb151c2a1905f0d02422a1a2d039260d0cd632490730c321884123430b84ba094c1a58704860f149428e8523174d09b613688891ad10c1615182c285df0bbc476430388721f142fc43018c3e372a078c61d01e10bfe1a38ce4856b0a9440442b383aa1f5c3b28d8d0b290ac693c8bb107722f72148c3bd04f90a362ba869d0ce909f6151916084ef4c1481e42738d5609c632986dc84df177441f42658a86056a130c26104ca296a136c07f111238e411b8e4084d70eac2004269805200b490f8eb107c5099e57c8af1077a2bca132ca5704c20edc52642619982295a12fc85501f603e4585425781fe3652119c63f20ad08c635586e08453121c225421d8426484a10dc3bd24ad08662448506841f0d2c11182b710c24642105c5fb22520cb20ffc62122e507f61538f230b1107ee85181e5013507e607c831302761c7c6d541db87561012051c1e50da61b5c05190cb05a1072626984d11e51071e30b825b091e391a0dac1b50bb6178c52641b5949e17a45444007800e30c40da85eb0bca30ba0dacc31036a30da0dec61f22c506e633b8e6e836b16346188c3a832b111c81941918052005c0f7418f8c42088c1a5825a831b302436c4105820a1b020c2c6251e2d060e31f86de83030d5447a41458b4a16a434386d505a104e61de8592826b15f491a4131841a0cb2082c1050d321a6c34a88230dbe0db45a3412587f63e5a091c3552181041608286410cd1041e1b6903c820b1a5c34d8959169d03b607680fb01fa267a076c9d701f22c32004c0091b4e366c1188da281d31b541c740e5a60200c40728db7025e336a072c123023232f2067c68f21a903361a990aa81970a641c740c38c4e18b425840b781d2226a053c0ff21761382051c3c907b623d204fc693261d026e31585a681230d5c16840638a2a465a02cc2a12381015631082230c2d014e223903a8073078c16840318122049409c8130803b0a1c889400f81aa011404a8f251f5100361a983928013002476782351d6d002611b82331d65001e65088b119462f6a002c4430c3e41ca001c2a9269900060018d4304d20002001c00101c606340008039193e000c6ab84ff1206356a001cd4f0006352c0c684f11aba098c0008481000a062447f40058002030c00e4003800200e464f8007001a042408388fe800300c40018d5700b6003c0028d4b04c600e464f80cd009a003424480011abe01e406082811a9a01cc004870d0c6e1bf42d590751e623552004c0010006355c02d8489001a357c03c80c1050e0022000cd5f000235646b080031aae1224018800f000a352c1318039193e0334026800d0cba16c404d8d7b001323246a940019ac200c40018d57001e00146a582630072327c06680531aa6002486b840b1abe23240004009800a003c6b080531aa600c46a58039193e03342d58009081623240c74009800a000c6ab800f1ac2014c6a980311a96098c01c8c9f019a3cf427880091a8613fc6ad8d5d032a357c20f800080a7000c6ab8489006200e40518c9e806300e464f8031220200c46a1803904d6327a018c0031aae016c01c8c9f001e00146a58007001a3144084810b05aa140427f8d5b1aba121423e8d611ab2357c14683a71f5e107c1408d4d1fce3e8c37c933320ea00c46aa82b123c63cc2001c003013e014a001c039193e003c06680051a96098c46680031abd014e00780051a96098c01c8c9f019a014c2d58d5f0dd2000a029c00f000a352c01c8c9f1abe16cc443880f1ab90016002800f050a3584082825f04fa35341418d53019a03b4029875b26dd014e03980cd0072327c02688c90fa5)) (q (ReplayFast.packedGroup 6 0xa492d432796d60d845b24247864e091a1d6c80b16e10c9e66b848d05f3143419a4247900a091c69342b1827e02140b74247810e001c1ee87d1077a08c412387d3178908c63409039075907fe74681ff17b62f4c19386970aea3bbc6be836d054a2cda0ffce8d0dca2f1c09f880f1a3a272a0dac64f1045021e04386d303fe06d42c285950a1a0ac20dac1ff0d4606d45cd8b63172e1c84190856515e106d652381ff05f20ef40da8231178906d60ff82f9077a06d43b08bc2836b06d404381ff05f20d841de83dd1ee63a34288813f00961ed43ed87230ab227121b0c3bd16d22dc45b692750e450be60ff8b6b053f2f04351883a83ff021c36786d303fe1aac2c286490b2a1b7c28682f883ff20140438d27000e0f741d7850d0fa20ef4746880106c207fc14f43af800e0f743e883bd1d1a091c5e2836196e204fc2ac89c8848f20b43fe41ff827e07ce37285591395021e043850d048e1a3490b844b075e0ac40f98b6317462e5c5ce8b9f0bb615d40ff8ab106c2180c8de43618db244c41a98af11376075407f836085631a34351868b0c9246346678f7483e7485c22583af003600b4351868d05622ea45b281ff09f22acc5d586d906a644c44de809915e607cc042813f18a50ac621a82b117822f145e1928f0e461f743d5845b00fe07fc55b8085138206c440842b1886a16e4158423197a63dcc288804b0f6a1f6c11891568b730ef47b98511244a012a158d21708960ebc00d86a30d1a07fc15884f98c0648fc82b885c85632ae436c913106a6270c68b80990e15091e40280870a1a335c043850d1002349c123800707ba12dc27c8b7117b62f4c5e682b10d2e15d47468ed3065635f227cc4b7048e001c1ee87d1077a3a3477a8ed3053e0cac09f84f90a0b1b945ea44f9992615d46be880f0b721b643018f00853f0ef45b98b6d07321c8c5b387dd0d5a49cc28242478c1a183c3038d27000e0f7425b824717b62f4c5e682b1073215d434b8c93177a35f414f918e848f001c1ee87d1077a324c7468ef51e0213e41238ec90b762db409f880f0db113e61de8c931e8d021e1ee808711d21fa40ff883f17362d8c5d18b9715622e745cf85db0aea13e491f826703aa03f41b0483f91d207fc41f8bc117522f145e1928f0ec31c8c3ee87b71ee614ac3b08bb4907f23a41ee883f10aa2d945d88bad156615d47b9852b174e12e434e923f15e60a8c0ea837490ab0ef452984f9896e3dcc288804b0f6a1ebc3ed87bb0e4614ac5dc86a312b22ccc37086a102064d5c27c8e290a76395241fc6a316d62eac41dd23f15f2159607e85649007193c8de47e9810e20144748802810f021c3f4868d0d463dd4892865103fe08923f4c805010e20043f488398d5645d2416c3bd0fa50c9e5b88bdb17a60c9c34b8d8a901f1b941a989ca90171b945b941cb8dca2722043c27f03961b3431080870d561a8c4018805974a1b945d148038fd220065e287fd8dca2f1a3f4c00707ba1f4c3e687e90ff71b945d847e9877a1f423e9ceff1df214ec74647d1979e1b945e641cb84fe0f743e98225039a072c32484310d1a1f423e9c1ff07ba3d1c33c86110c921f460038c9918da3274649853b17824a3c5d447cf844647a402a45518132228c02280f083a31544223805303a2151a3e6cbb324e22f3a304c54d0d0a19fc2a186090db91e864cc81d51385158e00991550ac51e7e6928bb28f2f192499845418ca21b7a118c1b514a5063630d933682a703fc4dd4151a11619dc340836b04621b8c1a3816d2336054c0a8854d0a86063468886250a811e5629b86ad21be215c4a447918c9225a219dc33b02b10a2e2bd828a826733a40998e36823b048408e8d0a8f1f079431592c48187030c14e478b8c521d7a3c4c61f0ebf155c89847498c4a0cf239fc3530e7d1d063a482d08d970244344873a8a67024434484e8863b1884309405b8ebe0b4202cc11b022630fa02bc52301f6173a009c01306223dac3908895062e21a2009c8710952004c44a86e51119004e02c887f00b21b2c299890b0026244402c805b063a237c081801300ae378c6db81b101f620e202dc90b0026244402d80570e8222e202cc53300260c7c19090fd0eb2244448588df00b222e2299c8710a663dca3c2c2a903251d8628b8f508ebf1a2469c475d8a9e430a3adc1650a621a0469c474d869a45c23a5c53908951d2634484ec8e8f1a3c3158f328e8b468c15f47438c6628623a0c0fd1b6e380427b8e068e7b0d5c39d87398d120b32394c627013d1c9e1de839885b30b6416b8e3e8c7318e476247258a2a3d42391c5750bb6164a0d6c1ad25651c7e3508bbe8e3b295454785df1529175634386830d1217549248f5683ef07dc171471ba6ae23b21e6c3cd1cd91c6607a80d28e2f1574277471381f60842388d1cb186a45e461e470f8a9a155426a470d8e1a4a7468a8a8c8e1b2a6c6848a548e170214000470987c60f7c31485d68dff2bfc37ec6e515f913f61b180ff09f91bee6198c27180648845f446f98872475a377cd870fb6206c72d46e98a5e1b262aa84ee8d7f3c2427646b5850a080a32ec68b09a61344017465386a20e4a030c351072d00d6239907c80670184019803500010ce60cf8339107518ee7ea86c0867b1a447f8419386d606261a3833c80a306240c98e36809f013c0288e3e8c73) (ReplayFast.packedGroup 6 0x15d424a9305260e00dc3718681158218c49ac90a9027a44bc5ec417d8026023c87392b71f5a05f2249c6e508c21f4451980110026256459b82a5123e12941d783b517a615d424a9307260a00dc34086e3157e4d648548631027a44bc5eb44619a4e11845294491a3a64a6a230c01107d61f443728ba50f9a1c34288854d08c225a43c8863117b2239473f84350966150a230c9590a9a1e521f5c54d0ac60d943408492877f1de49978178876b004c3558273260d082e0099319041623b21d7c0130cee19ec24884a5260d0dd6505863514910cbe1a99262864f15cc1068482853f1a0c34382ab03063d6424141f39a5a2712043c0131c46189431f829f1e8e129c24b8461260a07cc30840118022128c043429f8c7e4522146c0b101f6437211cc58525f5021e0088087053e2d945d5837515e62ea417e8ab303aa0a8c48786a30aae0eb45d384b9047226f409f80f905861d8c3b68777051a33d41978bad175e0d6c41c423983aa0a8c1a992bb064e2ebc10991b70ea61dec11c9017051217f217ec68d05f90dd65d486a306420d3c4ac86e116560d6c1d78ab3054a155c43f9349174e2ebc25c8374875f0d3c3468f18864f0d4c2af9348853f021c3908011010e0c9c519829f063e070c1888557075a282c8668a48875b004c2958d3e87332b5c8668b2c86eb1a842bb8213201d0cd609f80b1215e4de2193c0870d1a004417ec3511e310a7e91f808683ff3cf497d40879a4e1c3400887d1075a03d45e38bdb096e07fc57f82a3010e2b040ea82fd053e1b8217ec6950d562f542ba8374853f248c009836f04170dc4945408786a23c6433b8aff178e021c4e5879f0dc204fc1b8815918b107fe349834f12b22ce478c8ac1054a12dc2ab86d90c3e2f642bb821303fe0d6c81e8bbf060e14dc350820b0de6272c3d780b0841724e49758ed683ff0a94196820b0ef618c43fc88230e3d04c631d88170b1e4312043c08f010d03d63728a52810f06c44e84011948a291c008808719e20bf407a8a4b077a0a7c098914b166904c625b813103fd0bf65e08b6b179612dc21c8d2d12b22f24598857b054a1a7c3fc87f1247507fe6968bd0826315d4152869f238e203207acb69053e2dba008c08700222e6c5b18b971a5a06dc25b8b9d174a2e7c2ba85dd0d2e03d45d086f302622054318905716521b7434186ad173214543608311062a42dc57841b7854a256459441318ff21bcc3f887d524c2361c1068213039e031455840f5974a2e7c34b8b9d0aea12dc1198b29054a1fe43bd823316520a9431f87870dba0d6c33f81310905004604380f51a5a004201ec2a50d361fe2008c013149a004448a8ba9178e4a3c5e18399176a11e42578276802329341d781ff175e2ecc5d685dd0d2e004482b8b2b054a136c2bb84390ff2201c3f887db0bfe450c872820d1566073c062401180262ebc2bb84391212243c48686310c8a0bf494f844f076a0efc3f887f50fb21f8c3d590e50b7a16fc0db8327097213045d3801104ee1e6414d83eb0902116467b813f007a3b7a0ffc4b7066a2f645ea857703fe13e431885ad20ae4c9c59c8ac1054a37dc8a144f98aee10e494f87f112b22ce4152869f0ff107fe2bb84b7077a25840ff87d50d2a1abc37982a516710cd622184b7077a13e417e8e7f03fe18c428a86af0d5a0cd45dc44f9877a2f442ba8697073235f45dd82a5020e2cd21d7c3af148d136e25c8823174d0ebe11983bd096e0ebc5ea8b390aea0a9434f871d1af90ebe119861b0c7e0ebc221c5dd149d0ebe25b83bd066a2ccc152869b1afa15cc3088823086a2ee49128062866b0ef42ba8697073235f4152882316590cae2bb8439096e0ef437c9197101a1ed4195916e85fb10e447242478c3618fc17e41f38cfe060a07ac08716d62d945b48b73077a03d45b780f3077a0e642ee8b670d5a07fa07acb650c7e208c5b3839901e734b45b64087948a292c07a808701e628cc1238577053e243c19a81f3137a04fc1d784b921fa2e9a1d7c3031e2a18c43e48f7520ae1e041ad937916550cd65d88439175a3dcc454852b0fe22e9c25c869d064f1fe4152895916550a7e21c83bd1ee6144402587b50fe648e494f4247810e29420f9c01304e61a8c1a992bb0c5e4c0c0f940f5810e03cc5198bc117562f2c07a92210f921e0412386311eea415c1ad93791661091e91087c90f021a8c25b83030ce2480c19740f5827a04fc4e1835301e903ce4028d27010e0f7407986ab0fa2091c5e28bd70e1a07fe21c83bd03fd091e3fe8013010e0f7407987d1077a091c03c8711087209cc227865f0cb63b6c77d93850015091e1de8247087224bc4b042478dca2f620ffd23111c907ce95880a9260d03d62ac8d1c81e7001c07987d1077a03d45e28bd717b62f4c21c839911ca2ef4318882281eb1ff428284b7077a1c8c07a813d027e07cc0ff40f59d1a091c0ae8e5681e72dbc5b58b6916e22db421c83bd0c662392043c087053e1a8c34691bd11da4b640cf80f301ea056434583530c024aea14fc791100a349c043800702ba0f743e883bd1cae0a7c1de8bc517a6091c8ab429f82ba0ef472b8505077a1c8c3fe82478fba1edc25b804b0232137a043c0870d0a091c118829f0c920cd4221429f948a291c0438247064e12cc14f8a53077a3dcc28884db0f6a1f6c3918a4e86c3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217452548878d2215541a790d914a121a6109885d898a4d6423f813d086a0cc489490888f8b155442e8b29166a2cbc10984c508fe10d48f39088896736249c38ab7156a2af4553851d062e13149ac8d2d08fe04f455d84350bba1b0440b87790fde4de48ce929e807b1a448439363270e00f44348887137e2e645dd813f22861f1421c84b323cd221e15284b9110e04fc696888f0ceb15dc1098674911f2f4428e8317111b15d42ee9166911320543604887937622344e3487184263aba434c85d165a2ca459a883b827e12e43e2403d931a2ad45588abd154e04fc25c8f150aee00f43e140f386520044348879f0aaa421c5268aad136603cc57481d51a5a25645b68b23107620be150826e81e70044348879f0aaa421c5568d8916ce1a641a7818521b220bc5b18b6f0a3a02140798b691a5a11fc5b6843510d103ce43880f286530044348879f0aaa421c6c48a4d0946082c1a9878521b22564443888905460ca455b8bb5165e075418c925304de1d8c5e1876f11290ca6151938706520754447831524a609bc3b487630fe61dbc44d8577228610dc25c8b9891372eec5e8889591c23dda447cb2d16522cd425c888d9e22450a194c2a3270e2ad45588abd154e0c6425c85770872499c15a8eaf0f861dc429f83291eed222657a8a9f15e22bdc50c8ad70972450c2bb803d0fe1221e5b38aad16d22ba45b78b23097207542f34885887212e409f8f710a7d1e162aa8729069e082c0d8878502f21a0426487fc910701241ba471f8d320a8c2ba85dd0e3d21ee4708bb890ef49f423f487188721a6428e88698bba1b0440b87a508b11f163e291428ceb365c33a482190420fba3cfc0110eb61e7a42ec9591349215609e813f189a2f1a2cac5950d5607fa41fc31915ad20ee18c8ae8905f0c5c4ac8b22905b1aac84545618ac21b72164c6490591204e1aa84ed0e82132426381e303ba00ba164c2c90802335a407c199021d20361c286e090170e0c390480586da070c2dc48018cae1b8a3fed2d90dc109c635682708fd34ad430188228fc735040908e628fa300341cb87c986da0c8a3cfca530dca29523cccb730d7e3eda3c2d2ef1f621cea3c0c3230e7d1d8657f851d15e91d4e5e7851d176d1c8e28e8b988e3f35f41d984ee8e23192479046bf8d7e2bfa37cc0071dd91afe0ea8ac0835306a406080d720e105ee0cf819b270a11c40bd4153833e483a008c01106d623b40a98a46839b0a6c0e641538022054c37c89590d7e0c8a37cc36b1d820bfc902829b0356073235fc1510d7e0dac1a386931ce61be438881ab262a0e4a388c1570322000a37cc6271e66425a16ec47904ed07360d786e283971b9459b41538022489c1838011244e054c0e6870d0a6e072c07d8e1e839b155c91381cd0e1a099e29b8c9a82a71f4416e8011244e1c3435f83dd0a6e3bf470f83bd02a6099a35fd2270a6e41e20e5c1cb13950b76008922706d60d1c34989590f0a39cc29b830710ae1afc2ab8f17074e187c417870d1d963bc473182dd166e1b9459c46bf8022489c1b589590a6e0c1c73988570d7e1e141ee870d26d23bf47658ef11cc60ef416e8b288d7f2edc59881030e1a398a04bc0d5012d004e00986be8cbb004c32e45618026158200ec01300391bc60098d28868b004c1a240a38026028a0c0c0130301072600981c883f7004c0fd4269802609a2338c0131299196e009928483fb004c0fe4277802609da322c0131f5d18d600988d08c1f004c6d0400b8026002a300c0131a7d17fe00992c68bfb004c85145bf80264c1a2dec013243516ee009931a8b73004c98245ad80264c220d7c013035d163e0098f4286cf004c1b3457980264b0a2b2c0132519154e009928a8a0b004c47a44f980264ac2279c0132511136e009920a894f004c620449780263ac2249c013114d06a600981a888c3004c7af445780263ca2060c0130181111e0098f0e805f004c017437580263c221b2c0131e150d7e31f86dc86bb162c91e43019fd6294213fd2df0611027e316809e8443208c2458364839b0e9c1808146837b4d649568546836f1edc1084195802618fc6cf8447032a06f41af8221094e0d72008c011094606da0dec6250c7e111c0ca81bd039a19fc13f8182802306dc519801106ea2eac009890f0a9a34b44ac8bad165612bc24e8575054a4c1498384610dc61a0433b8baf0c6219849ac8f47027a44bc55943758026115c0db8a33002245542a684af093a4c1498386e30d02191c331866126b2150c7d691310ae20e54288831104c20dd2230c0131b3e4c5c3c34457802206dc105c01306a6154c8aa820b0db21994257849d260a24e21f5c6ad09e5082e00991550cf619dc43c909c836f004423081b722aa082a1ccc2f126ad0dd650580a712f106de2308a33002206dc52342e7a0be151a0dbc6a30dc20dc41ad83eb0a2225648aa854d075a46f45268375173206dc59484b502061a841cc8493137622b407d91510f5e1dbc3bb87bb0de60b9c19684fb0aea15e4378848110250e661888321219a2bc21bac95922aa15341d68399165a1c84190837487330ef435186e106e225648aa854d075a46f48cb87b50f52115c2a3905f0732124a22bc43508ad0e66188832106ea0e62249c01300161cfa230ca3300221f4423084930026256459c82a5124612941d783b517aa) (ReplayFast.packedGroup 6 0x1a3c4ac86bb255e13d211dc5ed110e29bc65f81cf0c5616841d98959145e0a8427e89850d1e4aba069cd2d01a61fec0698d2d0bda29ba069c6e501a634b4529414d8d1e18a478b40d38c8634b411d85ed0a3e15f4347895900f20d3c13581b10ab20cb40e781e103d228bc0a686ab04e61b641448629058e1a2c32e80d31e261ff21d1c629229d053654b82a923f247bc530813d029a0edc78f8a84865b1a3c4ac8079245a175c3148f4f11a2006c1d1839f0baa129a135c23b069e190c69685ed0afa1a3c4ac80790dfa073c0f08a2f0d5609cc14482c70d160d9413583ab099e115a144ca030dc2422c1ad85ad1482223c1cb82a5065a0a24825877c8dfb190c69685ed245a175c31488a3130a280c5308257810a03ec000423b8d76095c69686fd0dca237c1a98d2d04ae1aac321868f12b201e45eb8b37157e0c5446981b10ab23d6c0e788b92606470c84787690ec61d543bb823b16e20dac7c585bc8477084c67a823b027a01fc40848df9a5a095c32189590d6e1bfc27ac6ab0afa1b943478b3713920c5415080ff26a644f43b583b30f6e16847bc82110da62f1427a8bbc84af095c1a986430d1e256446985590db218a446cc85325dd234e355868f245a23441cf85d507492346384804725dd095e6968257241923360768000914f40f425285b884af25643218d2d0bda1af4355857d119a073c46891c30ed61edc12b88a7076e298212bc68f1cda0ecc12b804b1ea2278c4ef855709eb422c27a48d1935e095c1d983b71cda2cea466d22d0bae0ecc31488a3119a0a8489e80ff1309233655489af119a2cea467cfb125dd233604280ff000109962a68264836f4c4407f81b70ed5232628c851f17ed190e69686b70e190ffe32183ff0ba5231e0f081e906ea22aa2cec5550025138e347859d09c5140634285010db9230e1ac80ce878f0f1c73648bba672407c327844a8ca716ec0d98652917301140bf48b18afa3e5c1cf91fc907f20fc50548ad87aa39b2453c31901fa148c6ca489b8ab23d6a44ac88f0bda27cc52882131465223e7d98a02911b29ac2f08a6e911329bc28a8a7a910f17b428f8a6e90f7285c2f08a1a899b16942d48685099921de05d80a9053921a6071829c90bb217435b8d2f14a521762f685e515250dee1bd86d890ab0f6c72985a085db0bb4828430b87ce16a4750830a907f179450b47c580f2124c2fe85a0840b081495f91f089c7138c34547c3a35209623d0c18b25c216a2378d15300f2032e99386f101950de635783790dc11e7e28e852317ed1e66291851d17f11e162a686d88ee300b400d81ee8ec3132c43c442b8856110e221842b14991d3e07486668e3f1d749be8c4c8d7f0dd43454675a3d6284a32dc691098a1a2a326c49b095a03022f3c3b31ea117160008df31bbd165e36a866685e30a9c17882cc8b2b2edc28a8baa82ef005c04681768ac7148c28e8b068a0715342b1430fa5be0c3a266c6d309cd12ce266865a886f2ccc18a8afa82fb157c0be416b82d600ec0b743bf854a3ddc1df8770864f10d4830400d8362003204fc557013d082e325864d018107fe51989f3149629245288979148a07ce152803d84262212008c0110eb61e7c008803d064e1e7c00881f3007b00f45b98bcf0f3e004434885551b1225648438bbf16722b0415281ff13962154105834f15fe1afc21b877517aa15d42598bc7098a165c3c3877b19ea2f62259c2a50d4212e433a878717b110de57f86910aaa421c1ad83130f31082e42a8d89177e1554348818521b22e945ec8213110a0cc45e3877d0fe621da0ffc03d16e61e7c4ac8b39054a00446c48bbf0d421a442aa9087179e082c1a98785178e436457f86bf09720c4c5ec8fc30aee3f6a01ec03d0f3e00440ff8327a3da0dac76083470d22155436c815121b210cc19381cd12720ca6786850302ad0c9e1b583470bb24a4a0ffc0110f3e00f40f9c347032b189c1cd40f38f863c5201eca4d065203cc01e832712b200443cf843703e612cc152819503fe0a940ea8315057a09bc3b187771a5a2f445e18cf5098a17120ffca1910d22bda0cac6910aaa421c6c481ff0b2a065457a4595854a075418a826f0b2a2f0a0ffc61b0c7e1aac2c281ff08dd165626293590f0e04f43a741958aaa1a4486c908715ee13149ac81950f0e41ac7218af106f6021418b81031ad912ce6c4938715ae2cbc0ea90c91a5a1444599883f0bba18ea0f9c79f13321e844d282a3062a09bc0f944379b124e1c3488555210e2a7c4c68ab7154e0c548648d2d0a222aec2ee80f90b550c9e4ac8a4d065203cc01e80110d221e7c2aa90871b124e1c259871f064e10dc09f859509722bd45dd81d5062a4b5a2cac13f054a34b433a8a1917a2075418a826e886f26644df87a1138e12e42f3432781e61e7c52680111b120ca401e85550d22421c259871f054a4e1c2ca813f064e12e457a81d5062a09bc43d8fb6864f04fc0088d890f3e34b418b82a50ec2075421b83271dd11d863b0888d15f516563cf861b0c7e26644df87a1062a12e421b826f0ae616544e2471fa70e2b5c59682a303aa12e46968b330aea49fa259d387153e2ad455384b9062a34b455d85750bba1c7c8e28511111100f600886910f3e15548438d89069e4d8c0c290d9007a12cc3e282a50d2215548439363069e436425988870426)) (q (ReplayFast.packedGroup 6 0x10248ae83f691bf01e42d283c30a09140607d807907a607a42d485a50da615cc33f850111a229ec94b91510f5e1bcc84582a5148123462948560919b029c03c8870873b0c5c1ce483b821a132469c48118a5e4322392c523168504d60f4813487eb0fd42bc46b58dca286a2f0c72515b9172e4c285e11301140e41d85e1196508463558502807b08442f280a7102221ec37280a70422218c2f288d1014e084440885cb00f21ad42aa849f0d221adc46f8be70c5e0a846b9883b007a30cc2ee8c38907727a42ee89e6807b20ec2ee8c17159e309c01e8b8890772b4460e8c29185e20ec5c64211814e127c37285e5014e01e4466821110e221ea466c5e5014e01e4438888c8423029c2f288d100f21ad435e8e4311c226149a980ff0ed61edc1088acb17c6021446648e18bca13d235ac4990d6a1f0a46fc95916ae17745ad48d381fe0842468c0a700f20d442558499110e16e44388747112b4c4c1c94887814e179435b8079110d223e28e8b12910f050c438c4ab076920fe24586dc9023155429780790d5615823fdc6810ac1172e24f85ca8f8740f484d88228d6b12ac1fd903d104614a4805850687cf1a6434d8b4a81a70fec1f3857d01a61ad48ca476185422c922e5c54f08fe121c2e546ff8d361a5c5aa46fd86a2189c3e180c489b70d543c7414f869600ac00b85bd09b6087c0a780c08bab19f42ea46f18d0216fa35dc57b1c411ac62bd84390cb517f6152912e8bcb12a4053445b8dc241241b885ad09e5110e34b845a886f1a1c15582ad09264562180c02d003607bc168428d86320c5c503414b8ec2132c0a591cc84770d5c16941ff86e20dbc326414785560b42092d23306c9034e3588124814f034c42e80a701a6051c1ab8436828f110c06980a70bca051c0ff862312f208ec5228a510d3617f42bd89f3010a1aec1a7839b226248742a68a4b060212dc32d8a33086604f4146465b854a21c22fec443028e034c5228979014e17940ff86231576021435d834f073644c490e854d17860a3409e813f08662db20ffc1ff0887034c05385e508860d5c32d45e58856079465f86870245110e22180a70aaa17f4311913088b71a6434d8b488887051c2fe86230bca029c069921d13fe260452e86bb15220edc04291310a9a2a0421c804b2446116a0a3c6250ebe029e069885d01a620fc0a380a71c3a1bc20ffc0d30885051e0538691028e189c1df4147828e1bf40ff89f28dfb051c4bc41ff8de2128c37f87fb0c4602140538555028e1a446c48d730dfa07fa3fdc14714891bfe0a3823a8de31bc42ee814714991bc60a380d3149d051e069883f01a6217405381471c3a17f20a3c9590d6e051c19186f0828f034c05385fd028e128c31182a10aaa179434880d3152227fc4c08a5d010a35cc6c48a3d14ee084c4428a810dfb13149ac813d1ec5051e2f289591455029e069885d028e1bf405344378ab21bfa053c0d3086e029c90e443781a620fa053c0a7086e08ec15083150d2e01e44bc8a5126a615ec3b186f3095e12d416e8a48886f029c2fe80d312b22ccc21b89c505424d4c3b587b70d7603fc3aa8f7907662f0c25191590ef7153428047738f860952053c0d3014e21723aac0ff2279029e0a380d3014e1bf61ac865b8ab221342fec0d30855029e41f921d0bca256451582a1062a147c2f289810cb6029a0a3c6bb01a620fc069885d0bfa051c069921d12b2034c2fe86fd0eaa177411d8a4d0c461a3c18a83471ae606144bc854d148a4d4c52583010ec612dc7b692148eab2ccc21b8bad138a03fc9a9876b0f6e489c0a882111ef2304237ec6bb01a620fc069885d0bfa034c37e8559069a1bfe426842a8dfb1bf4069921c8dfb17942fe80d312b228ac18a82a10cb519761b383928cb7179421589810d1e188c07f913d076e35cc2ab8a5c8a0319fc28045fd8d76034c42e842b0bda034c41f865b04760a8418a842b10ba188c90e807912f203fc9a9913d0ed60ecc3db922922b23de483f86850cfe17f482480450002128c5229107010a099455b465b81a620fc90e885d085625642f28a2b014e26042f6c5591c2d029e18a8a3d0a3e029c1db84a314b908ee4ac8a2083970d541cd40d3839608ec4ac857d01a60f9c03c8de506ea18ac97986911b121aac139868b08021752253c691077f15547a343aba3fa100405f820283ef07841ba41cb83ee2564696801101a61a4403c81cb0aba0d4c35e8d890db20efc1d581e903c2167c00943bf8dca1aac35b86ff21162ef40d88b3706a61adc5b883bf06b613f21d5c0790aca48b2144c55d1d6a14cc27484c908ad072e06981f71a5a0044135857d03961b945eb8ba313921aac1398d89105a0a245de889516e22f141528884839707dc4ac8d2d039508ee00881f783ee034c2aa8691229a08ea144c555075507de416828912b217b4696866901a6155434884a706a606c490c857d1b1228bc44a8a4114f63ad40bc82a5062e040c09e83310d561dec8fe877303ed190e1b881a889fb0c8c06644f592b228ba253cd2d0512034c2aa85ed12b208ec2be8a2f152e298444a8a41130a0a9435582731b1229ec4428a85075706f432d832d86721b82144cd2d0bda17ac0698a8d04d715f4456423b9a5a17b42f58a8c81a7190c2be8d2d01a6330c906823b148e190c2be8d2d01a6330c906823b0c56) (ReplayFast.packedGroup 6 0xd3c3498467002200c410383dd0c4a11ac898420785b600c40cc9345069e051c1678407040e14dc1838693060219847994207840e1c543ba4407818a1c1499342d7860e14dc00886930cc640b416b8301a2ee122420385cd060102de35f80b6859f0c8416746659f9e1c541c942a793fa28044b9888d13ed06660c582db00620d3c349846705b6239423992ab060e1a4c1a78031054e0664163830122ee0042180d0150912101c8c38300833301240cc84678c463cca153c47325560c1c018834f0d2623c431186250cc2199416683dd0e9e1a2434182a719ce00442e6846691e30b6c1a786931e65239616d8031069e1a4c3138f32835f06cc0d742db85b60c8429b830711ca0d3c1c988e98732331a472c2db07024c5401842db8d7e045a065ce2301950b5e23583dc826704cc16b8ee11c950b5e16d82d71c9d04ce71e8ec2823b04740994031806202242ed48598d7e1f8c77642cfa3aa0b3a239d23f0a6d066694083e281131b9454b403183322d7c01886b7060e14dc1a7818b00d201ac0018147002e02ac05480d901b608b40aa80af04a6366404444678dda45da0ccc0310d6e0c1c01e85371a824d8c088ce1f022a066204dc46d0ebd00d604d862b1e8e119c0238473006a376482880ab022108463728b3a806321641088311069e14dc35f88c700611afe1a78f7d0d7d22f611e922e90b346ec108451b8ade0e5a273c04905a500e610888bd066e00e222bc91b22f50cde28d8a7c8073084445e8555069e00e419b87410bee15541a7913109de13b42b78681098e1324409845709cd17de18d8d0d05c1139e31784a5092a139a092c6850d020492273c4e707021b82273c70b07250cde19b84e707920f6c28244e78636384c08684250aaa1c34898846d0c5e11a42ea86ab09e911a653e8a3108d2040c72e43378aaa0cdc2cf9130866f0cdc2aa831b0e1a44c42369385021e11fc53e8a311192040c730446994fa0fa454a442981c641721ebc4ed08521a043428405080247f405f889e84830e0c37040c383164b843a040398aaa0d3c8988039202a122421284c709ce15bc1cb839101c609e40614039869e231c2aa91310d260f5c8bb856f072e0e440718279053a00e412080370e1a3b4424584871dd617dc42c43d78aaa44c423483d70e1a237e7768da90ade233601d8e9c87af0d3c2cf83c907b60b3c8228f3f10a215e21e2c3c507ad141618d834f0a0a000c17048c783160b4a19ec629067922f629892aa8f1f443c8de4211842214449558306842348fc1088a54889f2ff40818b448423231c91f8537069e1e3c18d88bd04e61aac10888d114e223340a6844f11be2386518810314f9237e4648e5e919b342473188df0206233246fc9b1111a2d62468d3570dc123265318439150d22f629b8a711192066453e8103117a26c2466c9e1111a30623c7c8c7247e14dc46682730d5623449b1878e91a33424776478fa1160d3c3c781c30b7e06cc0718396919b3bb4464c5e31529231e91f8a9a917b236c3da87e5051628aa446c0fb111906f62a681bc911b0eec8cf8964904f09ec32b45dba47e2a622e7c0fb02cf176c2ba85ce802738340b383d50ab618a475a917d008a004c6eb88268ce3279c09f8c268bff43cc33885fe910f15342b8425b80f601dc12d486f8c4e01ec43747519d021f7a2cad0910dc5111636b86d526490f4e75a874107b614121e1c8c90b290b2e0f2875106aa111416583c307a615e243dc6ab02470cb434540a387aa1d7201cc0a30ea2079401c81231d6a0f6c2bc43d18dd20f440ee805a87af0f5c1664805895200421bfc68f06b218ac814423b8e7a0dfc1e4823a8f9f01ac5af925c84ab15744264111822209523ccc0fb13d51cee2ac87188e6f03ec07e89988e3b0a8493441999cc6043c9b3819903f7387c6a081271d5500e61aa88bd03f6026c343803887af1a241eb47198d5a23420a7c023029d1c2e1b58804885710ac38e4269804a09a224bc2fb092d15962b280a6865b1a0c19640a786fe029a144c37f051116061898db88677067c19d453386961f3a1e3c55d0a650b9635682e485f716041e340ef85f603ba0e3c1c70c2507f634981fc84d3006413440b58c4202d22dec7990e6d028e3a880a283f71d440fd458fa41216f2145c69d051508ee2c7823a8d7f043415690b68d7b15dc35e456586fe159235ec4b52652499235cc6290b45052e83091930295172e3728888865b1a2419693588a0302f438f442f8d5610ba27ac6930072494223ac3d1115510be33886be8813045473143d787ae15e21e8c3d106ea3fa216fc6d30e321a2a0fbc5d5059900f6372803c814f1b2c39d81e903ed00f6053803d05be14bc83c43f78a5e157429986e903624bbc4679131011611d216fc2df110d0ea618b8a2e85bf00f446682de86cb00b41d4836485bf1af42f280a7111a13d416f887b20f20a848e0852914f50b7e05383530ab23d7406780a711b20514217907881330d4c4299070807b029c03c803d110e02641e788c7028902662f280a700f2026443885ca8133179427a88870d721af446680a7007a1e2c1a785e5111a03ec4ac80790a0202640a388df07ee19fc53d915102061ebc49f876f05bd02662f28a61111a03ec01e81e501321c2c50142df8206422c370835b07de0b7c2d98b8c87ef14a441187c3207a))) (q (q (ReplayFast.packedGroup 6 0x9844bf897b130644544be4219895e127437e83672591072e2908a70828f15f4061412599da261a05cc2f519da10440b080010172058c6e840c39b8212cc01740b99bce10446f4403581721e2c05c831b00620d3c3498ea11b120b440018145028e1a0c34382ad006a4b6c2d188a30da606ec1158d8907260d6c7c983392642088428880c3194e09b408a811b0b89030e4fd89f712e627bc19a89f081730c8405c870d024a027c3af878900620d3c6c48003028e11c4008822b0012030c1534125864202e4386831b00620d3c092852705a20ab40e5900107ba098469a8e57022a38420e5c3dd07263e4c01cc261007106ee1c1903c824b02e418d8031069e0b4415681bb0366400410c84b08173128c1a780b9028e0c8418d80310d260aec0e58511000607642b7840704560f7433282cf07fa09842158124859f101c11583dd072619941ad8261024a10ac2f283ff130e28c45218a71089a0cd48308a8683b3186c19941cb869e0c6c01882d1055a06ec800934a83770e4c7c9934a81874aa406141259a6a3af476e81d91da5030e2908ac881733624018409180560f8a01ccea322d634d2018d23f007200c41a78693012206c48a385590e7e14dc39e817f09ce226c1e290e8812300c4048809ba5de1a4c238889a812300c401c85370aba17dc1a786930122029c1e9859f205102461a78031007214dc2ae81b102f24bbc2fb86931136026c023842721d200340a98091049e4a0a048c5370122000c23f90f681371574365881310a501ae03583dd01721e341e3888309d101ae2ae855f07b900e683c8031869e00c401c8555018500e6018834f007201ac04d84e5109a00c4035809b09ca049401c84a30e524a0a04dc06b024a012401c8031069e026c27484c70e9221341f0412580d600e41a7812505a20b3c34192a2824b00c41a7805a80d700e403585f7063600c41a786930396155486c83d709da13bc09281ba83fb1274257856f205a19720ddc49d095e15bc0f7409b8aaa00c201cc039013606ec0f08010813700e40dd81e1013600c43648031037601ac18d8321007207842aa83d70e1a15bc27681250a2200a4086831108d2110c360830103fa0bc6665932b19d1026e04d878c85af12540f7c5b9112906ee0358039003200b4282403980720b5c0084039806201ac0dd85f7073e01241ba8d3905ae06ec1cf804900d607bc16383210e1a0ecc1888511059e18b431084f500721a5436082f100620e7c03585f70376012416b82cf058e07bc31693750d2610ba1cfc06b03760e7c950831b1c26043419082d70e1a0ecc188819707910e7e035831b069e0e7c00d82d10d061a1c1d585d4873f0d3c03585f71c2606ec18d802f073e175416843c988d20c0422186c08603206c3cd88170fae0c048ab83378dca2a4a180ca891e0a29d2178c81b0fca205c3eb82f122ae258454842f195122a3453a828b15150b5e0dd803100d60f241ed85f70a0a167c1ba8d39059f00c4272913083ef10d449841bb8376072e1a780310aaa1d020ddc06b0bee00c42ce8017003606ec275870f09dd06ee0358321006217dc2ce81e90e1a0c6c00b810d03c601142aa913107ae13b434081251ece072c0fb85f5002215bc36e8605059e07f46898ccb195e34846858d1f03761c1a167ce571c22044c75141fd8822397470c81131d4d07de03580310aaa13b434091310bee036431741cb80d600c42fb859d03c6072c3c48428839701ac1c0831b006215541eb84ed024a1a0483786de807301ac18880390bb501ae1a788c700d50666349812d8c420efa035c06b016f0d3c16940af853a0dbc1c8406b80d600c41a780af00924d8c07480b700d600c40578555250611b489840af806215541a780ae81d334340e140d9894a12542df40b787920362035c34f05a6032c018806b03ca0d3c34983e508560efc12580e90022065c05b812d05e220ea0cbc525066d04b63f186f882231b941d440d98af20b32065c0cb22a501ae0f181dd03ca00c41a780d900d618b405c937507c20dd40fe839f03ed0366018834f00d61b4c05740b7869e146a057c73909d901ae0e58031814200c4057818d015e01ac167834f00623a849a28299028e3f3c16b406b80620d3c34980af21b215b41a780b700d60e5c1c98537060e23a205bc031015e02dc1c08786816f02bc018863f015e00c430d834f016e481488540b78c261a1c16640af816e14dc057830700623a843869345022102de16780af815e1a4c06c91ad00624d8c05b8537060e066430e8d73025a065c23d8c090f123d3a06cc0af05520364180834f06d60e4a180c381031207d6071802081b3481405740b7864246b2057c031015e07840f2857f0c3a036411282810c221e2449340afa47e02bc183831b03e902be05b8031069e0c0426d81e10afe18741f780af01b10fbe06f92f8860348fc18385370e1a2162103c281044902de91f8031069e02dc18d820703c2079406c92e51eb20e4a06cc47b0c3a15fc1a7869301b1081e18381f58a6e066638681118222350206cd01f03ea20a205bc473016d02be7ac838e80d70d3c1908396806300c40cc820716be10f41a78147268a231c035831106420b4400180a90536036429b830720ca08ac1c980af1b320d6c4ca8989131e262c2f2869b05b71b0437b83ee840f066400182db0062) (ReplayFast.packedGroup 6 0x2dc155868908ea078422181c8806f02dc196803702ee00dc05b80a3053e050c156810d1c860642058ca63152a29c42e78986806f00c42548037038600c405b82ab0d1211d419680b0806f110c0e18031016e0aac3448475069e028c341829f028600dc0c086e106de0dc407785ad072e237401c418182860c443728a61030229bc2488a8c81471e2c05180b7065a05dc0e180b700621a2415682ab092622ac19680a3086e02c2051c0b703860ab401882ab092611ea009c0a300250996566808517c902c608880b083f7454418083bd17c907ce2ed88e1140a290c1098e448393396c40b88150dca2a3454b8a6f0d7a29ea0c8c8e114c62814305898682ef28145438a99130e29f45188a4303e6298a05bc12510a202dc1a782d10d2605dc0c887850392078c31781550942129437893588393072430386030dba1b8c31b81e986e205520e4c54d04ca0b9c34083710dc105de42880b7069e0b440e483a3069e1a4c2a6878526b2150c30e81e302b70554015886a816f00c425480b6824b12a401840e988f600f205bc031093e0d3c166831105a2073c0fd80e9028606440ad91b5016e46d409240b783c2110c36086e5016e205c17881770f620ce407d813f17ba09b456340e983f60d3c16682d106221e2c8da80e9016204920f1c0bb017a0dc440040b1816207863728180816300f422186c1102e1ec43e086e503c60ce40f080b113d610e44e641e1981610e45ee40e983f60d3c16683110f160b448da81e903c200c430e83350ca2442445d901f005610d4086815b0f8a0d9c0c086e501d2145c53e4367a36a0d9c092c125130d0d9e22186c1102e1ec43e086e503c70ce40f18bfb0162277a0f1c4b903c614fc09f89848673304c5ff871313c50cd699c8f590dc507ee018855503f63fa2195c6a106550c6e3df88da8603476c26f412182424dd4132411d823a1f3217bc6170c22194488442f591760e8480f42f193c6275c4e6924f13cd0b965c78b7716fa2e2c4dc85cf17290b3e5648bdf010a27620b0c16105ee00020fec24706be07f433f8482854f000465281151ac909b60428d84827312dc09c4225844a3d642a042638c2618542c5844a84af05640cf86e084a333646f08cfd022a38b2114c3a51b05088635b85250ea508665f68c1d00c6301a0fec18d25ca00b411441fb8a5e1fea0f1cb7b02ee13720e8c609215207447ff41cb8c3e3c5a09cc3bd223e04e20ddc879018106064448c0c82ef26dc07d8b7a809f013c1784153895e3fe2090c4510a021e9a08ec11d180a0edc1dd8bea823b0ee41dd8bde821322cc109890481d327645be8ac917be30042278085027e358a05bc6e5016e301c5fd8b4318062dec5ff857521ca0a9493640b7a52e13743da87b70fb6207472d809b062e2d5a04dc59921ca0ef45f64039823a34ac74e811b1c9900de341903880630284018403584a60974310841280634d8c1a7803500720e5c01b809b006206cc16e4039806e00c414c829b01d20b7201bc035006221fc1a780b70072027c0f2870d02120e5c0d5803702a60f741308e571dca048469a41538a4e130a084c0310072027c14b8152807300d4018834f01d200e41c78397035600dc16686890d06143c17285ac80730d3c01a82cd055a00e413c8385053a02a4084811682a712c42458822816f00d405b414b8a4e0e1a04dc34f1a1a3d240e1408b8dca2612035c6e5140500de9868108806b00dc04d8034806f00dc01a834f0d26226c03592ef049a10a2035c5592059014670f84091a8100de01b8035063600c41a7869303621564006889b02f2230c0a9861d11b2000c1688683029643da01bc035006200dc028806a806f00d40dd8031001a15640d885f7069e1a4c19981cb03c607ec31792ef011605dc1288465006e0604168868709120ec20fdd3850ab206c4018834f0c4223643f492dd02f1078e01a81b10bdd072e01885f7039506ee01880350bee1564300412594e2281412b8a6280a3149c1ee4035806a0e0401cd03d006100d609280390f160d3c01a8392809f06ec2964035807200d42fb8321063600c41a786931f1e06143af809f0e1a00440c88f93009e13c4252849508c60d9c830815b05e2017c0dd8ead1d223a547548e7500a2098c23e41bb824e371a0a3d1771236106422b4039807204960dd8030807300d401c869300620b1c0f485f703c2051c09281cb03b3208c24587c2839712bc16e41259b1215fc30e90bd231d00e619085f7069e0e4c0ec8125006a077410c870d063600c46c4801107ba073c8d081cb0a2200e427f8857264202e411041cb806a0c6c1908031069e0e4c2fb81d9024a077410c80110e1a078c163869303963e4c8ae802b1b120f740fd8457209a171c41141cb9b12072a092c1d9006a00c41a78393039e17dc190869303221dc48da8f9304da04943178332824b0ccc36985110726362443581fd20c2004496c80390bca049420e83dd1532088446481611c1d00e61ee803884db0d3c1c9803503223e4c0188d890642072e00881cb198d076601a803106360d3c1c982c70bee1a4c0ec81dd03c61884199826d054e3e4c8ae802b209a42b48c742a79e76141c91e904c84db161406141d9806a1dc43498031069e0e4c19081911f2607646c483dd0e1a00e20e5c525039507660ec861b0cce18f420185068443)) (q (ReplayFast.packedGroup 6 0x12a138c04b0ab21a3c8a686e5009609c40ae869b0d82205c11581770d6e286c54b829f83620d4c3bc855902f204f45018cf513aa2902138c61d03fe012a11ec2710b7d029e053823c85130c8c75c41ff86a607fa136c51120f108f6214878084771e7491042378dca2c0a115c5ed009507fe3479028812f1b94586404b83e6025c0258a23045612a40ff422b83fe08ac750809722ca08da115c22b03fe48ac04b804b168225ec0ae86c1102e1d942c0422b812e012c0bb8a0e8097012c28a851f1d4208ec0ff9165095208ac59640c581fe08f2025c04b047607fc915815d018a0ecc914423d8cd63e7436040c5818a205c360866d0d2e1d544d540c58f620d8c4bb404b847607fc0bb804b0a3e12a456b404b82ee08ec56c8ea1143207fc4cb815d02ee48ac57186970d82205c3f7857b0c461a3c0258a9d06a203143c2820d22822b7a025c15d02ee48ac57186970d82205c3d887a5116a012c56b84ad24520b741d985e080970edc7a9804b23622b741938ade847708ec11e817712e908f6750817704761a6c0ff916502ba08f436088170f6212a45068a0b076e03ec2704245893a07ba11ec1770a3e1454254822b15e908ee750869b03fe025c8b2815d04761b0440b87650e3908ee25482378d6e0c1c115d2271046191c112822d0189089681e8479095e1c2a0ffc09702ee057437281ff16862b944d781e581fe19a439286c1102e1d943d881e483ff025c3728a6f02ee1b9450d86e5130a1a6c0ae93530eda207c29186c083c31b940f041fd81fe49ec9a941fb94de4d4c4c241f586460e5a04bc097079e14bc26640978aaa025c067c351019d025e04b81f382ee0a320f0d17f1435025e0f980970dca05dc0ae81e102ee188c347855502ba1adc191904f245223346d441f382ee057435b832303ea228c0f988de83eb15540fa8445109906be0d581ae83eb1b940bb815d03c3294c5178a1b130a149407c81e083e736a475c8ed9046e3e1a0f2cdab057e3dbc5a141e185420c5415f8f7f1cb5072e292851d1779071e1a58223038d063e36b825c816b02d4023818e8333424c19882a515c90646893923682ef1adc064415d9d4200f20a3cb7708722e1a09ac225045504a6011802709a904966f6803e8223154c1bb86e082033e647fa825881934d8c00140b1802241340a3403789161b8a001c0370552064c1b583490162000c122823d07261a4c1a48f32816300dc1548193000602c4917836b0f0e0aa40fa8192816300dc001836b06920e4c2ec81b306d63434058803f0dc5000e0018036816316543d6403f8ca2193c0604037807e4554058803f22aa0444064803706ae00c40d884ab093207ba064c037007e0d5c3498621219d00fe01b8693007e3c9c064403f807e00c401b86931136451c39d8101022218ac3108124822300dc064c03106ae029e8a381b110e212ac254849903de1c2c00686e30ca20a7201fc03f093e00c201fc031006e451c438803702021a4c01891470e76029c372803f0192044201fc0a7007e050c0fe803c807f00dc2ac81b106ae4bbc0bc803f02ba013a088ca8d03322982080c3f70061029e01880370d2604043558cc30afa04d40e181110d160d94349868b014e0d5c44d817705be1352080c03710a205dc01883f70d26226c30e86230c56040419b81e10886072c0948191088601ac3728a970d622a120e5ca6d13ee288c5338a650af610e425c865a814f159411d8289014e0b1c2714125948629f45388a8f0a2e04920e4c36f0ca900de01b885102ed0606411903d050e0dc42234177a07a0dc44118287088e00c2044c435203d00de01b8d2d0111049654c8a3114fa29c4543832b14c502de262877b10f502260448037006222644384089806e00c4044809fa2aa21c2044c1250b9602dc04f80370f22330c092803d0dca0f9c1d48e5b102e1ec43e0808902ee07940c08577056a4a5c94c83388303302c61587991ef1049601b803110e20b84018852f0d562344438886d073a21f2088c13507ea175205bc037038602c64388030814706cc1da4089971219c437d4037824a00da02bca6d1516297c548872714f100de05b80b1006e028c54c8a951462290c53e8a71130e15ec15284b50de61ebc46d4037825200dc04f80b1016e022401e8443006207240c081370aee03bc088898100ae2972088c111096a1b9453d4111862e04420c0c18114750726044803d06aa1a4c31582cb0f0a0c4408080ef0322044419b4191896e4a52088c57b056a1b9440b88891cb503be3728a6e816f00dc4288355006214bc1e840b1806e0d5434986210f0a03bc01b83550d26072c08881910062214405b814303922a3c0588b4516ba26c45b08b3d0be2173a058c0a323b20a9405885bd0aea1bcc6be87af14e213640fd40b181622a6a0e4cb8316fa145c172419182221a4c01b8355039603bc0188851016e07240c841e583ca124410841e58dca2d0a0e4c1c903c31b9453041c98dca06665378a7b0e4e2a4a0c8c851006202dc09b4181946e28f451c8727146905de36086e5102e2dec8e98b74822300dc0f28ea081df066401b40b783fe1e1a051c0a3169a1a745ae40a38d3e1a8460f4037869e028c34980b7006e1e240c280ef055a04340a182ab045607ca077c693069e00dc0c2811101461a4c1a78037030a050c3c480310386) (ReplayFast.packedGroup 6 0xb44565419983aa1b9405b826f0f222e344f482d11839027e04d81211432362404f86e5111d027e34880630ab6187c6b981d11b12484472d88170ef21f04372809f15da2b945898b19097204fc15a853f033215cc17241218136018c10c834704fa04841b5920904e207844c880c51589048613e809b00c6048437288a112d909f610c8063143209c61a38557201208de33b908a8433026c03181c30432089609081e10dca2b1c06289928243018c2ab82b3102e19a409086c08433070c04d8063143208460e881e581e607862ab81218a2218042e540f38dca396c5868b19102e12dc3d880ed09b9027e372899e8137128c031c58d02ee018a035c02b02ad018e03585eb007a018c0f986b701362fbc04f8010813717ac2ee803d03da4c9c254863d173d01ae04d806300d603cc09081f3039e084415086e510922fc2079c79100d6026c03180f302430c5410840f383e6073c10882a104de1b945f6409b80c608dc035c1f30d6e01ac0f6406381e6018c0f986b703da01ac0f0406380c609f40f981cf0dca1adc04d86910aaa07b4096832b1e8e092c1788121016e09bc4248c39044a1aac90140b785461d8204dc1f3039e1b940f680b70cd209c404d81e50542470c42487690eda1f6c40f85990d820ef460586490f2e08620f2c1e51685026e6038b5b0ea2026a138c6e504de439415087dd0fbe2d0c3db876d077a09c20cac351032909f60f981ed0dca1adc0358a1a80c7018c2f5803d0522004404f850280c725d418c897500c607cc0e7827d06160a8434d91c310921db440f8d8905be1b0213ec1cf1b1226a434c82f9135a361c3ed881b0a3a1b02031c31903e6073c03191c30dca1da43ed8599077a0a0c25489d680c7269c1de827d0b32268c3ee92270f6e018c4d4432b8d22155484381ec861707cc17cc12d03d90a7e342829e85cb10d4106861685c30de4357803f0db90b4607c851d0d3216aa091c691098a1dec09142cd8a721432165c6b700050a4602b803c83e725640f9409f9072335c246809f06d60be2144c2ad1c0907ce0f9800885071634168417d86b205f2123c0a50ca50916315830a83fb0a0c19d400f9b7a003a004c9590011029e06483228013012c0798009014e07f41228381191a4bbc126889a848b012c07980090d6e03243c041fd809603cc00486b702e7032427e40a78d6e012c079800902e60d4c06480a6831b46ac36e417392b2012c0798009228e06c42ac83530d6e03240b982450dc606341b8827303f90916320818c83fb0c8c279418da28e06c41a984af048905ce86c87870cee0dc482482e081e71adc01e80570f22050a02bc247031a0a5414d864506e21e1a004c95902e60024025813700ae0a243728a2f1482261453081fd025a36240908a9714f62a142bb84b9027e499c07941fd930a29bc0fd83bd0ed207f43ed866f0b250a2602b835106d6489c0a8816d0dc618c43728a85145e298453d8a970aee3882112c9eb17223efc6154219825a208c371835b05120a8c7e1826f0ec61dac3bb87b7202e159c10c416d844605b20b9c959001202de35b806b9c46032499381af259d00264ac82e50596002411286ab02e60a4434880b704ae01ac0ea86e5148226145308a85010a04fc7218d70852301ac0ea86e514de29041488a6085132e0428a8b7a844b0024172832b02e7002402bc6b701921ad2004cd2d0596002416d82e50d6e03240b9835b00ae362411281d524be0cc41378a90844b27c44f789f910420b3202bc2cb00120b6c172804b044a0a240ea925f0662015a16dc2a10546287a144c9f113f225cc0db89f682e7002402582cb05ca1adc064903d0f0e1b8c144863103aa05cc4f88a0113f227d42bb81b70b9227dc09091ea80130b2c17286b70192282450680090d6e0324503869b06b60cb46c48a110a3a0b6a196c6b70192281c34d8a0f0922089419640098d6e032416589ed0f0e0022144c6b701920a22198c787031a0e0475c40099c861b8c790931500110cb635b80c90ac50b2e17286b701920dac165832710721ad4195c6e5140628bc54981d5105d0b9602582e5026d0c9e1a3836b02a210cc178887702ae00a400b802b2402163a172c9591a5a1adc02582e505960c9c4fe8a3b14b62a2c4bf82a304260cac6c48a75110a048453f432b92fe29a411281b714e90c9e35b804b05ca0b2c0648aa11602266c50c8ae115d6084c15283271b122c444428121162d0c9e02586b705ca0b2c0648aeb15c20a9450c8b1d0af61bfc584830f044a2c42187c515096a459a165c0c9068e0dac760895905e2073405e832305950bc6064832305fd0b9602581370c7e186c41182e505e20c3c1cd859706fa4c52187c04b061e25fc53a81b714d10c3e4da8b7916fe145406242f18d6e012c0648a1485cb0dac3c342e188c206320ddd1470ab24d540dd41218aaa131440881210eb904b6348812c85bf14744ee42d187720042166c97313da3a244f742cb9b920e440d58460850f0a1c1c942c79cf23672156c6e501d90aae157830f067d0aa608a8e32853f08c4308427181fe1d12136c5370ae1012e4ac804a84ab0d4c867422b8a4a1c8a025c177009608ac0f0404b8dca09c4025826d06a60954517427180961a3c2ac914d04da012c750822b02ee05743728a2d0d6e2b943928e5b053e205a136c27104da)))) (q (q (q (ReplayFast.packedGroup 6 0x3d5434786870cfe4144023804f0cb2058c09384170fd60a9a0b1c62304b2054c2c1857d009e058c2d985af0456044c1028cfa845733ac95f8cd482c700e4254867f006201347aa84a30d1e1a1c8288f4f0afa0964311825f25961ff497e4033807243f4254867f0d8e01347aa84a30d1e1a1c82880471e9e15f40ed824308a21adc0a982590b1a052c019804e82973e4c47640339b1e19640a58163082e00cc38085f282c73a9408d8e5882973414662811319c5013601c86230d1e168433f86c50d8e15a41bd88ec8077454483683b7149100e62f680390076090c25188c9153100ee31184a3048647cc01c80c902a609640b1803b02961524662403b8c46128c12191f300720324254803b0a920c1c115403b82a6188c251824323e6058c12c8d05009a12bc01c84a90d1e15549798855202a024c69b8cad061e103c01d8d30861f272c5d28085077e2b02115c5371c35058e31184a3048647cc146825902c63a640938e0282c712a402f404d8952013402fc95904dd01360a9828d04b234ac74e81271c1100e601c80c904b20c648a94039893a0964251804b0d1e188c121803d113646d425789591a5a0c3c064828d09521c2c3708dc9207a1a0c33f8695032616841d981ef0dae15c428885370d82017c40b881b0eca1e943cd80391f8a058c210804d0845058e02581cf007a2924115845d02c626948f2899880bf37bc01d8000807325640a98243007a032412c8323007101369ab804d00be049c6c98ead1d263a7c73a81630902258a0ebc2a103ad0cae96985a282a712a40a9806524510c9e064831992b20c8a152c2a515cd08ae5d28af116c608ac34c863a828f051c5c9425984b20e2c18c425984b20e2418cc68f08cd096617f8259035e256442842598c461a3c3a7856d2675090e25184a9063215fc3118ea10b420964414839b0486120a18cc63f0ead0c5e1b490d2861f06fc6c841a58a9200020b1c857101e06946ed81631bdd0a3618791bb12b20c5c1468a30862f46ec064430fa3760c4c18b830b8192287217cc7391fd10ade6e285b31b6106ee07d80f915b5015634081ba805f15fc02a81df03ce0adc224802e809324dc2eb83f30092404a138c85704e10bc62ab81f2815f1b5405781e085cb0a8c3f342df815609ec6df42d998c61b62045c959011628a216bc02b26ea1d7422542d192f603e4507421f8cfe1b720a7c14f0182055c10f8d188597344429942b5864631e2044c20d011214fa159c84101de1522157c2af133203ec57942af8e6e03e44de42a5936203fc5a2429192b203ba142ccef05b218e2141cb6101162d5a13fc1ed02823202135c8b903d5088e43b8ef283ff0d4c10c41c78062282c4ac8313144103c630e81fe816b3dec7e440538c5615fc430822301e2071c02980b4817f15f435291fd113e02fc14284011e99091e054824683230abc0c882aa84031acc2be82fb04d639b41ec91fd04021c2213ec6b9009509c6921854484df00c419142598f0e188c88b844d091e1b8a063c285018e117c17585d484970d840e0419b833623b2097ccc7111604bc21f812b19a104be44585891969046633191bc80a3014408c812f19d1024600b80908493122c8de4109821225c211cc62b0d1e42d210cc68f043108de1e788aa844b0abc13f833e8433157c80142118c9208e20fdc13f1635079609f8fc683c31b541cb41d78a2649120e9c4b50a2647720e8cf3d127a11da0dbc0e30182127414e41858c5a092c0f9413180f601dc12c411186f21abc08841218632286a013c015004e0f8c97b40f380f6161a077c6b70192022e146808a81b31a049aa40c590ee0e52045c08b0006026e04f855f06a6402433b809a813f451c0d88353094a0ed416b409ba28e0362045c0030b1a018c00486b70115025e016916c811706c42ac8353064605fc124873e810f1c0c0bc406383da0022001c2cb051a018c001858d0bd6127c00840038d6e000c031808b0d22021c31683be810f022c04385f500c61adc04d86e5010e018c04b84a3016e497c50140978116021c2fa80630d6e025c04dd1ed064d025e03180870116362424f86e5140e48442bb84550946235c5518b13254e23545768e5b0dde084c152881703ae074c40487ef097612f425c85fb08764222045c08b00c60484045834706d648240318097044a018c045834706d6054490481e5012f0d1c11b81848117018c04b808b094603bc29180c48117018c251808a812f026c03185570c5a021c2bb80f3094644dc04f80970d361b945768131162503ce03184a30dca2b9204dc1c300c603cc04d822481e7018c2ab81c3010e15dc2fa809b03c2396c07988170fde12941da81e305ce10d422085f90b723aea098c2a5061d027e2ab8601114e144423c8d7501e5021e031809f0c5a021c348855b1e8d021e04f808700c604860dc908a810f027c090808700c618b42ab91370dca128c60589eb172206dc0628c210a221802043c35103a2018c04388a103321b9433480b70262172c72d80c5102e2d0c3b281fa8263275c4db89df0a2a0c3c0988e5a8243027c0908a1883a30dac0b641218242018c4508210833306d44534121810e018a04fc09b00c604842c6809f0332362424f801103a21b9456941d185661b9440b8c210a32396a0ccc0630ab61a4430f8d731b1206643728aaf1326) (ReplayFast.packedGroup 6 0x5ec4ac80ef151a230c0db4149818e032207ad0790005031e7b985310a6a29bc0188a1b013e25641898a2e800703d4001409f813e052454d409f813e054415d80c7020e28ba0a8c6b70005027e53d809f130a234c3dc89590eda4d4c517409f89ae22243348151007a1b0440b87c1152e15640d88353003a2a1411d809f14c105460a48a9b05222a3407880028293452c51782a10576470453d80c701e9000e0a48a6f1b12000a0a4c9850192286c07c8a9b02a6148c0019227003a29042a58a8480072a6c4c2895900062a34064868f14f62a6c4ac8a2f020614740a98a1b06464d4407c81f91b6e29bc0d19357021e15548a680c481eb03d48a58a2e81eb261487e80f5247e286a07aca7b02060b5418982a10b0203e43b1876b0ede1ccc3db8f7711b60d6c537853107da436c41d86c90d122a146db8065025e05ac1c4813d027e0cfc52040c785aa0d4c0d8855925de05e47cc8857022e3f2c09740bf829203d40188a0b038e02fc519815114924334523853120f102fe0a4834d02a229240188a0b01ea031c5108559257605545228011003a213405f861d1496293c9a186bb14a1031e1b980c682ab0d3410c8010818f03d43548149069a0544018822503221d34063801082a343f407a414992f203d400e8a4b038e05241f28a4701f603d479a85110d4600c48458a0b0a9628ca0a4c97901ea00c418f8a0b144216043b180f50ede0a8418890fd149223bc7bb40f594aa052407a40bfa1fa1a945248031141628840b29277148d012605f82fb1f1618ac9798048829300cc00840838d4a22c42d24081887204fc7b088b71f92061c3b487630ed61fcc7b687770e663c5429e909302de19bc25f84c1042a085c04180810bf2121437541239cf20d72029c6a719ba4b8a017c02f00a5036606c936b13c903662ef85e313cd015613289e0808f325c015c4111925007606c8047036215340a881ab05ce45542d686e30366030432886e10d024d649a0802b089a005c33b8959003a09c42b7849f08c645a403380e4808f03640a481510a9a221c02a8123237a208c36e818d0dc61a041b8870b0a86055425284ab0052011c876933905ae14da091c05501b205442a681db015212940918791008e06f2091c54d03b612ac02a815107d612940d4888712b207a429b81230db609bc1ca41e98a9a076c255805502a207a405482e70156036425786570c0612943bd90db124d07a602a854d02a2076c05482e70156036425786570c0612ac1f584a501ba221c4ac82710e3e1e5434688ed06f6045a0edc14901b21c2c47680c903520c641ca41a98292198c13d886880ab06a400686e10dc609ec0718054835303648aa836f06a6190a0a4c1510a9a08040a481e90a86121c2a68151040205240f4854322aa08141a881ef257219dc36e83450c1a0a5c06b882482934554100814903b60dbc1a881a901b3153406c883e840b15341d78e6e83df15340a8820103d2150c1a8844d005605549a080a9076a07ba0f4c68109a607a4370420186a215349ac8547031a19ec2688f1b091e056c22641db801a00dc2dd4163860a2564593415f8e862c8209dcaa5159a2aac150831302060afc3b1876b0ede1bd47bb896f0275056e1a892b882a725641d4414b879e03a2086ce8f223a166a063c2730d4646e40b2872121fa1a342be91bd021a0804063922d11623d3c1758228818f41fc7c584d50802031c8fe410d8d4646e439090fd0c5624dc17788b0809b1a8c3568536808f056c82f40338952011c019854d0946188c0268542808f188c88b8046809b131485e40478946090c435403984de0ba41c94033895209643118039009a00cc195814b02be188c01c8033009a12a4251921f040a076c347824308a20cac0868163008e43f40a9825904560a9c1548417149d0aa666484f719610a9e2d982b71bba046c65b422b9492105c6628cb70b660c3a0edc4a3095200e4026862300660cac90f814b040a12a401c804d0c4600cc195825902a643f4251868f021a0a9c0a58163008e292420b921f03b616cc2d7822b022633ea153c047054e0fa40edc4a90072013431180330656052c251921f25b600c40ed825e854f12a401c804d0c4600cc19584a3243e4b6c01882af03b715641f881ea82c7188c019832b0946013401c815309520964347875b009e04367a790fd021a438435482ec808f188c019832b009a00e487e815309520964023814b0dda3a9c69e81271c31052e87e84a30c461a3c44e900d0d4a14c4458905105d60122023c62300660cac01c84a3009a43f4254868f00f2011c44e900d0d4a14c445890bd00923d3c17585fe808f00e47b986230d1e0ccc019868f094612a4311803921fa1bb43ad90bd009a3d3c02386c30d16052c17488ec8297188c019832b09461a3c254803921fa1bb43ad804d1e9e011c361803107be0d1c9b9404782a600e487e828d04b2438474b8d23021a046c72440338946013401c84a90cfe3d543638f4f029600cc02680391eaa128c3478687095219fc82880470afa43f40ed85830d6e054c12c82430c46013c0b18001230a0a9c6648cb109ee0c3c2d982a8861f306c608843917c10aa61028cb6854f163432c884482c709640a9803921fa15f425481db02c60a9c681811319c10a9e09382a882c7163412c84a30952054c01c86b7009a)) (q (ReplayFast.packedGroup 6 0x128c03141fb8dca027a0d6c959105a007407789690c9200f40d686410d56095c38886e513ce309c5c48c331cce2b3a0d6c273039207ec0c2c35101920db41bc82470182009400a81ad1a1e061489b41fb81de34b4473835104e61aac35b80c9014603ec0fa41f98192396c0a4c8170dca1d940a441f181920b1c22941ef86a603243e841e98192022a0a4c1491435076e218875683771dcc3828019012606ea0e6c4b90111072e06491f6836f3e2c83f84d4836b062c97085a681033d3c90f82b8807700ec04041978f963a8421541918666093c87c4175847e05d2044c7771eda04fc0449092831303fc2d882c282fb104c1b0822c8197002c8de40498192284c7b9853121fa01240658a7e80933dcc00f840b009205f44ac8a2682fb007c146851114e60a84350810314ce12d489687bd09f60fa4540417b8a42491a065c75b0196299c0648a131ee6144400f817b051a0b020bdc0c90ce9032e04f875b14ce2564513801f077617a43ad858d0d46007c20590fd11a20bf41ee8e57020629ca00fc0cb003e05ec616875914a505ee065801f006600443ac8a868297176487f4105963630545c390cd1801007e00f80e98066201200fc0c91632294c0c080e906d60d1c4ac80ef16a2309c0a6804b039e40f4609801f13c646cc3b5876d0f6e207c4698bff02960554082401f86d603241bf801e81d325640648b19030205f44ab80ef184e155c0bd80e90e32304a0c0c959062a2d420bec95712b203bc613804b01d2060460940e9970a032458c81cf1f861db440f876b0f6e1474082814b01d2179c5ff417b893e012a0bbc0ab015a13e20b7cf9102ad04ae1b582ca8197032c095401f868e03c400681b10ab222f400f826a82571b9454340cb8eb202fa030c9590565010e0218f9906a220c40c581e104b9010e39080cb06a204ac030829705263fd40b7804305a63afc82c817701f203f40bd8009130e1c5c538417b82fa064407a41779bea37fc2c88a8f093e0022095ce9d1c1204ac82c8eec82df0a5c7fa8043206105a61be83710192056c14b81b7007e087c18e4165811628c20b1c09f0c662a620aed1c3054a058a0a4c0b7036904ce00e86ab0d5e05941c7839102921a8c06481ab101e07340998143050a0a0c3728a3082670e3c3578149072206ac0e681b1051a037c0d186a30d061a040648133150e29f40a98ae71362053c07c829d1ec209d40c48b2682a7040c50e8987054207e48e0819714e208dc05f4133871e1aac3578149072206ac0e6880f02ca1a8c14680c902ba054c0a781550265057606f90530539053e0d88153019e15542f8817b1c090526760885081f70a5c2df4075a412053a039cfc3117e450a038cb0513420214552406f8dca286c3348ecd058900be017820e807701bc01d895901de2202037c03300de0a3401d807102ba00240bb81cb003a255446b81ff1cb6216c288816f02922502038c28d0d1e072c00e807100e6073c0198955019201d446b83471dd2240203ac8d702d20e6c814894102de216a037c817039607bc0f8807501921de403786910a9e076c10081691ae501be3bc872d03b601c403788cb040224ec84c884f02d210b203ac8170f8200ec038807503d2256407780fb129d07a640b87790f821fbc064803b03d20a440388073129e08044ad91ed12523c54337914083d3205c06481e9039e1d94119803b01de23ac8d988ca83d31fbc3e08779007607ec100908d03d208cc07742018f46232a0fdc03b05220d1c01d807100ea253c398893b0e9207ca0f8c03b0522257a0f7c033013d07a650c87f711f9076e148803a83971b9401d416f80e201d4037872a81f71cc449d403b912e3dcc29a803103b6225c7b98535006205bc43280fb1ee614d4018852b0a22072c1a882fd007607a20e5c07100de20ac0e588a480771a340b4878500e201bc07e90a50076212c3dc8735213107a6038806f107a24940e5c31b213105be44b8f730a6214d4018807100de072c46040fb9ee614d4018853100e201bc07d88c102de072e421914b1ec6238a0b7cf730a6a00c40ed40fb9ee614d401888651ee614442958535006203ec0378073051a03f4803816f0f721db493581cb03b70d4c0b492ba8397452c419416f9ee6144407e90a50a6a14ac346803b22a2251c4a58847124a18a412a40fb81f61cbc3b387b302de03fc26e8673051a0afa0b7c8db118903ee038806f01f605ba0e3c2ff164d048e0648122836f00540db406b8b1e01ac1a041bd83f62bba0ddcfd704b906de0128ded035900e601c912a836b0af450d41ad8da607c412d41a9836a09da0c8c6e707964b820c6cc5f0db105d60ba912a830f203c2b8417b8376269c07e899682d708340c9416584123e6c1c7415585220594372815482cb05942aa82910d2205ec0b586e5210e061a0b5c17b093e05ac0f941878a3a305a0bdc86302c905ae06481ec82cb0594148879e82cb00cc2e54155839600cc11041538ad6033a064d23f0191054632f809e810738c468081151bcd0126018857d0392452c02485a5010609a410141498b86012a090c351067903d616880fb01fa25d2002c005059100be6f6802e819b0d640d640058c960012063c0ff027e480c45b409f818e000e0a483190006156407a80c7153605240908a1b013e29bc297869111221cfc06682791136) (ReplayFast.packedGroup 6 0x2a5434a814d007e308c2bd88070fe608741a38b82807f49dc01cc6a3006f0024538402180424812014c5750af630d2010d08b0362008c004801d00420dac4ac9227036617641a380c90d021a0c0c9883502ae00a400b8093007215240d2803f006e01d201fc00901920b3c900807100aa145c93b813b167a02144d84039803a055c014839b0aaa3fa419486e30c564932011c80b11d9008601086491cca028a010c00901920084011803900ae050c01f828d0042008c01c80570286012c1b5836d070a01140048a95019232340ad8a1d013e2a3c16d896b039e02747ec8175130e03e4704404b808a0e3c046880c808b00240648351007f07b40a0828d1d7100e619380238d46422c8a58023033621440d9803e8047202c7ba40219bda15fc30e868f03460024064801d0066226c0d581b3024a0b840d4829f0042102c3ac801f06460a3453e8153143a26c40a780f907de3d840e34021835606cc09287570afe1874347802126761b8a010c555124d002600480450c56033c11c8555009600840d581b3011604942bf92e68043002402280cf05e2077c1a8806b12b21994246806b00120114067857d04e6012c17881e703be00cc34780230042030c05280e680430024035857d0d561a3c011868b008a033c178802103923e8411c8273003a15541bf812901f646840684023808a0024067804b05e2008403582730d5625640ef835101921adc15c802301f600e2035c0210096011400480cf0aaa08e4019862b003a01ac1b6808103b20024022804b0066033c178802110ba01ac1b681cf0192110c146815501c1020685e868f019215fc23d892705ea02040ed406b801201140258021019e0bc40e78033207a0a3442e80c902aa1b8472d86af029100860228009019e0bc40f3837f06a200cc00e836b02560082025c0450012033c17881e706fe0d44019801d0096022c4ac808f06d6008641690d303c60a5c010806a811f012c0478155007a002402280cf05e2073c0198122811f012c0048033020e03740ec408b808a00241bf823906a218ac0d9808b244e208c81e83850375022e0048045019e256406486b706460dfc2aa828d0ad600cc0aa82888097011400483510e8e256435b80c90646002402280cf05e20d44019868f07220e5c14b802102d10116022810700960114047806f8386125445340458012011413e808b12a6002404586870d0a007402581ff008a023c12b81c3092e234407b404580de002402581ff002603247c5806f0012012c314808b0d1e007412581eb07b201142ab917c80df2564045908b00123a8402580091bda01bc00e868f011602640cc824a813300242bf88ad009501be02580090afe22b4004857f01161a3c00e8099001215fc025862900de0bdc267860f1cd901be004857f01161a3c06490810d15012e04580090d1e0074064804b011e02c4037861d0afe0bdc11882c7038204d445d406f80de36240aa80090066023c01e80b10096073c091406f811620fc04780b103860024019804b039e022c347801d019202dc2d680ef0f86092c03783530ab209aa077c08f0162070c05b85ad06e21adc06480ef104604c400581f482630024019808f007a02c40e1804b039e1b5c300851102470a340fc40ef801215f404780b10096022c347801d013101be064866900dd02de0048033011e02c402581cf01161a3c00e80c90dbe40f405b857d013102de2218827001a01ba058c36d01161b8204cc0c920fe092c0db92bc811f422c045c08b016101be0aa86e5143602dc037808f03020c540c48b4280df286c0aa803d00de18ec284408b826200240458099009502c6004808b009603247c580090116012c01986af0d561ab43418681003a0324077855523c204dc09188bb03c6043c340804b10c600cc3c9859f0f4202c2091c0090116048c02540ef8012022c02586ad0cfe0074064813306560a347e980ee826f03247e981928267032409880090116012c01986af0d561ab435b861d007a078c087804f1fea0c8c0f041318d5a1abc0d5810f0012022c02581b1036600cc3558683003a03247c5907f061a0a340ab88350162218c0778123a21206fc103836f0dc503be02581cf0066032445d803d02aa0ab403740b18d6e0c8c146885d1c9a34ac08a8e0881171ab40aa8009029a02c41468347039e00cc35786ab0d2a19fc064808b01c3052436040b1801219fc13e408f94360c544d7408b879a2172031c08b00c50236356838d0265002635b80b112b207ec070914702ee002441f85be801302c40fd907903622744046808f03d215641a9867703220022070c37102e502c605884a912b203bc09b40dd87f614a4283904310e102c60fd80b1211606e4058801d03f60d441b5816d21161a0c41a8193019207cc45e814b02dd02c6058905701de06bc09b40b1835e02c406e848b0f05037605881ad0d6e06bc00381fb06a2032431680dd071a022c6468f1681bb07ec31680b106a204c424580e1037216fa058c1fb06a203740d780b106e24e140dc86e081bb09ec14340b1891606bc0fd81ad0cae061442881fb030a03bc31084a7035a1adc0d780070182154c06e81e907ba080428883c30a16048c058420183e6073c0fc41af83f60d44064886f264e122c0d79097095e16e20d7c1fb264e03241a8886f035d07ee0fd81e90192))) (q (q (ReplayFast.packedGroup 6 0x105413340258d22002c05f80270d1a107c20b8024805301740148046802b1a3c349822f03da005201cc41f0836324a016c00b017e009c3468691060e14dc015cc91083a326a014c029191e312a014c40f082e3122012c5371929005600a822f001602fc013868f0d1a1a4c012802b00521c340cb8663007a47440a0842510e601aa014c22f005100ae00580bf004e1a3c34686ed0856325c62a8b5f1f6200ac62740258016038c347868d0d2609d414e802d01c609d414e86630016009c33c867723a2174479e81c522190056117800b0d1e1a34349807f004a09d40718015053a198c8e8802d885600fc25180628053002401f401584ea005400580270d9e1b340e890151e7a1ffc376802d270a11bc113402580fe002c05f80270d9e1a3c34886cd004a0f740e8802900ae105c41b803880af322411a8c808073311411a8c42804b01fc00580270d9e1b34012805703a200e4014405780161a3c3468691009b002408e4039804a002c05f840d004e1a343488039046a14dc63f40398016009c34686910a6e321a014cc7d046a3212012cc7b046a320a005c00b002b005403d802500ee24d4368867d06863f72007c0090a91002e014800f01160a3434786790d9a010c646803d25d20304005849b01d500a614680390052010e3468693063100a614686cf0da20e444ac819f02f200a201cc0bd017619dc33e8042801f0a3433b867d001e02ec05e803900870e341c283c1034e0c2401440398d1a1a4c367868f0da21a4401c829903da05040218c431fe605fc2a48c5c8087024c6374039801e0134045828d0da2023402b80430722068401c4057804e0e0402b868f0d1a1a4453886931d7e03f462d8c57023e016482c8c6080af1a3434983230d1e1a445388ebf01fa1b3c33b86d10cf60bcc0ce82ab02f21514521808f18b204fc082404d8d1a1a4c36786d10d221b3463a808518d206740bc854905b1003e346868f0d26003c0a0804d06320a340218c7100ea311a026c2990d1a1a4c14686cf0d1e1b4434886cd0099003e3468693051a1b3c34786d10d221b3404c8299001e01361c68c8d1d7e01f4538400f809a026414c868d0116009c367868f0da21a443668693018202740078f91061a05fc08580570a92020204ec68f0d1a32040a1800b87f2002c8e840998116023414a864c81171a34349868f015202b406d80df052e022c004814118de310c049c12718b9023e3468986811b1a3c33c86770d1a21dc903829d007e0b7c0a14027851a009a045c68f0d26406c2dd81ec807300e463240858d9e1b44366811305b1009e4ac8026810330fc08d8c5a80eb1b3c36886cd024e0632014c6cf0d1e1b4434686910d9a1a4c01440279b86009c03a82970cee08f203ec0fd031901d6347868d0d2607b40048141056901ae621841d18f50186004814080af1a3c34686910d26018462b404d8cee09e48234027804e1a3c3468143008b0a3464683811b7500fe347868d0d2609fa01ccc47023631c2017c14118b900a6159818c804f0a6434786790cfa1a34349829b03da002416e814100f601f47b4810918ed007e7b9868d0c4e0d4419940118aae127c0134007801203243518a1d00121a8c00e80110052001c30e86ad00721abc33f8683019211ec750832b07660bd40e78fd306fe00bc146815d0ed61edc18080ff130d0046003867f079a001c2ab80290d461ab4357867f019201340c3861d036a0c8c0724007800e128c00384a90d46007435686ab0052001c30d867f0c7e18449b286af09063c1c01f91d9152a00e4008811d07ba0fa47638f531dee16d43d791c500d6043459e4007807e1a8c3558a95003e004400380390d5a1bb429b8074803f0074205801f007e1a8c35691d90d562a5401480390d5e1a5433b828d01fa42e428b87af008a015c5ac8b6102ce2cf202bc7bb0ede0a846bf810305c616dc27d4045851a43342ab861f1ae649dc593403f8d461ab453e40298d561a8c004803f008a050c01c801d008a015c35186af00121aac54a803f00521ab48ec86950d06021407e8c231832020410d81b917c90216004828d217243343da87af0fe647145168b61164e05ac9094081969a308c60c8875159901d62898f02808b12a425186af001200fc00880570d461aac54a8029003a1ab48ec80390d2a0474022806b96b2075c60c40578d46012e004830a808b177c6be82a1145a074c5a6403f807e1a8c0198a9a807f1a8c064803f008a012c02b81b91549015e35186ad003a47643558a950d5e015c0dc8aaa80af15ec34a82a110121f8424f81b9159a0a2c560404b8d4606e456a40458d461ab40228c2300721abc51680c924ee2862022c6a3003a1ab48ec86ab152a03243578695143a15ec00e80450542201c3f988c91151011600e8b53008a2cf201fc01d0d461ab48ec86ab152a00cc06486af0d2a1a0c01f8ae71636057c50c857b00962c1421c83030cb604f441a8aee809715ec00e80c9029a07fc1a389a1037a17f4577403f803a1a8c35691d90d562a543578695007e28b45a98633008a2cf40a686a30d562a542bd86af03fe0d1c4d882e5164d0116319857b103210e43f887f50ff21f1c1519215164d00fe00e86a30d5a47643558a950d2a1a0c150803f153215ec40387f3242622a410e820d0326051a01fc2a1003a1a8c35691d90d56) (ReplayFast.packedGroup 6 0x334c2c88cde809b049c08a80830b2238aa01ec01d0aaa0134028803d094a1254020805b0e16031201ec03d270a016e028803d009a36244ac810f0142045a028c0510ade1b22028c1ab036600f40268d8900da2564087856f01c9009e1cb802701aa0934057404d807a1d6c02f403d8eb61ba42978073007a01747f486810aaa03e4026403d8eb636242aa803126c60d3c24f86e90a5e218c7f4818705f2016c03286810d1213242fb803d03ba04bc89881b30356025c317820b0286014204bc383012e05c47f4409787061d6c713826e805700ac04f406380c61d2a048c53902b101fe29c8f84802b132c00a407d92b20592039c00d119d014e0cf822280931aac10840398192024c03f8091006707547e187690ec61fcc3bb82a300a50076251800b00f20074005845500e6001c82480330c3618fc14f818304c601241b58038806701cc00386dd0016007400a8035087200cc00486310c824a7c03e80ac80e7007400a800b0066002403986310c8218fc056803508724a7c03ec7f10fb2166c07440738016025c31386d500e6412436f870b014a02cc22d4073a0ae025c313861b006603a400586ab015a1a54341801d002a00d400485771b1203242cd87d50fda4504146820d032602ac0398d7f0972416c03e4097801600cc0048097006a12a41af8d2d017e19fc05681f70c21025e04b801d002a002c01984a9001202fc1dc80c900c2440c3ee87ab24a9025e005804880e7025c04c807703aa01ca026c0a90ac101263138351009200540068195095202fc01980091c460a6499384a3234a1274257804d07ba0a0406081ab07260c5c19d81bb220a18f405685df0fa502ce06487c8801300245474071801201c2058c00902c501560048054815b002454a40ab80122c7a054c00910bd029e00488ae813b00245fe409980122e0a04bc0091629024e0048ac281230024582408f80122f92046c009130d022e00489ce810f00244ca408580122262040c009112501fe0048b7680fb0024593407b8012290a03cc00914c501de0048acc80eb002453e406980122a92033c009140901760048a1c80b30024518405780122782023c0091361010e00489d8807f00244a240218646008201ac009153100b68f080668053150c00a4023876e02fa006c559019e00343ac81b1005207ba006c00b0ab20d4c3e792ef004606c4014800d010e010c386804e80534bbc12680448047156439f824d0051007e3168557005100460ea82c48017002c3518f730dc246f4008856f0a561c841cc801f009e09440a88f73237a1a8c37085690cc2011a00fd0591ee5004624580e30e15002e7b980230a6a062c2b480cf0a62008c2b78569005a007c00e85350a561a8c02c800b0ad203241ee809100ae00fc316801102220ae200fc35902fd002e29a8531017e03240058841003e17a42ef80ed1a5a097a00fc52b0d461b8439083990ade013a005c0230a6a14ac01a80bf0016332c70884111c31002e00f80790a561a8c00e80230a6a14c42b78569006a46f4245802d00ba00fc08882570015017601680c9017e4e147c8809f04c2055c0344035a37a03243c78425202a17049b680968047008c14b8f73004615a401a80b3017a032a01ac53500820464258400b8a561c6c29a80bf003a1a8c83480b9001632e402780d9017d008e00e86a301e601dc1298075075a158498c85310046200c845805c804703cc35185bf1ee6129401180350a6214d4079807700ea0eb4129801d0d4612bc37091bd03fa033412283dd017e1c848188399009e027c13080698bd205844bf403580ee01d4014801d0a6a01a400d807700ea24cc07983ad002e14c426a80ab0d461b5487f803480ef3dcc2b48041003e3dcc29a80d7049212c203ac6d3031d01ae00e80148017002c0f840678016072a031c00b058d0176005817c80b3002c12540578016408a01ac00b006901260058784808f002c1bd40458016226a021c00b210d01060058e6e807f002c1d3403d801618d201cc00b051d00be0058d72805b002c127402980163d1a013c00b0db100560138f730a62299c016828d002a02fc1db8029005a00c45094029805e00b405f817b0542289a00aca590052009c1978014805f452c013402d8eb2009a015c5e3017d00a6024802780122a1a012c959014e008200ac95900122a1c0648a13002a3dcc29585310eb202fc2888025168e276c5fa8c1305420a3401987550776303a012c02524ee289a012cf730a62299a00ac6590091002e00a868f0da21b34349800b008207b483b81bf0201002e00580090d1a1a443498549002a3e64977400b8d9a002c368802504ba0024347868d0d2600ba012cf99002b00940168027002a128c05f868f0d220f7401c802a804b00b4348868f004a219c00a4025805a009c00a80250d221a3c2518260804b15bc6398029004a046c6334029805202fa016c4a90029009e3468693051a0c6462340258d1a1a4427f8536802b010c1468c8d00160544645400b808a009400a800b0d1e1a34215870d053218f401e8a04804b009400580bf004e1a3c346802d0856313c06d883700ce324c00d8405192e103482c8c9a805b009400580270d1e19e434686cd0d26474479e86111062313c386803d053207b40a08c42804b009401384250059009600580bf004e1a343488025192e)) (q (ReplayFast.packedGroup 5 0xc083806e8007003c006806b00060a340038099013a031c02b400f81360002001c001093e000a006c0010aae0074017882d0c52006a001c00309e200042ab826c800713c400181b1000e03240078241002d000e24f8001803a000c0648001006a00641a8805d004e18ac1cd802100f2001c006801500d600940148959004500a6021803f051a00ea011c06b004a008c14680c68047003402b9277008d008600e80210c560d441cd800d002a01ac012903d020e0d6c069828d1f9222dc3b5813f0f6e022c021802325d9009e064801900ba000401a8351004a00740358015001a006c03c808d010a02043558273014600ec07d901880330a340138001006a006401a804b004a084c00a806b1f9202d43b4835b0fe6087405692410c623c7403c4019802a01ac01280c900d2024c05380191f9210e43b4876300761fcc7b680870bf20d4c2ac81b10cde1e7429f4027804a0c940648001006a0074004862f051a01ac00a801b008a1aac01c802700d2029c01d8086804f0324019805c80030a340008025003a032402e8027004100060008025003a00547e487630ed61ccc013801b01e21ddc035802500520d6c81e8031011a00ac04484b900ed00c604581cd011d00ae00a806b05620232014c06b004a07940464027802a01ac19280c90d56192413988390b0a33341ad80b5041a018c30c4001803a00043c8801a8003005406480f100e215440004025804a01ea00cc631004e00d43198018804f11540358631064a1d5c30e82cd009202b43188633006a4ce41068757086a208c03580f1011a115409f90930efa1dfc3d487c708b214fc25c80548043006c11c862b06a20034064895900420054064806b0736256400386dd0dc20dc4048828d01663734703853b1c06123c031401b804e007c00d40278012050c00d80ad0aea005403c806b004e04e401b402781920174035812d1b1200d405880751c42256402c401b8192005400480ad0aea050c03090e50fbe1db4008c0610012019c02e801105860a8403e401992d202b2008c1d51cee004200bc28d0a6e0c1c7024015802e1d6400a803d0192003a00bc03d006203d400ac01d002a00340d8855906a605e402992ef01ae00f4022802708e23e6404a8019002e006c0148759063e0c8408584b1202a1994027848b0ba600ac53580fd142d00a62ac81b125de0034022847110a600741a98f99002a3ec40bc803d25be013c0268009028a00dc07e805c802b00340d8855906a605e402992ef01ae41e4294852b006211940289199008a11c404a801700fe0054014405186a606c42ac8323004d01360268051022634042c88cf880a3) (ReplayFast.packedGroup 2 0x580030002001400381ff0025001e00a8005006a032400080030ab601040308009003a127c3868d870fbe1db42bb8010800b0004001849f000e36240024007800e000c0008629115a156c1ea81210d0a19fc01685a8800f007400d400381920174000801f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28882 : (runProg 6 (evenMask 217) (s28882,get4 s28882 0) p28882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h84 h96 h104 h111 h112 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28882 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z958,(R (R Z5069 u20 20) u84 84),Z958,Z958⟩,⟨Z1813,Z5766,Z1813,Z1813⟩,⟨Z2746,(R Z7130 u74 74),Z2746,Z2746⟩⟩,⟨⟨Z262,(R (R Z4167 u20 20) u84 84),Z262,Z262⟩,⟨(R u71 Z1171 71),(R (R Z5167 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),(R Z6394 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7314,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z465,Z4411,Z465,Z465⟩,⟨Z1385,Z5367,Z1385,Z1385⟩,⟨Z2230,Z6785,Z2230,Z2230⟩,⟨Z3359,(R Z7817 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z705,(R (R Z4916 u20 20) u84 84),Z705,Z705⟩,⟨(R u96 Z1637 96),Z5556,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2541 121),Z6926,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1053,(R (R Z5090 u20 20) u84 84),Z1053,Z1053⟩,⟨(R Z1839 u40 40),Z5811,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u126 Z2807 126),(R (R (R Z7170 u74 74) u111 111) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4215,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z5202,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2069 104),Z6714,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u57 Z3034 57),Z7461,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z554 12),Z4507,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u96 Z1433 96),Z5415,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u12 Z2257 12),(R Z6837 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3437⟩,⟨⟨(R u71 Z748 71),Z4950,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5659,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),Z6978,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4082,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R (R Z5112 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1899,Z5962,Z1899,Z1899⟩,⟨(R u127 Z2856 127),Z7227,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4275,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1312 u58 58),Z5256,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u57 Z2102 57),(R Z6740 u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3095 u58 58),(R Z7595 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z620,Z4579,Z620,Z620⟩,⟨(R Z1497 u125 125),Z5468,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2330,(R Z6879 u116 116),Z2330,Z2330⟩,Z3500⟩,⟨⟨(R u65 Z845 65),Z4994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1736,Z5681,Z1736,Z1736⟩,⟨Z2651,(R Z7049 u74 74),Z2651,Z2651⟩,Z3735⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4123 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5145 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1952 104),(R Z6154 u74 74),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u104 Z2907 104),(R Z7281 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4328,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1364,Z5321,Z1364,Z1364⟩,⟨(R (R Z2162 u46 46) u58 58),Z6757,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7737,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z653,Z4684,Z653,Z653⟩,⟨(R (R Z1578 u32 32) u63 63),Z5506,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R Z2423 u48 48),(R Z6900 u74 74),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3550⟩,⟨⟨Z899,Z5027,Z899,Z899⟩,⟨Z1761,Z5720,Z1761,Z1761⟩,⟨Z2671,(R Z7071 u74 74),Z2671,Z2671⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R (R Z5074 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1817,Z5781,Z1817,Z1817⟩,⟨Z2757,(R (R Z7135 u74 74) u116 116),Z2757,Z2757⟩⟩,⟨⟨Z269,(R (R Z4172 u20 20) u84 84),Z269,Z269⟩,⟨Z1182,(R (R Z5178 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6486 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2963 121),Z7334,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4473,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1390,Z5376,Z1390,Z1390⟩,⟨(R Z2238 u111 111),(R Z6790 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3382⟩,⟨⟨(R u7 Z714 7),Z4922,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1644 96),Z5574,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2548 121),Z6937,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4052 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1073,(R (R Z5096 u20 20) u84 84),Z1073,Z1073⟩,⟨Z1848,Z5829,Z1848,Z1848⟩,⟨(R u126 Z2815 126),Z7180,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4224,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1268 121),Z5219,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6719,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u121 Z3048 121),(R Z7477 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z558 12),Z4531,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1461,Z5443,Z1461,Z1461⟩,⟨(R u112 Z2273 112),(R Z6845 u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3447⟩,⟨⟨(R u112 Z788 112),Z4957,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u65 Z1700 65),Z5664,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u116 116),(R Z6999 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5129 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1914,Z5998,Z1914,Z1914⟩,⟨(R u127 Z2862 127),Z7250,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4284,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1325,Z5275,Z1325,Z1325⟩,⟨(R u121 Z2119 121),(R (R Z6745 u74 74) u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),(R Z7610 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z629,Z4592,Z629,Z629⟩,⟨(R u126 Z1533 126),Z5476,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2346 u125 125),(R Z6887 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3506⟩,⟨⟨(R u65 Z853 65),Z4999,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z5693,Z1746,Z1746⟩,⟨Z2657,(R Z7055 u74 74),Z2657,Z2657⟩,Z3741⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4130 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5151 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1957,(R Z6226 u116 116),Z1957,Z1957⟩,⟨(R u57 Z2939 57),Z7297,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4340,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,Z5328,Z1368,Z1368⟩,⟨(R Z2185 u74 74),(R Z6762 u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3318,Z7753,Z3318,Z3318⟩⟩,⟨⟨(R Z674 u46 46),Z4704,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1582 96),Z5524,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6905,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3568⟩,⟨⟨Z910,Z5048,Z910,Z910⟩,⟨Z1773,Z5740,Z1773,Z1773⟩,⟨Z2678,(R Z7075 u74 74),Z2678,Z2678⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z5079 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1822,Z5791,Z1822,Z1822⟩,⟨(R Z2766 u125 125),(R (R Z7150 u74 74) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z294,(R (R Z4180 u20 20) u84 84),Z294,Z294⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5183 u20 20) u84 84),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u71 Z2022 71),Z6614,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7421 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z545,Z4478,Z545,Z545⟩,⟨Z1394,Z5384,Z1394,Z1394⟩,⟨Z2242,Z6800,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u7 Z722 7),Z4933,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5581,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2576,Z6942,Z2576,Z2576⟩,Z3644⟩⟩,⟨⟨⟨Z35,Z4060,Z35,Z35⟩,⟨Z1077,(R (R Z5100 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u104 Z1857 104),Z5855,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2825,Z7194,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z325 71),Z4247,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),Z5247,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2079 104),(R Z6731 u74 74),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z3058 121),Z7508,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z562 12),Z4543,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5448,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u112 Z2280 112),Z6857,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3455⟩,⟨⟨(R u112 (R u96 Z800 96) 112),Z4964,(R u112 (R u96 Z800 96) 112),(R u112 (R u96 Z800 96) 112)⟩,⟨Z1706,Z5669,Z1706,Z1706⟩,⟨Z2620,(R Z7040 u74 74),Z2620,Z2620⟩,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4100,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R (R Z5134 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1922,(R Z6030 u74 74),Z1922,Z1922⟩,⟨(R u127 Z2866 127),(R Z7263 u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4296,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1339 u74 74),Z5304,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),(R Z7650 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z641,Z4628,Z641,Z641⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5485,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u126 Z2382 126),(R Z6891 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3527⟩,⟨⟨Z869,Z5015,Z869,Z869⟩,⟨Z1753,Z5698,Z1753,Z1753⟩,⟨(R Z2661 u116 116),(R Z7060 u74 74),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4142 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1966 104),Z6310,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2946 57),Z7301,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4358,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,Z5352,Z1373,Z1373⟩,⟨Z2189,Z6767,Z2189,Z2189⟩,⟨Z3326,(R Z7792 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5529,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6918,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,Z3574⟩,⟨⟨(R Z914 u84 84),(R (R Z5059 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1790,Z5747,Z1790,Z1790⟩,⟨(R Z2690 u20 20),(R Z7083 u74 74),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1044,(R (R Z5084 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1832,Z5805,Z1832,Z1832⟩,⟨(R Z2771 u125 125),(R (R Z7156 u74 74) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z298,(R (R Z4184 u20 20) u84 84),Z298,Z298⟩,⟨(R u96 Z1223 96),(R (R Z5188 u20 20) u84 84),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z6666 u116 116),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u57 Z3021 57),Z7447,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4496,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u12 Z1410 12),Z5394,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2250,Z6818,Z2250,Z2250⟩,Z3425⟩,⟨⟨(R u71 Z736 71),Z4940,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5654,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6955,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5106 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,Z5863,Z1879,Z1879⟩,⟨(R Z2850 u63 63),Z7203,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4266,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1282,Z5252,Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z6736 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3076 64),(R Z7529 u116 116),(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u12 Z566 12),Z4560,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1485,Z5452,Z1485,Z1485⟩,⟨Z2295,Z6865,Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u1 Z817 1),Z4977,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,Z5675,Z1724,Z1724⟩,⟨Z2630,(R Z7044 u74 74),Z2630,Z2630⟩,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4108,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R (R Z5140 u20 20) u84 84),Z1126,Z1126⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6106 u74 74),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2878,Z7272,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),Z4304,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1347,Z5316,Z1347,Z1347⟩,⟨Z2151,Z6753,Z2151,Z2151⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7695 u116 116),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z649,Z4644,Z649,Z649⟩,⟨(R u126 Z1546 126),Z5497,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z6895 u74 74),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3534⟩,⟨⟨(R Z885 u20 20),Z5019,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1757,Z5703,Z1757,Z1757⟩,⟨Z2665,(R (R Z7065 u74 74) u111 111),Z2665,Z2665⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4152 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5161 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z6362,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7308,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4392,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1378,Z5357,Z1378,Z1378⟩,⟨Z2212,Z6779,Z2212,Z2212⟩,⟨Z3351,(R Z7806 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z701 u74 74),(R (R Z4909 u20 20) u84 84),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R u127 Z1598 127),Z5545,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2515 57),Z6922,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3591⟩,⟨⟨(R Z938 u20 20),(R (R Z5064 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1797,Z5756,Z1797,Z1797⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7107 u74 74),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R Z5070 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1814,Z5776,Z1814,Z1814⟩,⟨Z2748,(R Z7131 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z265,(R (R Z4168 u20 20) u84 84),Z265,Z265⟩,⟨(R u71 Z1172 71),(R (R Z5168 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6462,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z7318 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4412,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1387,Z5370,Z1387,Z1387⟩,⟨Z2235,Z6786,Z2235,Z2235⟩,⟨Z3372,(R Z7828 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4917 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1638 96),Z5557,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2542 121),Z6928,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1058,(R (R Z5092 u20 20) u84 84),Z1058,Z1058⟩,⟨(R Z1844 u40 40),Z5812,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u126 Z2809 126),Z7173,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4216,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),Z5205,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6715,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7466 u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u12 Z555 12),Z4508,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5419,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u12 Z2258 12),Z6841,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3441⟩,⟨⟨Z758,Z4952,Z758,Z758⟩,⟨(R u65 Z1694 65),Z5660,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),(R Z6980 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,(R (R Z5113 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1900,Z5974,Z1900,Z1900⟩,⟨Z2857,Z7228,Z2857,Z2857⟩⟩,⟨⟨Z334,Z4276,Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),Z5266,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),(R Z6741 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3107,Z7601,Z3107,Z3107⟩⟩,⟨⟨Z621,Z4580,Z621,Z621⟩,⟨(R Z1498 u125 125),Z5470,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6884 u74 74),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,Z3501⟩,⟨⟨(R u65 Z847 65),Z4996,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,Z5682,Z1741,Z1741⟩,⟨Z2652,(R (R Z7050 u74 74) u111 111),Z2652,Z2652⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4124 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5146 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1953 104),(R (R Z6162 u74 74) u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u104 Z2914 104),(R Z7288 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4331,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1365,Z5322,Z1365,Z1365⟩,⟨Z2164,Z6758,Z2164,Z2164⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7739 u116 116),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z654,Z4687,Z654,Z654⟩,⟨(R Z1579 u63 63),Z5521,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2425 u48 48) u63 63),Z6901,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3563⟩,⟨⟨Z907,Z5033,Z907,Z907⟩,⟨Z1762,Z5722,Z1762,Z1762⟩,⟨Z2672,(R Z7072 u74 74),Z2672,Z2672⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3837,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z969,(R (R Z5076 u20 20) u84 84),Z969,Z969⟩,⟨Z1818,Z5783,Z1818,Z1818⟩,⟨Z2758,(R Z7138 u74 74),Z2758,Z2758⟩⟩,⟨⟨Z287,(R (R Z4176 u20 20) u84 84),Z287,Z287⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5179 u20 20) u84 84),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6494,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7341 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z541 u76 76),Z4474,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1391,Z5377,Z1391,Z1391⟩,⟨Z2239,(R Z6791 u116 116),Z2239,Z2239⟩,Z3384⟩,⟨⟨(R u7 Z716 7),Z4923,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1646 96),Z5575,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2550 121),Z6938,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1074,(R (R Z5097 u20 20) u84 84),Z1074,Z1074⟩,⟨(R u104 Z1849 104),Z5832,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 Z2816 126),Z7188,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4239,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),Z5220,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6720,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7484 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z559 12),Z4532,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1464,Z5444,Z1464,Z1464⟩,⟨(R u112 Z2274 112),(R Z6846 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3451⟩,⟨⟨(R u112 (R u96 Z794 96) 112),Z4961,(R u112 (R u96 Z794 96) 112),(R u112 (R u96 Z794 96) 112)⟩,⟨(R u65 Z1701 65),Z5666,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7007 u116 116),Z2613,Z2613⟩,Z3677⟩⟩,⟨⟨⟨Z88,Z4091,Z88,Z88⟩,⟨Z1115,(R (R Z5130 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1919,Z6002,Z1919,Z1919⟩,⟨Z2863,Z7253,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z339 7),Z4291,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1336,Z5282,Z1336,Z1336⟩,⟨(R u121 Z2121 121),(R (R Z6746 u74 74) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7628 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z632,Z4599,Z632,Z632⟩,⟨(R u126 Z1535 126),Z5478,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z6888 u74 74),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3517⟩,⟨⟨(R u65 Z854 65),Z5000,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,Z5694,Z1749,Z1749⟩,⟨Z2658,(R Z7056 u74 74),Z2658,Z2658⟩,Z3750⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4131 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5152 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z1961 104),Z6234,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2940 57),Z7298,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4347,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z5334,Z1369,Z1369⟩,⟨(R Z2186 u74 74),Z6763,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3319,(R Z7757 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4711,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 (R u96 Z1583 96) 127),Z5526,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u112 Z2493 112),Z6906,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3569⟩,⟨⟨(R Z911 u84 84),Z5051,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1787,Z5741,Z1787,Z1787⟩,⟨Z2680,(R Z7076 u74 74),Z2680,Z2680⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z5080 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1826,Z5793,Z1826,Z1826⟩,⟨(R Z2767 u125 125),(R Z7152 u74 74),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z295,(R (R Z4181 u20 20) u84 84),Z295,Z295⟩,⟨(R u96 Z1210 96),(R (R Z5184 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u104 Z2057 104),(R Z6622 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7432 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4480,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u12 Z1397 12),Z5387,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2244,Z6810,Z2244,Z2244⟩,Z3390⟩,⟨⟨(R u7 Z723 7),Z4934,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5582,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6944 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R (R Z5103 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u104 Z1862 104),Z5857,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2826,Z7195,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z326 71),Z4248,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5248,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,(R Z6732 u74 74),Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7510 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z563 12),Z4544,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1475,Z5449,Z1475,Z1475⟩,⟨Z2282,Z6859,Z2282,Z2282⟩,Z3456⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4967,(R u112 (R u96 Z804 96) 112),(R u112 (R u96 Z804 96) 112)⟩,⟨Z1712,Z5670,Z1712,Z1712⟩,⟨Z2623,(R Z7041 u74 74),Z2623,Z2623⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R (R Z5135 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1923,Z6038,Z1923,Z1923⟩,⟨(R u127 Z2868 127),Z7265,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4300,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1340 u74 74),Z5307,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u121 Z2128 121),Z6750,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R Z7665 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z644,Z4636,Z644,Z644⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5486,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u126 Z2384 126),(R Z6892 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3530⟩,⟨⟨Z871,Z5016,Z871,Z871⟩,⟨Z1754,Z5699,Z1754,Z1754⟩,⟨(R Z2662 u116 116),(R Z7061 u74 74),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4144 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5157 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1968,Z6318,Z1968,Z1968⟩,⟨(R u57 Z2947 57),Z7303,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4360,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5353,Z1375,Z1375⟩,⟨Z2194,Z6772,Z2194,Z2194⟩,⟨Z3327,Z7799,Z3327,Z3327⟩⟩,⟨⟨Z686,(R (R Z4904 u20 20) u84 84),Z686,Z686⟩,⟨(R u127 Z1592 127),Z5530,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2507,Z6919,Z2507,Z2507⟩,Z3575⟩,⟨⟨Z915,(R (R Z5061 u20 20) u84 84),Z915,Z915⟩,⟨Z1791,Z5750,Z1791,Z1791⟩,⟨(R Z2692 u20 20),(R Z7084 u74 74),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5085 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1833,Z5807,Z1833,Z1833⟩,⟨(R u126 Z2800 126),(R Z7159 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4192,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1228 96),(R (R Z5190 u20 20) u84 84),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u104 Z2062 104),(R Z6694 u116 116),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z3022 57),Z7449,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z551 12),Z4499,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u96 Z1421 96),Z5395,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u12 Z2251 12),Z6823,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3427⟩,⟨⟨(R u71 Z739 71),Z4946,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5655,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2592,(R Z6957 u116 116),Z2592,Z2592⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4076,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5109 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1893,Z5866,Z1893,Z1893⟩,⟨(R Z2851 u63 63),Z7204,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4268,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,Z5253,Z1288,Z1288⟩,⟨(R u57 Z2097 57),(R Z6737 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 Z3088 64),(R Z7537 u116 116),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4567,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1487,Z5461,Z1487,Z1487⟩,⟨Z2310,(R Z6866 u111 111),Z2310,Z2310⟩,Z3471⟩,⟨⟨(R u1 Z823 1),Z4991,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z5676,Z1726,Z1726⟩,⟨Z2632,(R Z7045 u74 74),Z2632,Z2632⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4111,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,(R (R Z5142 u20 20) u84 84),Z1127,Z1127⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6110 u74 74),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u64 Z2883 64),Z7274,(R u64 Z2883 64),(R u64 Z2883 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4308,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1349,Z5317,Z1349,Z1349⟩,⟨(R (R Z2157 u46 46) u58 58),Z6754,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u127 Z3255 127),Z7706,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z650,Z4679,Z650,Z650⟩,⟨Z1553,Z5500,Z1553,Z1553⟩,⟨(R u126 Z2391 126),(R Z6897 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩,⟨⟨(R Z887 u20 20),Z5021,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1758,Z5705,Z1758,Z1758⟩,⟨Z2667,(R (R Z7066 u74 74) u116 116),Z2667,Z2667⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4154 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5162 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7309,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4399,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1379,Z5358,Z1379,Z1379⟩,⟨Z2213,Z6780,Z2213,Z2213⟩,⟨Z3352,Z7807,Z3352,Z3352⟩⟩,⟨⟨Z702,(R (R Z4911 u20 20) u84 84),Z702,Z702⟩,⟨(R u96 Z1633 96),Z5548,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u57 Z2518 57),Z6923,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨(R Z940 u20 20),(R (R Z5065 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1799,Z5758,Z1799,Z1799⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7108 u74 74),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5071 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1815,Z5777,Z1815,Z1815⟩,⟨Z2749,(R Z7133 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z267,(R (R Z4170 u20 20) u84 84),Z267,Z267⟩,⟨(R u71 Z1174 71),(R (R Z5169 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z6466,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7320,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4416,Z519,Z519⟩,⟨Z1388,Z5371,Z1388,Z1388⟩,⟨(R Z2236 u111 111),Z6787,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3373⟩,⟨⟨(R u7 Z710 7),(R (R Z4918 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1640 96),Z5563,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2544 121),(R Z6930 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,(R (R Z5093 u20 20) u84 84),Z1070,Z1070⟩,⟨(R u104 Z1845 104),Z5814,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2812 126),Z7174,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4219,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6716,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u121 Z3046 121),Z7468,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z556 12),Z4519,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1447,Z5428,Z1447,Z1447⟩,⟨(R u12 Z2262 12),Z6842,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3443⟩,⟨⟨(R (R Z782 u32 32) u48 48),Z4954,(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),Z6988,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z5127 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1903,Z5982,Z1903,Z1903⟩,⟨(R u127 Z2859 127),(R Z7236 u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4279,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5273,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),(R Z6742 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7603 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z625,Z4581,Z625,Z625⟩,⟨(R Z1499 u125 125),Z5471,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6885 u74 74),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,Z3503⟩,⟨⟨(R u65 Z849 65),Z4997,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5684,Z1743,Z1743⟩,⟨Z2655,(R (R Z7051 u74 74) u116 116),Z2655,Z2655⟩,Z3738⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4127 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1137 7),(R (R Z5148 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1954 104),Z6194,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2920 104),Z7294,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z387,Z4332,Z387,Z387⟩,⟨Z1366,Z5324,Z1366,Z1366⟩,⟨Z2173,Z6760,Z2173,Z2173⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7746 u116 116),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z657,Z4688,Z657,Z657⟩,⟨(R u96 Z1580 96),Z5522,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2426 u48 48) u63 63),Z6902,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3564⟩,⟨⟨Z908,Z5042,Z908,Z908⟩,⟨Z1763,Z5723,Z1763,Z1763⟩,⟨Z2674,(R Z7073 u74 74),Z2674,Z2674⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5077 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1820,Z5786,Z1820,Z1820⟩,⟨Z2761,(R (R Z7143 u74 74) u116 116),Z2761,Z2761⟩⟩,⟨⟨Z290,(R (R Z4178 u20 20) u84 84),Z290,Z290⟩,⟨(R Z1205 u20 20),(R (R Z5180 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2016 71),(R Z6562 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7375 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z543 u76 76),Z4475,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1392,Z5379,Z1392,Z1392⟩,⟨(R Z2240 u111 111),Z6794,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3385⟩,⟨⟨(R u7 Z719 7),Z4925,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1649 96),Z5578,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2560,Z6939,Z2560,Z2560⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4056,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1075,(R (R Z5098 u20 20) u84 84),Z1075,Z1075⟩,⟨(R u104 Z1851 104),Z5835,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2818 126),Z7191,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4243,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),Z5223,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2075 104),Z6725,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7486 u111 111) u116 116),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u12 Z560 12),Z4539,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5445,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2276,Z6847,Z2276,Z2276⟩,Z3452⟩,⟨⟨(R u96 Z798 96),Z4962,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1703 65),Z5667,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2618,(R Z7037 u74 74),Z2618,Z2618⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R Z5132 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1920,Z6014,Z1920,Z1920⟩,⟨Z2864,(R Z7255 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z340 7),Z4292,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1337 u74 74),Z5283,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u121 Z2123 121),(R Z6747 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),Z7639,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z635,Z4602,Z635,Z635⟩,⟨(R u126 Z1536 126),Z5479,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6889 u74 74),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3519⟩,⟨⟨(R u65 Z856 65),Z5009,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1750,Z5695,Z1750,Z1750⟩,⟨Z2659,(R Z7058 u74 74),Z2659,Z2659⟩,Z3754⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4132 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5153 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z1962 104),(R Z6286 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2941 57),Z7299,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4348,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,Z5337,Z1370,Z1370⟩,⟨(R Z2187 u74 74),Z6764,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3321,(R Z7764 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4712,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5527,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6907,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3570⟩,⟨⟨(R Z912 u84 84),(R (R Z5057 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1788,Z5744,Z1788,Z1788⟩,⟨Z2683,(R Z7078 u74 74),Z2683,Z2683⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1038,(R (R Z5082 u20 20) u84 84),Z1038,Z1038⟩,⟨Z1827,Z5794,Z1827,Z1827⟩,⟨(R Z2769 u125 125),(R Z7154 u74 74),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z296,(R (R Z4182 u20 20) u84 84),Z296,Z296⟩,⟨(R u96 Z1217 96),(R (R Z5185 u20 20) u84 84),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6638,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z3018,(R Z7442 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z548 12),Z4484,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1398,Z5388,Z1398,Z1398⟩,⟨Z2245,Z6811,Z2245,Z2245⟩,Z3415⟩,⟨⟨(R u7 Z725 7),Z4935,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5584,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6947,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5104 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1871,Z5858,Z1871,Z1871⟩,⟨(R Z2847 u63 63),Z7198,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4256,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z5249,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z6733 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),Z7518,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4547,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1481,Z5450,Z1481,Z1481⟩,⟨(R u112 Z2285 112),(R Z6861 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3458⟩,⟨⟨Z811,Z4973,Z811,Z811⟩,⟨Z1718,Z5672,Z1718,Z1718⟩,⟨Z2626,(R Z7042 u74 74),Z2626,Z2626⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4104,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R (R Z5136 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1924,(R Z6094 u116 116),Z1924,Z1924⟩,⟨(R u127 Z2869 127),Z7266,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4301,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5308,Z1341,Z1341⟩,⟨Z2131,Z6751,Z2131,Z2131⟩,⟨(R u126 Z3208 126),(R Z7676 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z646,Z4639,Z646,Z646⟩,⟨(R u126 Z1544 126),Z5494,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6893 u74 74),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3531⟩,⟨⟨Z882,Z5017,Z882,Z882⟩,⟨Z1755,Z5700,Z1755,Z1755⟩,⟨(R Z2663 u116 116),(R Z7062 u74 74),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4147 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5159 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1969,(R Z6342 u116 116),Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7305 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4364,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,Z5354,Z1376,Z1376⟩,⟨Z2198,Z6773,Z2198,Z2198⟩,⟨Z3337,(R Z7801 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z693,(R (R Z4905 u20 20) u84 84),Z693,Z693⟩,⟨(R u127 Z1595 127),Z5539,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩,⟨⟨(R Z916 u84 84),(R (R Z5062 u20 20) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1794,Z5753,Z1794,Z1794⟩,⟨Z2719,(R Z7085 u74 74),Z2719,Z2719⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R (R Z5086 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1834,Z5808,Z1834,Z1834⟩,⟨(R u126 Z2803 126),(R (R Z7161 u74 74) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4196,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1231 u84 84),Z5193,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z6702 u111 111) u116 116),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u57 Z3032 57),(R Z7451 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z552 12),Z4500,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1424,Z5403,Z1424,Z1424⟩,⟨(R u12 Z2252 12),(R Z6826 u111 111),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3430⟩,⟨⟨(R u71 Z742 71),Z4947,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5657,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6972,Z2596,Z2596⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R Z5110 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1895,Z5869,Z1895,Z1895⟩,⟨Z2852,Z7223,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z331 71),Z4272,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5254,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u57 Z2099 57),(R Z6738 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 Z3089 64),(R Z7544 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z599,Z4570,Z599,Z599⟩,⟨(R Z1495 u125 125),Z5462,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6867 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u65 Z840 65),Z4992,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z5677,Z1729,Z1729⟩,⟨Z2634,(R Z7046 u74 74),Z2634,Z2634⟩,Z3718⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,⟨Z1128,(R (R Z5143 u20 20) u84 84),Z1128,Z1128⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6114 u74 74),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2885,(R Z7276 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4316,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1358,Z5318,Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),Z6755,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7710 u116 116),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z651,Z4680,Z651,Z651⟩,⟨(R Z1574 u32 32),Z5501,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2393 126),(R (R Z6898 u74 74) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩,⟨⟨Z895,Z5025,Z895,Z895⟩,⟨Z1759,Z5714,Z1759,Z1759⟩,⟨Z2668,(R Z7069 u74 74),Z2668,Z2668⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4156 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5163 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7310,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4407,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1381,Z5360,Z1381,Z1381⟩,⟨Z2219,Z6782,Z2219,Z2219⟩,⟨Z3353,(R Z7813 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R Z703 u74 74),(R (R Z4913 u20 20) u84 84),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u96 Z1634 96),Z5549,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2535 121),Z6924,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨(R Z942 u20 20),(R (R Z5067 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,Z5759,Z1805,Z1805⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7128 u74 74),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R Z5073 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1816,Z5780,Z1816,Z1816⟩,⟨Z2755,(R (R Z7134 u74 74) u111 111),Z2755,Z2755⟩⟩,⟨⟨Z268,(R (R Z4171 u20 20) u84 84),Z268,Z268⟩,⟨(R u71 Z1175 71),(R (R Z5170 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6478,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2962 121),Z7333,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,Z4472,Z535,Z535⟩,⟨Z1389,Z5373,Z1389,Z1389⟩,⟨(R Z2237 u111 111),Z6789,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3378⟩,⟨⟨(R u7 Z713 7),(R (R Z4919 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1643 96),Z5564,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2547 121),Z6934,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1072,(R (R Z5094 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1846,Z5825,Z1846,Z1846⟩,⟨(R u126 Z2813 126),Z7176,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4220,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),Z5210,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u104 Z2072 104),Z6717,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3047 121),(R Z7472 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z557 12),Z4524,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1459,Z5429,Z1459,Z1459⟩,⟨(R u112 Z2269 112),Z6844,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3446⟩,⟨⟨(R u96 Z787 96),Z4956,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1698 65),Z5663,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R Z6990 u116 116),Z2611,Z2611⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4087,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1112,(R (R Z5128 u20 20) u84 84),Z1112,Z1112⟩,⟨Z1905,Z5990,Z1905,Z1905⟩,⟨(R u127 Z2860 127),Z7249,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4280,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1316,Z5274,Z1316,Z1316⟩,⟨(R u121 Z2117 121),(R Z6744 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7605,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z628,Z4591,Z628,Z628⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5473,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6886 u74 74),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3505⟩,⟨⟨(R u65 Z851 65),Z4998,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5685,Z1744,Z1744⟩,⟨Z2656,(R Z7054 u74 74),Z2656,Z2656⟩,Z3739⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4128 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5149 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1955,Z6202,Z1955,Z1955⟩,⟨(R (R Z2926 u116 116) u128 128),Z7295,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4336,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,Z5325,Z1367,Z1367⟩,⟨Z2183,(R Z6761 u111 111),Z2183,Z2183⟩,⟨Z3317,Z7747,Z3317,Z3317⟩⟩,⟨⟨Z663,Z4700,Z663,Z663⟩,⟨(R u96 Z1581 96),Z5523,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2427 u63 63),Z6903,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3566⟩,⟨⟨Z909,Z5044,Z909,Z909⟩,⟨Z1764,Z5738,Z1764,Z1764⟩,⟨Z2677,(R Z7074 u74 74),Z2677,Z2677⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1024,(R (R Z5078 u20 20) u84 84),Z1024,Z1024⟩,⟨Z1821,Z5790,Z1821,Z1821⟩,⟨Z2764,(R Z7146 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z293,(R (R Z4179 u20 20) u84 84),Z293,Z293⟩,⟨(R Z1206 u32 32),(R (R Z5181 u20 20) u84 84),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u71 Z2019 71),Z6602,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7405,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z544 u76 76),Z4476,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1393,Z5380,Z1393,Z1393⟩,⟨(R Z2241 u111 111),Z6795,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3386⟩,⟨⟨(R u7 Z720 7),Z4928,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5579,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2570,Z6940,Z2570,Z2570⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4058,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5099 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u104 Z1855 104),Z5854,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2821,Z7192,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z324 71),Z4245,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),Z5232,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6729 u116 116),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7506,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u12 Z561 12),Z4540,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5446,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u112 Z2279 112),Z6856,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3454⟩,⟨⟨(R u112 Z799 112),Z4963,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u65 Z1704 65),Z5668,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,(R Z7038 u74 74),Z2619,Z2619⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4099,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R (R Z5133 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1921,(R Z6022 u116 116),Z1921,Z1921⟩,⟨(R u127 Z2865 127),Z7261,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4294,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1338 u74 74),Z5300,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u121 Z2125 121),Z6748,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3205 126),(R Z7641 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z637,Z4627,Z637,Z637⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5483,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u126 Z2380 126),(R Z6890 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3524⟩,⟨⟨Z864,Z5010,Z864,Z864⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨(R Z2660 u116 116),(R Z7059 u74 74),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4136 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5154 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z1963 104),Z6294,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2945 57),Z7300,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1372,Z5338,Z1372,Z1372⟩,⟨(R Z2188 u74 74),Z6765,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3322,(R Z7774 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4715,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5528,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6915 u116 116),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3572⟩,⟨⟨(R Z913 u84 84),(R (R Z5058 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1789,Z5745,Z1789,Z1789⟩,⟨(R Z2689 u20 20),(R (R Z7080 u74 74) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1041,(R (R Z5083 u20 20) u84 84),Z1041,Z1041⟩,⟨Z1828,Z5804,Z1828,Z1828⟩,⟨(R Z2770 u125 125),(R (R Z7155 u74 74) u111 111),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z297,(R (R Z4183 u20 20) u84 84),Z297,Z297⟩,⟨(R u96 Z1222 96),(R (R Z5187 u20 20) u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u104 Z2059 104),(R Z6646 u116 116),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z3020 57),Z7446,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z549 12),Z4491,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u12 Z1404 12),Z5391,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u12 Z2246 12),(R Z6816 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3424⟩,⟨⟨(R u71 Z733 71),Z4937,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5653,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6953,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R (R Z5105 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1873,Z5860,Z1873,Z1873⟩,⟨Z2848,(R Z7200 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z328 71),Z4260,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5250,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z6735 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7520 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z565 12),Z4548,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1484,Z5451,Z1484,Z1484⟩,⟨(R Z2292 u76 76),Z6863,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3469⟩,⟨⟨(R u1 Z814 1),Z4976,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,Z5674,Z1723,Z1723⟩,⟨Z2629,(R Z7043 u74 74),Z2629,Z2629⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4107,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,(R (R Z5138 u20 20) u84 84),Z1125,Z1125⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6102 u74 74),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2874,(R Z7270 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4303,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1346,Z5315,Z1346,Z1346⟩,⟨Z2136,Z6752,Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R Z7683 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z647,Z4640,Z647,Z647⟩,⟨(R u126 Z1545 126),Z5496,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6894 u74 74),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3533⟩,⟨⟨Z883,Z5018,Z883,Z883⟩,⟨Z1756,Z5702,Z1756,Z1756⟩,⟨(R Z2664 u116 116),(R Z7064 u74 74),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4148 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5160 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1975,Z6354,Z1975,Z1975⟩,⟨(R u121 Z2949 121),Z7307,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4380,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1377,Z5355,Z1377,Z1377⟩,⟨Z2207,(R Z6776 u111 111),Z2207,Z2207⟩,⟨Z3339,Z7802,Z3339,Z3339⟩⟩,⟨⟨(R Z699 u74 74),(R (R Z4906 u20 20) u84 84),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨(R u127 Z1597 127),Z5540,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2512 57),Z6921,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨Z917,(R (R Z5063 u20 20) u84 84),Z917,Z917⟩,⟨Z1796,Z5755,Z1796,Z1796⟩,⟨Z2735,(R Z7089 u74 74),Z2735,Z2735⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R (R Z5088 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1838,Z5809,Z1838,Z1838⟩,⟨(R u126 Z2806 126),(R (R Z7168 u74 74) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4211,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5196,Z1235,Z1235⟩,⟨(R u112 (R u104 Z2067 104) 112),(R Z6713 u74 74),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z3033 57),(R Z7459 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4504,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u96 Z1427 96),Z5413,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2256,(R Z6827 u116 116),Z2256,Z2256⟩,Z3433⟩,⟨⟨(R u71 Z745 71),Z4949,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z5658,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z6976,Z2605,Z2605⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R Z5111 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1897,(R Z5958 u74 74),Z1897,Z1897⟩,⟨(R u127 Z2853 127),(R Z7225 u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4274,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5255,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u57 Z2100 57),(R Z6739 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3091,Z7593,Z3091,Z3091⟩⟩,⟨⟨Z609,Z4575,Z609,Z609⟩,⟨(R Z1496 u125 125),Z5464,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6871 u111 111),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u65 Z843 65),Z4993,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1731,Z5678,Z1731,Z1731⟩,⟨Z2635,(R Z7047 u74 74),Z2635,Z2635⟩,Z3733⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4116,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1129,(R (R Z5144 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u104 Z1951 104),(R Z6130 u74 74),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u64 Z2896 64),Z7279,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4322,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1362,Z5319,Z1362,Z1362⟩,⟨(R (R Z2161 u46 46) u58 58),Z6756,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7720 u111 111),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z652,Z4683,Z652,Z652⟩,⟨(R (R Z1577 u32 32) u63 63),Z5503,(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u126 Z2394 126),(R (R Z6899 u74 74) u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩,⟨⟨Z897,Z5026,Z897,Z897⟩,⟨Z1760,Z5715,Z1760,Z1760⟩,⟨Z2669,(R Z7070 u74 74),Z2669,Z2669⟩,Z3783⟩⟩,⟨⟨⟨Z247,(R (R Z4160 u20 20) u84 84),Z247,Z247⟩,⟨(R u71 Z1169 71),(R (R Z5166 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z6386,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7311,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,Z4408,Z459,Z459⟩,⟨Z1384,Z5361,Z1384,Z1384⟩,⟨Z2224,Z6783,Z2224,Z2224⟩,⟨Z3357,(R (R Z7815 u111 111) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z704 u74 74),(R (R Z4915 u20 20) u84 84),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R u96 Z1635 96),Z5553,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 Z2538 121),Z6925,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3595⟩,⟨⟨Z943,(R (R Z5068 u20 20) u84 84),Z943,Z943⟩,⟨Z1808,Z5765,Z1808,Z1808⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7129 u74 74),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28882 ok28882)
