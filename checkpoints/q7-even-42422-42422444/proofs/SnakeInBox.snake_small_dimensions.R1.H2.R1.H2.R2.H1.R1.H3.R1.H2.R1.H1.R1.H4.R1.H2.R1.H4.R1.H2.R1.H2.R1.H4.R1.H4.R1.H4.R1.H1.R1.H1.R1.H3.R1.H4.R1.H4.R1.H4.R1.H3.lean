import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s16824 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855491096656953032756) (lf 155653) (lf 155653)) (node (lf 8633913991695816810634) (lf 7674737335355692335136) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1728659) (lf 3539301)) (node (node (lf 647215) (lf 125351037239368) (lf 647215) (lf 647215)) (lf 3959873587) (lf 1108012517094375590) (lf 981883684142137396)) (node (node (lf 1319061) (lf 8781280757807751200776) (lf 1319061) (lf 1319061)) (lf 12685058205) (lf 1085498367919390896) (lf 119854821228555)) (node (node (lf 864779649745649808) (lf 7674737322161552801800) (lf 864779649745649808) (lf 864779649745649808)) (lf 98531217821735768159698950) (lf 3260687) (lf 8634103132980131954716))) (node (node (node (lf 7158066364012550996100) (lf 1026920777310273590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 7674737344151785357360) (lf 103915460059277) (lf 103915460059277)) (lf 122060489244874) (lf 3375481)) (node (node (lf 7600842271574581133446) (lf 128649974775894) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 101716973740181) (lf 1630363545429098538) (lf 100064887046198)) (node (node (lf 120409073901723) (lf 828744803935240200) (lf 120409073901723) (lf 120409073901723)) (lf 12819325087) (lf 8121147495) (lf 1053967666459263076)) (node (node (lf 12148056227) (lf 828755799320117260) (lf 12148056227) (lf 12148056227)) (lf 12175328513094792527882) (lf 3244321) (lf 94564443144236))) (node (node (node (lf 73735) (lf 981886979791339578) (lf 73735) (lf 73735)) (lf 12819243183) (lf 1585320401457250336) (lf 85770967253020)) (node (node (lf 1812127763) (lf 1053962167626055770) (lf 1812127763) (lf 1812127763)) (lf 9076653868811560468630) (lf 1941733) (lf 1053944574500093963)) (node (node (lf 846764701413228692) (lf 7305631303900850290696) (lf 846764701413228692) (lf 846764701413228692)) (lf 141300197695665) (lf 17248936159) (lf 810733699665920028)) (node (node (lf 10847144907794593103878) (lf 7674737328758622568468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114362766885004) (lf 3424565) (lf 8486322028001467220020))) (node (node (node (lf 1400971) (lf 981890279936835648) (lf 1400971) (lf 1400971)) (lf 16174686383) (lf 1603336999258325028) (lf 94567060275244)) (node (node (lf 1286293) (lf 1053968764695822438) (lf 1286293) (lf 1286293)) (lf 103916399583387) (lf 131407411994831) (lf 125353386082376)) (node (node (lf 12819095703) (lf 7231916385199915925512) (lf 12819095703) (lf 12819095703)) (lf 14161600707) (lf 3227907) (lf 85768350007324)) (node (node (lf 101166882259080) (lf 7010528444612839030810) (lf 101166882259080) (lf 101166882259080)) (lf 16040714443) (lf 3473729) (lf 8412697181293080428596)))) (node (node (node (node (lf 1106053) (lf 8412553067204515938358) (lf 1106053) (lf 1106053)) (node (lf 26941055131685) (lf 909828290939273254) (lf 26941055131685) (lf 26941055131685)) (lf 1728661) (lf 3539307)) (node (node (lf 1302673) (lf 8053850184) (lf 1302673) (lf 1302673)) (lf 12148170899) (lf 8121016421) (lf 1035926877187244043)) (node (node (lf 1515681) (lf 6124985639985762959368) (lf 1515681) (lf 1515681)) (lf 35738356244535) (lf 974899) (lf 125353654517856)) (node (node (lf 11476967587) (lf 8191291192222633558024) (lf 11476967587) (lf 11476967587)) (lf 1035941177349128326) (lf 3195157) (lf 1035913684256079900))) (node (node (node (lf 1409392645) (lf 100063611977782) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 891820490707484740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 794715) (lf 3506553)) (node (node (lf 5435957261) (lf 1080989262411497558) (lf 5435957261) (lf 5435957261)) (lf 846776247694688404) (lf 1071986469458690250) (lf 1053942375476805643)) (node (node (lf 8043618172539944263818) (lf 7674521149379438624776) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1581121) (lf 7986667575) (lf 125352379449355)) (node (node (lf 11611185285) (lf 7305793435686459179020) (lf 11611185285) (lf 11611185285)) (lf 15772246211) (lf 3195179) (lf 981879284820557868))) (node (node (node (lf 1237127) (lf 102262635233338) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 7181492323) (lf 85771235885084)) (node (node (lf 10403111059) (lf 1080989262411497568) (lf 10403111059) (lf 10403111059)) (lf 12953526455) (lf 62129856929895) (lf 105562444988480)) (node (node (lf 2214846491) (lf 8781370829800298774536) (lf 2214846491) (lf 2214846491)) (lf 9445602264933595480224) (lf 16577716415) (lf 8486313007608072929308)) (node (node (lf 8486322024707295297670) (lf 882806692101259286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436465223) (lf 3359031) (lf 864790090944610356))) (node (node (node (lf 9887652990688889487364) (lf 8855464081656258527296) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 16174686381) (lf 125909249589412) (lf 1026915279751708683)) (node (node (lf 99516339626117) (lf 5534653800828964536328) (lf 99516339626117) (lf 99516339626117)) (lf 855787295844221082) (lf 16040911055) (lf 131950455947336)) (node (node (lf 53330676293663) (lf 882806691161735176) (lf 53330676293663) (lf 53330676293663)) (lf 8338874188302428700867) (lf 3547567) (lf 85769960620060)) (node (node (lf 90067113590792198824411146) (lf 891813891624452122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1712209) (lf 3211591) (lf 1026919677798645812)))) (node (node (node (node (lf 1597573) (lf 100063611781174) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458380) (lf 7674638261661448142890) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 52232641372183) (lf 3342703)) (node (node (lf 1433739) (lf 125352379449416) (lf 1433739) (lf 1433739)) (lf 12550824099) (lf 8121016393) (lf 98965107179572)) (node (node (lf 85231410240267290920763402) (lf 7453151213295266594824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12953575611) (lf 2023651) (lf 131948912312331)) (node (node (lf 12013854883) (lf 828747003226963980) (lf 12013854883) (lf 12013854883)) (lf 44535120453641) (lf 3227927) (lf 8486313016404165951532))) (node (node (node (lf 13221568645) (lf 1035927977907241014) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 7453376426261984362564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 53332690034775) (lf 3416479)) (node (node (lf 11879456909) (lf 1053962166686449754) (lf 11879456909) (lf 11879456909)) (lf 34638307581975) (lf 1071985919098699946) (lf 102263641669690)) (node (node (lf 18143888236557) (lf 7305604282303086018568) (lf 18143888236557) (lf 18143888236557)) (lf 1441187619047604256) (lf 25233924214) (lf 126452897874022)) (node (node (lf 15369281669) (lf 7010456383720266088468) (lf 15369281669) (lf 15369281669)) (lf 8634058124478159274122) (lf 3391789) (lf 94566053838892))) (node (node (node (lf 1187977) (lf 1035930176930496570) (lf 1187977) (lf 1187977)) (lf 8781505959783715651750) (lf 15369789603) (lf 1035913683047514123)) (node (node (lf 1220629) (lf 128650914381920) (lf 1220629) (lf 1220629)) (lf 1515701) (lf 132507192090855) (lf 1035933474257109003)) (node (node (lf 4228112407) (lf 828753600028393480) (lf 4228112407) (lf 4228112407)) (lf 5033730115) (lf 140753998954686) (lf 8486322014807327686684)) (node (node (lf 11879637129) (lf 7674737329858134196246) (lf 11879637129) (lf 11879637129)) (lf 6375989319) (lf 3391803) (lf 1026919677798449204))) (node (node (node (lf 10537279629) (lf 125351037157448) (lf 10537279629) (lf 10537279629)) (lf 12953460881) (lf 7449927719) (lf 1080958476085461003)) (node (node (lf 10256632915856606773254) (lf 6272523563778688778248) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12953559227) (lf 1657386792661942320) (lf 125351037157387)) (node (node (lf 10625756950164884652048) (lf 999900281473581064) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15369543875) (lf 3227913) (lf 8855419025868775440412)) (node (node (lf 102815948431523) (lf 7305649331493499338784) (lf 102815948431523) (lf 102815948431523)) (lf 16174948559) (lf 3359063) (lf 98964100350004)))) (node (node (node (node (lf 1335435) (lf 8412697182392592056374) (lf 1335435) (lf 1335435)) (node (lf 103915728511147) (lf 7453340383171314171946) (lf 103915728511147) (lf 103915728511147)) (lf 52232909840411) (lf 3391859)) (node (node (lf 1695879) (lf 128650914381896) (lf 1695879) (lf 1695879)) (lf 169328347856932) (lf 8121098313) (lf 864791188308672523)) (node (node (lf 102814874558611) (lf 5682272789415183171592) (lf 102814874558611) (lf 102814874558611)) (lf 12953575583) (lf 1859763) (lf 1035953267681312868)) (node (node (lf 8338730055520019054755) (lf 7010483400919983849484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4899512329) (lf 3244315) (lf 1026915279751938092))) (node (node (node (lf 11074183301) (lf 1026922976333332538) (lf 11074183301) (lf 11074183301)) (lf 3154468903) (lf 122610177917086) (lf 126452897726475)) (node (node (lf 14027071633) (lf 8634103167064992415834) (lf 14027071633) (lf 14027071633)) (lf 9076653869361651925158) (lf 15906726061) (lf 102263910301754)) (node (node (lf 86322065875085) (lf 6493974564656153624584) (lf 86322065875085) (lf 86322065875085)) (lf 106115691323553) (lf 17181802684) (lf 128650914381835)) (node (node (lf 1368103) (lf 828759098391920660) (lf 1368103) (lf 1368103)) (lf 15906513093) (lf 3178801) (lf 1035922480349102124))) (node (node (node (lf 352267) (lf 1035933474257174592) (lf 352267) (lf 352267)) (lf 11879702701) (lf 15772442819) (lf 85771236081692)) (node (node (lf 99516339626131) (lf 1035953266674679908) (lf 99516339626131) (lf 99516339626131)) (lf 1414164371814629402) (lf 16175194343) (lf 119855827861576)) (node (node (lf 14966595743) (lf 828755799051681800) (lf 14966595743) (lf 14966595743)) (lf 13624713411) (lf 2105537) (lf 837755299040804892)) (node (node (lf 101166882275492) (lf 828752501724708890) (lf 101166882275492) (lf 101166882275492)) (lf 14966989007) (lf 3350935) (lf 98964100153396))) (node (node (node (lf 11610988677) (lf 1026940568519524424) (lf 11610988677) (lf 11610988677)) (lf 8855301943827497320592) (lf 135805726941351) (lf 837768490630152203)) (node (node (lf 819742003734659206) (lf 7305541231908302716936) (lf 819742003734659206) (lf 819742003734659206)) (lf 12953559221) (lf 132507057660081) (lf 1026940568519524363)) (node (node (lf 10805813393) (lf 7305793433487435923464) (lf 10805813393) (lf 10805813393)) (lf 15369543813) (lf 3244301) (lf 1053928081825988636)) (node (node (lf 129205167055019) (lf 882806692772347936) (lf 129205167055019) (lf 129205167055019)) (lf 6107619411) (lf 3514795) (lf 1026919679140855860))))) (node (node (node (node (node (lf 286725) (lf 1053941276905127988) (lf 286725) (lf 286725)) (node (lf 8633913990596238000266) (lf 7674737337554715590692) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14698569923) (lf 3391851)) (node (node (lf 81605370723245044590002182) (lf 126450683084872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12282405043) (lf 1108016365720617126) (lf 98965375418420)) (node (node (lf 1220745) (lf 5534689829625983565832) (lf 1220745) (lf 1220745)) (lf 12684992669) (lf 9445818464107209818288) (lf 119856096542810)) (node (node (lf 2617548835) (lf 8191246156226359771144) (lf 2617548835) (lf 2617548835)) (lf 113263053914246) (lf 3293455) (lf 8855464061865049227292))) (node (node (node (lf 872488965) (lf 1035927976699232310) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 882809992917844030) (lf 97318390243469) (lf 97318390243469)) (lf 122060489244826) (lf 3408249)) (node (node (lf 1140957193) (lf 131948912312406) (lf 1140957193) (lf 1140957193)) (lf 846777897163571364) (lf 1630363545428901930) (lf 1026920777309929483)) (node (node (lf 120409073868947) (lf 7231799291609604079624) (lf 120409073868947) (lf 120409073868947)) (lf 12819292335) (lf 8121147479) (lf 1080989262411497483)) (node (node (lf 15369281699) (lf 7305676342096147333132) (lf 15369281699) (lf 15369281699)) (lf 14698537163) (lf 3162407) (lf 981879283209945132))) (node (node (node (lf 188423) (lf 981886981401952314) (lf 188423) (lf 188423)) (lf 16040468655) (lf 1859683) (lf 85771235688476)) (node (node (lf 10134659219) (lf 1080983765390327898) (lf 10134659219) (lf 10134659219)) (lf 106115288719541) (lf 15906676909) (lf 1080966172666970123)) (node (node (lf 846764701413228684) (lf 7453205256490795139080) (lf 846764701413228684) (lf 846764701413228684)) (lf 7121298999747529801888) (lf 17248805055) (lf 8043591149838238384156)) (node (node (lf 15503515811) (lf 7305604289999667413014) (lf 15503515811) (lf 15503515811)) (lf 129756332376204) (lf 3473717) (lf 837768493180338228))) (node (node (node (lf 1663115) (lf 1026926274868412480) (lf 1663115) (lf 1663115)) (lf 132504104607919) (lf 125909316706469) (lf 94562832187403)) (node (node (lf 12147925125) (lf 1080990362460094566) (lf 12147925125) (lf 12147925125)) (lf 105015911276699) (lf 131407411994799) (lf 125353654517832)) (node (node (lf 14966579351) (lf 7305703361494888349704) (lf 14966579351) (lf 14966579351)) (lf 15235342531) (lf 3293443) (lf 1026906483658915868)) (node (node (lf 1400875) (lf 7305676349792728727578) (lf 1400875) (lf 1400875)) (lf 14966972615) (lf 3506497) (lf 8634058110177997701172)))) (node (node (node (node (lf 1138821) (lf 100062001168438) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 7305793449980110340134) (lf 26941055131661) (lf 26941055131661)) (lf 1613973) (lf 3211631)) (node (node (lf 1433745) (lf 1035953265466703944) (lf 1433745) (lf 1433745)) (lf 12550856883) (lf 6913040457) (lf 1053941277911760948)) (node (node (lf 828750302433935496) (lf 828743704423596040) (lf 828750302433935496) (lf 828750302433935496)) (lf 35738356244511) (lf 811059) (lf 126452897726560)) (node (node (lf 12013838499) (lf 8781587002582412951560) (lf 12013838499) (lf 12013838499)) (lf 44535120453701) (lf 3227925) (lf 1053928082765594652))) (node (node (node (lf 2483200005) (lf 8486529194683838267446) (lf 2483200005) (lf 2483200005)) (node (lf 8707655931444491223180) (lf 999906881764573252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 745501) (lf 3539321)) (node (node (lf 2214731785) (lf 125352379449430) (lf 2214731785) (lf 2214731785)) (lf 846777897163456660) (lf 1071986469458690218) (lf 1080963973643681803)) (node (node (lf 8043618172539877081226) (lf 5903651732698609958920) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 35738356162593) (lf 2023655) (lf 125353654681700)) (node (node (lf 15369347237) (lf 7453376395475658784780) (lf 15369347237) (lf 15369347237)) (lf 15772377291) (lf 3244331) (lf 1026915279752134700))) (node (node (node (lf 1368199) (lf 8486529196882861523002) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 15504023779) (lf 1026906483658555403)) (node (node (lf 12013756563) (lf 125352379449440) (lf 12013756563) (lf 12013756563)) (lf 1515703) (lf 110620845065368920025317422) (lf 1026926274868150283)) (node (node (lf 2214846487) (lf 828752500516749320) (lf 2214846487) (lf 2214846487)) (lf 9445602264933327044768) (lf 16040845503) (lf 8633886960198017777692)) (node (node (lf 11879637157) (lf 891813891356016662) (lf 11879637157) (lf 11879637157)) (lf 5302214727) (lf 3408183) (lf 8486367063997741006900))) (node (node (node (lf 86321394720901) (lf 1026926276210622528) (lf 86321394720901) (lf 86321394720901)) (lf 106114751766673) (lf 1062975421309026468) (lf 1026915282369413164)) (node (node (lf 10537312389) (lf 5682227753418909384712) (lf 10537312389) (lf 10537312389)) (lf 855787295844155546) (lf 16040911023) (lf 131950724382792)) (node (node (lf 53330676293661) (lf 891813890416492552) (lf 53330676293661) (lf 53330676293661)) (lf 1613893) (lf 3383707) (lf 8412697168098940895260)) (node (node (lf 90068884478223274941366282) (lf 7305793443383040573466) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 53331750412361) (lf 3162443) (lf 1035926877187604532)))) (node (node (node (node (lf 1204359) (lf 981884780365398070) (lf 1204359) (lf 1204359)) (node (lf 1351104630041640972) (lf 855785095679164458) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 12618104422856248672326) (lf 3457393)) (node (node (lf 1695883) (lf 1080990361923141704) (lf 1695883) (lf 1695883)) (lf 12550824083) (lf 8121098341) (lf 98964099989515)) (node (node (lf 85232590831888008332066826) (lf 7674512142180183867400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 106115691372703) (lf 2023635) (lf 9060679776)) (node (node (lf 15235080355) (lf 7010456379322219577356) (lf 15235080355) (lf 15235080355)) (lf 4899528713) (lf 3277079) (lf 819749696624312364))) (node (node (node (lf 10000375941) (lf 1053942376416755766) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 8781541999571487998020) (lf 3288719403) (lf 3288719403)) (lf 52232909938767) (lf 3383707)) (node (node (lf 14026940557) (lf 1080983764853325914) (lf 14026940557) (lf 14026940557)) (lf 11437512784544503578662) (lf 16175177963) (lf 102259413696523)) (node (node (lf 15944730714125) (lf 7674539163777948139528) (lf 15944730714125) (lf 15944730714125)) (lf 175926222913568) (lf 2105581) (lf 126451891093515)) (node (node (lf 99517413499013) (lf 7305604288900155785236) (lf 99517413499013) (lf 99517413499013)) (lf 14027415749) (lf 3440941) (lf 8486529189186280128556))) (node (node (node (lf 1138699) (lf 1053944575440011322) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 15772475619) (lf 1035913685531148316)) (node (node (lf 1243008891726479364) (lf 131949449314400) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 1581241) (lf 16175194347) (lf 105561169854475)) (node (node (lf 6375596055) (lf 7231871349203642138632) (lf 6375596055) (lf 6375596055)) (lf 5033746499) (lf 140753462083774) (lf 819740902141902876)) (node (node (lf 12416589989) (lf 828750302701420570) (lf 12416589989) (lf 12416589989)) (lf 7449731143) (lf 3440955) (lf 1035926877187407924))) (node (node (node (lf 11611021453) (lf 126450683002952) (lf 11611021453) (lf 11611021453)) (lf 16174817457) (lf 6912794663) (lf 94567060668460)) (node (node (lf 10256777031044682629126) (lf 6493884492663606050824) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12685107381) (lf 141303419363537) (lf 126450683002891)) (node (node (lf 10625756967207516225552) (lf 7231979435594699227144) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1876165) (lf 3293449) (lf 981870488727535644)) (node (node (lf 129204227498147) (lf 7305658338692754096160) (lf 129204227498147) (lf 129204227498147)) (lf 16174948497) (lf 3490135) (lf 8486529193584326639668)))) (node (node (node (node (lf 1335443) (lf 8634058111277509328950) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 7674737340853250474026) (lf 97318390292621) (lf 97318390292621)) (lf 122610245066955) (lf 3424627)) (node (node (lf 1433759) (lf 131949449314376) (lf 1433759) (lf 1433759)) (lf 169328347856916) (lf 1925227) (lf 100064618414134)) (node (node (lf 120407060603027) (lf 5903633718300100444168) (lf 120407060603027) (lf 120407060603027)) (lf 105015911309471) (lf 1728691) (lf 1035953265466703883)) (node (node (lf 1351717) (lf 7305631306099873546252) (lf 1351717) (lf 1351717)) (lf 5436416009) (lf 3277083) (lf 1035922479140896812))) (node (node (node (lf 13221666949) (lf 1035930175722291258) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 6510338081) (lf 131950455947275)) (node (node (lf 14027202705) (lf 8855464095949909688410) (lf 14027202705) (lf 14027202705)) (lf 9076653869361651925142) (lf 16175177957) (lf 1026922976333217803)) (node (node (lf 103914386186381) (lf 828750301493461000) (lf 103914386186381) (lf 103914386186381)) (lf 141300197744817) (lf 17249001711) (lf 128652189565034)) (node (node (lf 30239724199971) (lf 891813891221798932) (lf 30239724199971) (lf 30239724199971)) (lf 14027366541) (lf 3309873) (lf 1053936878858616876))) (node (node (node (lf 614411) (lf 1080969471201968192) (lf 614411) (lf 614411)) (lf 106114751783085) (lf 15772442787) (lf 810742494416699403)) (node (node (lf 10537312403) (lf 8855491123045232099428) (lf 10537312403) (lf 10537312403)) (lf 1414162721943142426) (lf 16175194319) (lf 119856096297032)) (node (node (lf 10671579287) (lf 7231889363602151653384) (lf 10671579287) (lf 10671579287)) (lf 14161584323) (lf 17248952513) (lf 837755300651417628)) (node (node (lf 96768164659336) (lf 7305649328194964455450) (lf 96768164659336) (lf 96768164659336)) (lf 16040730831) (lf 3375425) (lf 98962489655348))) (node (node (node (lf 11611119757) (lf 1035947767908483144) (lf 11611119757) (lf 11611119757)) (lf 1466419) (lf 1108016365720846534) (lf 864790088797028363)) (node (node (lf 1319063) (lf 7453115184498247565320) (lf 1319063) (lf 1319063)) (lf 12953559213) (lf 141303419117745) (lf 1026940571136852058)) (node (node (lf 12953329821) (lf 7453367386077380771848) (lf 12953329821) (lf 12953329821)) (lf 47833655337027) (lf 3162383) (lf 1080949679992864796)) (node (node (lf 129205167022243) (lf 891813892027105312) (lf 129205167022243) (lf 129205167022243)) (lf 5839151171) (lf 3375461) (lf 8634112153373526245428))))) (node (node (node (node (node (lf 286739) (lf 1080962874669400116) (lf 286739) (lf 286739)) (node (lf 8633913991695749628042) (lf 882806693175001126) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14698569875) (lf 3441003)) (node (node (lf 1187979) (lf 128649974775880) (lf 1187979) (lf 1187979)) (lf 12550840499) (lf 9076870067985174806694) (lf 1026919677798285323)) (node (node (lf 1515669) (lf 5682263782215928414216) (lf 1515669) (lf 1515669)) (lf 7084401006900703232156) (lf 1153054011731607728) (lf 125353386082400)) (node (node (lf 2886000675) (lf 8781541966586139164680) (lf 2886000675) (lf 2886000675)) (lf 1035941177349128326) (lf 3326223) (lf 1026906485001322524))) (node (node (node (lf 1409359877) (lf 1053942375477149750) (lf 1409359877) (lf 1409359877)) (node (lf 103915460010125) (lf 891817192172601406) (lf 103915460010125) (lf 103915460010125)) (lf 122060489179290) (lf 3424633)) (node (node (lf 2214731789) (lf 8053850198) (lf 2214731789) (lf 2214731789)) (lf 846777897163571348) (lf 1630361895557480490) (lf 1026920779927552054)) (node (node (lf 6862900449933387776138) (lf 7305586267904576503816) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12819292319) (lf 8121147447) (lf 1080989264223535204)) (node (node (lf 125905692565667) (lf 7305703363693911605260) (lf 125905692565667) (lf 125905692565667)) (lf 15772278987) (lf 3309863) (lf 8412697176895033917484))) (node (node (node (lf 319495) (lf 1026922976333529146) (lf 319495) (lf 319495)) (lf 11745452199) (lf 6913040483) (lf 981870490002604060)) (node (node (lf 10403094675) (lf 1035953265466703968) (lf 10403094675) (lf 10403094675)) (lf 12416639157) (lf 1941677) (lf 102262634921995)) (node (node (lf 846763051944411276) (lf 7674566185375712411656) (lf 846763051944411276) (lf 846763051944411276)) (lf 9445602264933595545776) (lf 16577847519) (lf 810733701276532764)) (node (node (lf 12282355879) (lf 7305631311597431685142) (lf 12282355879) (lf 12282355879)) (lf 129755929673868) (lf 3506485) (lf 8412553066105004310580))) (node (node (node (lf 1155085) (lf 105561170116672) (lf 1155085) (lf 1155085)) (lf 12953460909) (lf 129757741859012) (lf 981879282806915083)) (node (node (lf 1220741) (lf 1080992561483350122) (lf 1220741) (lf 1220741)) (lf 105015911211163) (lf 16040943823) (lf 126452897726536)) (node (node (lf 14966841503) (lf 7674638242969750470664) (lf 14966841503) (lf 14966841503)) (lf 14161633475) (lf 3318163) (lf 1035913683047874588)) (node (node (lf 58827831877675) (lf 828759098794573850) (lf 58827831877675) (lf 58827831877675)) (lf 16040714439) (lf 3522881) (lf 8855419039062914973748)))) (node (node (node (node (lf 1204357) (lf 1026920777310076982) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 7674737338654227218470) (lf 24741897609229) (lf 24741897609229)) (lf 14094467220) (lf 3285391)) (node (node (lf 1695889) (lf 1053967664244621384) (lf 1695889) (lf 1695889)) (lf 12282388643) (lf 8121098343) (lf 1053941278180196404)) (node (node (lf 1269787) (lf 7231790284410349322248) (lf 1269787) (lf 1269787)) (lf 96111964126363120197550110) (lf 679987) (lf 126450683084811)) (node (node (lf 15235063971) (lf 7010429357724455305228) (lf 15235063971) (lf 15235063971)) (lf 4899528773) (lf 3162391) (lf 1080949680529866780))) (node (node (node (lf 4630683653) (lf 8855464076158700388406) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 936857586492899398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 794653) (lf 3187075)) (node (node (lf 3288473609) (lf 1026940568519573594) (lf 3288473609) (lf 3288473609)) (lf 1499191) (lf 1071986469458493610) (lf 100063611633675)) (node (node (lf 1286173) (lf 828747002958528520) (lf 1286173) (lf 1286173)) (lf 175926223028272) (lf 2023607) (lf 1053968763756265483)) (node (node (lf 12148056197) (lf 7674737324360576057356) (lf 12148056197) (lf 12148056197)) (lf 129207314800843) (lf 3260715) (lf 1053936877919010860))) (node (node (node (lf 1630343) (lf 8855464078357723643962) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 15772459235) (lf 1026906486276390940)) (node (node (lf 14161240211) (lf 1053968763756265568) (lf 14161240211) (lf 14161240211)) (lf 12953526453) (lf 13503521126143666798638) (lf 1026926277485690944)) (node (node (lf 4228128799) (lf 7231862342004387381256) (lf 4228128799) (lf 4228128799)) (lf 9445602263833815416992) (lf 140753999085790) (lf 810733702887145500)) (node (node (lf 12416508069) (lf 909828289865531414) (lf 12416508069) (lf 12416508069)) (lf 6375989323) (lf 3522871) (lf 8633941016587685855284))) (node (node (node (lf 9731940485) (lf 1035933475465379904) (lf 9731940485) (lf 9731940485)) (lf 132504104607917) (lf 129757741613220) (lf 1035922479140667403)) (node (node (lf 12147990677) (lf 5903588682303826657288) (lf 12147990677) (lf 12147990677)) (lf 846779546229620890) (lf 8855513644349823500462) (lf 9060679752)) (node (node (lf 53330676293649) (lf 909828288926007304) (lf 53330676293649) (lf 53330676293649)) (lf 1614019) (lf 3178761) (lf 8486484144393913319452)) (node (node (lf 102816082665643) (lf 7453376403172240179226) (lf 102816082665643) (lf 102816082665643)) (lf 62128917192777) (lf 3195211) (lf 1053941275965521972)))) (node (node (node (node (lf 1335431) (lf 1026920777310191670) (lf 1335431) (lf 1335431)) (node (lf 1351106279510409228) (lf 891813892698193962) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1794139) (lf 3482023)) (node (node (lf 1302663) (lf 126451891093576) (lf 1302663) (lf 1302663)) (lf 6863008549520194945170) (lf 7584129097) (lf 837769590141796363)) (node (node (lf 102815008792731) (lf 8191020976244990836744) (lf 102815008792731) (lf 102815008792731)) (lf 12953575607) (lf 2023603) (lf 8053850123)) (node (node (lf 12013887651) (lf 7305604284502109274124) (lf 12013887651) (lf 12013887651)) (lf 5436416069) (lf 3293463) (lf 8412553061706957799468))) (node (node (node (lf 11074117765) (lf 1080963974181027894) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 14967070927) (lf 105562176487435)) (node (node (lf 11879456905) (lf 119854821277786) (lf 11879456905) (lf 11879456905)) (lf 11437512784544503578646) (lf 15906726117) (lf 102263910105146)) (node (node (lf 18143888187405) (lf 6125039683181291503624) (lf 18143888187405) (lf 18143888187405)) (lf 106115691421881) (lf 2105533) (lf 126453166309478)) (node (node (lf 125905692565637) (lf 828750302298767380) (lf 125905692565637) (lf 125905692565637)) (lf 14027415693) (lf 3457325) (lf 8855464070661142249516))) (node (node (node (lf 106507) (lf 1080966173204283450) (lf 106507) (lf 106507)) (lf 62126769446957) (lf 15504007363) (lf 1080949679992307723)) (node (node (lf 12147925139) (lf 8634112179761805312100) (lf 12147925139) (lf 12147925139)) (lf 1531963) (lf 132507192090831) (lf 105562445381696)) (node (node (lf 10805829787) (lf 7305658325498614562824) (lf 10805829787) (lf 10805829787)) (lf 6644392003) (lf 135255903944894) (lf 837755297430192156)) (node (node (lf 11879620745) (lf 7010483408616565243930) (lf 11879620745) (lf 11879620745)) (lf 14027448523) (lf 3473723) (lf 1053941275965325364))) (node (node (node (lf 95118293049477) (lf 131948912230472) (lf 95118293049477) (lf 95118293049477)) (lf 16174686353) (lf 61029808136231) (lf 94566053412875)) (node (node (lf 12282159251) (lf 828739306377019400) (lf 12282159251) (lf 12282159251)) (lf 12685107373) (lf 141303419363505) (lf 119856096346202)) (node (node (lf 10805829789) (lf 7305766411889671651336) (lf 10805829789) (lf 10805829789)) (lf 1613957) (lf 3178765) (lf 1026906483659112476)) (node (node (lf 129205167038635) (lf 7305676353091263610912) (lf 129205167038635) (lf 129205167038635)) (lf 131955422773392) (lf 3318163) (lf 8634103146174271488052)))) (node (node (node (node (lf 1597587) (lf 8855419040162426601526) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 891813893100847152) (lf 103915460059301) (lf 103915460059301)) (lf 122610245066907) (lf 3506547)) (node (node (lf 1695903) (lf 119854821228630) (lf 1695903) (lf 1695903)) (lf 1387137825643986964) (lf 61030076604459) (lf 100061329932299)) (node (node (lf 120409073885339) (lf 6124994647185017716744) (lf 120409073885339) (lf 120409073885339)) (lf 12819325111) (lf 135255098540210) (lf 1035953267949748324)) (node (node (lf 55528894341157) (lf 7305658327697637818380) (lf 55528894341157) (lf 55528894341157)) (lf 1663051) (lf 3178785) (lf 1080958476085690412))) (node (node (node (lf 13221798021) (lf 1080966172667084858) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 53332689952801) (lf 810733698323546123)) (node (node (lf 1543675923) (lf 1026940569861783642) (lf 1543675923) (lf 1543675923)) (lf 9076626847213796245654) (lf 1974509) (lf 1026922978950807610)) (node (node (lf 103914654638229) (lf 7010483398720960593928) (lf 103914654638229) (lf 103914654638229)) (lf 106115557171377) (lf 17249001695) (lf 131949449314315)) (node (node (lf 56628540137507) (lf 7305793440084505690132) (lf 56628540137507) (lf 56628540137507)) (lf 15906414733) (lf 3375413) (lf 1080958476622889004))) (node (node (node (lf 1155211) (lf 105561169920064) (lf 1155211) (lf 1155211)) (lf 132503030849709) (lf 8634112179769926238370) (lf 819749693805658123)) (node (node (lf 12147925139) (lf 1053967665184194660) (lf 12147925139) (lf 12147925139)) (lf 11584834533905444192282) (lf 16175194287) (lf 9060483144)) (node (node (lf 12819095707) (lf 7674611221371986198536) (lf 12819095707) (lf 12819095707)) (lf 15235326147) (lf 3162371) (lf 8412580074508629049372)) (node (node (lf 101166211170440) (lf 7305658335394219212826) (lf 101166211170440) (lf 101166211170440)) (lf 13893198023) (lf 3408193) (lf 1053941275965440052))) (node (node (node (lf 6346382602072256233604) (lf 1080983764853276744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 3691421747) (lf 1108016365720846502) (lf 98965106786356)) (node (node (lf 1515671) (lf 7674476113383164837896) (lf 1515671) (lf 1515671)) (lf 12953559197) (lf 1153054011731837136) (lf 1035947767908483083)) (node (node (lf 106113677893777) (lf 7674728314962298044424) (lf 106113677893777) (lf 106113677893777)) (lf 47834058006599) (lf 3211535) (lf 85769960816668)) (node (node (lf 6862972516324592599178) (lf 7305766425083811184672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1794259) (lf 3424613) (lf 8855473082258443518004))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837769592691966006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 891813892429758502) (lf 1417261) (lf 1417261)) (lf 1728709) (lf 3457387)) (node (node (lf 1187975) (lf 131948912312392) (lf 1187975) (lf 1187975)) (lf 12148170915) (lf 7584145509) (lf 1026919680415924276)) (node (node (lf 1319049) (lf 5903624711100845686792) (lf 1319049) (lf 1319049)) (lf 1564735) (lf 1153054011597390000) (lf 125351037239307)) (node (node (lf 11208532131) (lf 7674755336560062316552) (lf 11208532131) (lf 11208532131)) (lf 126457663250566) (lf 3178773) (lf 8634112140179386712092))) (node (node (node (lf 2483101701) (lf 1080963973644025910) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 909831590682116158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 120410617757850) (lf 3449251)) (node (node (lf 3288473613) (lf 1035953265466703958) (lf 3288473613) (lf 3288473613)) (lf 828761849185206420) (lf 131407411765419) (lf 1035927976698888203)) (node (node (lf 8043492070650799079562) (lf 7453160220494521352200) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 7084410014100092207262) (lf 7986798679) (lf 125353386246244)) (node (node (lf 12148121765) (lf 891813890684928012) (lf 12148121765) (lf 12148121765)) (lf 14698504387) (lf 3162411) (lf 8855419034664868462636))) (node (node (node (lf 1122439) (lf 1035930175722487866) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 7181475939) (lf 85770967449628)) (node (node (lf 14161191059) (lf 1053967664244621408) (lf 14161191059) (lf 14161191059)) (lf 12953526455) (lf 1957999) (lf 105562176553024)) (node (node (lf 846764701413179532) (lf 8191075019440519381000) (lf 846764701413179532) (lf 846764701413179532)) (lf 9445602264933595545760) (lf 16577847487) (lf 8412526031313100505116)) (node (node (lf 15503646887) (lf 7305658333195195957270) (lf 15503646887) (lf 15503646887)) (lf 129756332327052) (lf 3522869) (lf 8486340042399976734772))) (node (node (node (lf 9887580933094851559428) (lf 8486529200181396406336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 11879686289) (lf 129757741858980) (lf 94564442800139)) (node (node (lf 1482901) (lf 5460866824533992112136) (lf 1482901) (lf 1482901)) (lf 855787295844221098) (lf 16040943791) (lf 126453166161992)) (node (node (lf 1318945) (lf 855785093397463048) (lf 1318945) (lf 1318945)) (lf 15235375299) (lf 3482023) (lf 1080949679992668188)) (node (node (lf 58827831894059) (lf 855785094605422618) (lf 58827831894059) (lf 58827831894059)) (lf 16040845519) (lf 3547567) (lf 981883682867068980)))) (node (node (node (node (lf 1335429) (lf 1080963973643829302) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 7305703380186586021930) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 47834326425623) (lf 3309935)) (node (node (lf 1302667) (lf 1080989262411497544) (lf 1302667) (lf 1302667)) (lf 12282388627) (lf 7584145481) (lf 1080962874132037643)) (node (node (lf 50031738724379) (lf 7305577260705321746440) (lf 50031738724379) (lf 50031738724379)) (lf 106115691405495) (lf 1666396739890462770) (lf 131950455947360)) (node (node (lf 11476983971) (lf 7305586270103599759372) (lf 11476983971) (lf 11476983971)) (lf 5436416071) (lf 3211543) (lf 810742497369554988))) (node (node (node (lf 11074084997) (lf 1026920778652483638) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 7674737351848366751806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1826911) (lf 3219847)) (node (node (lf 3288604689) (lf 1035947767908532314) (lf 3288604689) (lf 3288604689)) (lf 30239992635415) (lf 1062978719843958954) (lf 864793387331960843)) (node (node (lf 18143888236565) (lf 7231817306008113594376) (lf 18143888236565) (lf 18143888236565)) (lf 175926223028256) (lf 16577781943) (lf 1080990361923141643)) (node (node (lf 15369412773) (lf 8781541968785162420236) (lf 15369412773) (lf 15369412773)) (lf 129207314768067) (lf 3309867) (lf 1080958476085887020))) (node (node (node (lf 1188959098322862084) (lf 1026922977675739194) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040583343) (lf 15369789635) (lf 1035913685262712860)) (node (node (lf 7748434236364146507923) (lf 126451891093600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953526453) (lf 13503521126143398363182) (lf 1035933476472012864)) (node (node (lf 2080595991) (lf 7674584199774221926408) (lf 2080595991) (lf 2080595991)) (lf 4765294659) (lf 140753999085758) (lf 8412535038512355262492)) (node (node (lf 12416589991) (lf 7305793441184017317910) (lf 12416589991) (lf 12416589991)) (lf 7449731147) (lf 3359035) (lf 98962489540660))) (node (node (node (lf 95118293082253) (lf 1053947873974894656) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833297) (lf 1892455) (lf 1053936877918584843)) (node (node (lf 12147925125) (lf 6124949611188743929864) (lf 12147925125) (lf 12147925125)) (lf 855786745484361882) (lf 1974385) (lf 9060483158)) (node (node (lf 10625612834976808796176) (lf 936849886690279432) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 15369543875) (lf 3211529) (lf 8634058096983858167836)) (node (node (lf 129204361732267) (lf 7674737332057157451802) (lf 129204361732267) (lf 129204361732267)) (lf 53331750363153) (lf 3293515) (lf 1080962874132398132)))) (node (node (node (node (lf 1204363) (lf 1053942375477067830) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 909828291207708714) (lf 97318390292645) (lf 97318390292645)) (lf 6107521051) (lf 3359091)) (node (node (lf 1433735) (lf 1080992560946430024) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 8121000009) (lf 864791193073483830)) (node (node (lf 120407194837147) (lf 8781316786604770230280) (lf 120407194837147) (lf 120407194837147)) (lf 12953575599) (lf 1859795) (lf 9329115232)) (node (node (lf 15235113123) (lf 828750301761896460) (lf 15235113123) (lf 15235113123)) (lf 44535120437257) (lf 3162395) (lf 94564443029548))) (node (node (node (lf 13221601413) (lf 102261024423994) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 14967070879) (lf 9060483083)) (node (node (lf 11879587985) (lf 8486529214475047567450) (lf 11879587985) (lf 11879587985)) (lf 7010591510958326464662) (lf 1941739) (lf 981886982677020730)) (node (node (lf 103914654638235) (lf 6272613635771236352008) (lf 103914654638235) (lf 103914654638235)) (lf 106115691421873) (lf 1941693) (lf 1080992560946429963)) (node (node (lf 8412526040113556504708) (lf 7010483405318030360596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713357) (lf 3522861) (lf 1026915281094344748))) (node (node (node (lf 221195) (lf 1026926274868215872) (lf 221195) (lf 221195)) (lf 11216124826914795126800) (lf 15504007331) (lf 85769960259595)) (node (node (lf 1220755) (lf 8855473108646722584676) (lf 1220755) (lf 1220755)) (lf 1414164371814629418) (lf 132507192090799) (lf 9060401224)) (node (node (lf 12819112095) (lf 7674593206973476683784) (lf 12819112095) (lf 12819112095)) (lf 13356277955) (lf 2105585) (lf 8043618171436002656284)) (node (node (lf 828759099600830600) (lf 7305631313796454940698) (lf 828759099600830600) (lf 828759099600830600)) (lf 14027448519) (lf 3309887) (lf 1080962874132201524))) (node (node (node (lf 10537246853) (lf 119853210615880) (lf 10537246853) (lf 10537246853)) (lf 132504104607889) (lf 131407143526567) (lf 819754091852234763)) (node (node (lf 12282224791) (lf 7231754255613330292744) (lf 12282224791) (lf 12282224791)) (lf 12685107357) (lf 132507191877809) (lf 1026940570868416602)) (node (node (lf 106113677910173) (lf 7674701293364533772296) (lf 106113677910173) (lf 106113677910173)) (lf 15369543813) (lf 3195149) (lf 1035913683048071196)) (node (node (lf 102816082649251) (lf 7305703374689027883040) (lf 102816082649251) (lf 102816082649251)) (lf 1728595) (lf 3490145) (lf 8855464075059188760628)))) (node (node (node (node (lf 1597603) (lf 981884782378696758) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 7305766433879904206896) (lf 95119232770189) (lf 95119232770189)) (lf 122610245001371) (lf 3252619)) (node (node (lf 1695919) (lf 125351037239382) (lf 1695919) (lf 1695919)) (lf 169328347742228) (lf 1630363545429098570) (lf 981884783653765174)) (node (node (lf 120407194820755) (lf 6272568599774962565128) (lf 120407194820755) (lf 120407194820755)) (lf 12819325103) (lf 2023543) (lf 1053967664244621323)) (node (node (lf 11611185315) (lf 7453232280287582666764) (lf 11611185315) (lf 11611185315)) (lf 12175256455500754599946) (lf 3211553) (lf 94566053642284))) (node (node (node (lf 1105927) (lf 102262635036730) (lf 1105927) (lf 1105927)) (lf 11879702699) (lf 6510223393) (lf 837755296490422283)) (node (node (lf 1812111379) (lf 1035947769116541018) (lf 1812111379) (lf 1812111379)) (lf 9076653869361651826838) (lf 16175177901) (lf 1035930175722176523)) (node (node (lf 720662262378037388) (lf 7231844327605877866504) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115557105825) (lf 17249001663) (lf 774704905868115996)) (node (node (lf 10846928735012479320070) (lf 7453376399873705295892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 129756332376260) (lf 3391797) (lf 819754094670823476))) (node (node (node (lf 1269899) (lf 8412697187890150195264) (lf 1269899) (lf 1269899)) (lf 12953460911) (lf 1876069) (lf 864785690750451723)) (node (node (lf 12147990677) (lf 1080989262948466788) (lf 12147990677) (lf 12147990677)) (lf 105016045559963) (lf 16040943847) (lf 9328918600)) (node (node (lf 14966579355) (lf 828759097586614280) (lf 14966579355) (lf 14966579355)) (lf 13624729795) (lf 3195139) (lf 864776898415689756)) (node (node (lf 101166882275464) (lf 828755800259641370) (lf 101166882275464) (lf 101166882275464)) (lf 14966972619) (lf 3440961) (lf 981883681256456244))) (node (node (node (lf 385041) (lf 119854821228616) (lf 385041) (lf 385041)) (lf 3959857203) (lf 1071983720075411622) (lf 98960878764043)) (node (node (lf 10805747849) (lf 8190984947447971807240) (lf 10805747849) (lf 10805747849)) (lf 12685058221) (lf 1153054011731837104) (lf 119855828107354)) (node (node (lf 12953329809) (lf 7453376393276635529224) (lf 12953329809) (lf 12953329809)) (lf 56630687899719) (lf 3244303) (lf 8486529180390187106332)) (node (node (lf 8633859947400709554314) (lf 7305793446681575456800) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1728707) (lf 3457381) (lf 1035926878395613236))))))
set_option maxRecDepth 524288 in
private def p16824 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17542c886070422094c12a872f15b213fa571c1f505cd2b8613f82da8c1314dc02d805500b210b432884bd098a12dc260872f0cda1cb438d8447094a18242db82130422066c0ce82550d121b440768adf859a0aaa56ec54905d12b6602d8059098e134c56c4adb888e129256cc4a30e592ace02d83cf037d0d5e1ab8382861b056405c8ab2846f08dc195830c95af114c2544ad5898a0f12569c151056203c255cc4b51571158e0928129019a10820e0c56303812b4603d81429543116c5504a2787fa109a1b1c45d0a390d861b183610a39169618082a2867716945134337866e0cec29c4acf89b61532566c5a9041d0e261f18388867b0cf429c44f5897a13d429c4acb896e12ba564c44d08c92b1e2598ac589a612b227dc4fb09f214e2561c165064d2b0625e8abf8aae14e255ac24102ca2ad255ec4bd0a712aee22984ae89ab135405040c3818603e22cfc17100ce15dc2cf4ab9889a12ba55bc4b3095d18ce13f82d68c6311cc4d5462f8266034a316c2990b7e177419646278bfa15fa115c22b064d187e0c581b68c3b081c03e861b825a034a30bc5610b7908ae127854c844f08ac29b82268c2b12dc29c45f38982292a287c5f30a1d15c62b880408c2318640204589804a1624020460f897208b22fec58b01a50d761ae835b0a390afe2bc8066856f0adc28a82be8107054c0414027808a009a1c0c3cd070115ee0a58ab6809f052c2bd402380aa008a020c041009d044602b811080d3015403441eb80b207aa089c05702250e8602d83a081e7010c07940f1808603c21cfc05b073d019e02a80668bf3189c30d45eb8c4e17f22d8c6310b61001e30f80068b17187c2c541bf8c5a06fa2aec62d0ab9179e31685ea8bcb179c2f245c78bce171a2dbc5e70b6d17de2fc85f68be717e42f946078c2a181a2ffc6150bfd158631985608bb3176430845f58bea183a2afc62f0abd143e30e850e8ac3185c28740078ac2001a2afc55f000d15762ae800694f3052455c4a6b85e629e2534c06114d129460308a6a843b018410e4a47809a29421ebc0b907ad072602581c8840b018410241fd80c207f20ffc06103fd08060308200947f0184523420380c2080a07cc04901f101f602e807c87bb017c51f412780be049a092c05f02490e1e026838686bf0d7c1ee4a37809628da55cc057017e04bc0884aa188b20082056c025015a2a842c4c56f0c5e162406945b5842616a62e185918c2a16d22bec0ad154110ce17d8a44810716ac2d4861f0c5e16442be808301e50e260268388810710cc0414a0985ea0baa4e6c4d30baf155c2a9434b8bea175a1a1c34b0a6a0d0a2d2ca09056227322cbc62d0b2d158e00385630b492ade05e80f09493018452441c1808a070254ec0a515392ad605d8ab387b2028212fc25f01412ac613080a0952f0b2c15c45ed8c5e17b2549c061047e0282137c26f0141164e041859301e50ec603183b080030ac40004023804601a230cc5710b5516162c280828af7010407941bf8af6020a013ca930381001631886190a1d000e0208027009d000602080010bea16940df800500062a5a000c0410ae6165400045af8bea16ba557c57d01052a7e540833283d301640f445d18c621742111c05d0162088c54f4a818c4a177a2b1c5f50ac5173e54085ce8c4b189c31245838b06020a556c27f05352aae163834495530cb42edc5db0b9d17c62f88298954f09fc14c43db87b60282552c27f15492a660f58083153216a22d3c62d0b4d15c630f8570954301145504aa58532064c16c4aa38c66173a550c025009d15de3178576953f00d403e4a9b808a2a6a54ec1490262020c033857b0c5a15d22bfc57f01052a6e0c281c087030d4c20883808003013c00080f08b03160404145bb8c3e16422c9c5910c3e15fa2c0c5810b2603c22b2c5650b7518361b784648b1b18b42c6459b8c1a166a2d1c62d0b452a66317857c8253017c0944a9781e2013c2c6862d0ad92a5631785888c2701843094a5980c62962301c6310c052a4e2d280830aca160a309c2470401159e2b3861294ff0dcc232412b80be04aa2e6c55709b2153a2b4c5690b99064e53f85ce832306440c9851c952301c41e34a7394e6173a547c27f151b14c414d85f18c4616fe31885be8ad717c42b586210a612a2e129832c95130c0429c4a878a4e0dfc2094a8585060a92541c18b0041176e2b585da950315ac2ed832e8b9318cc2e44a7d85e629f253fc6330b7929f61688a7894f709f414d4a79850a039c1524a7788521e9230dc61b0a1d29d61f9850294e718cc3104a718c6617c2537c2e905d60a440ff45c18c4e1702131c27704c60282536c01b003a1172535c24703f929a612281fe94cf13041b983be94cb12dc1d583be94c70ba417680610312091c0ff421d831208740fe4a6186220ba22dcc2570b4618b42dc4a5f85ea0bb252ec55914b70bec29c4383809a0e0a2c9c60d0b25062e0c5818d0a390f7602683dd070529661ef83b094af0f6452ac1590871294e043809503010f5e1ec83f4867f0cfc05b8278870b0f5c0268357070929461eb8382949f1314526c3030a71292e17e8538949309241004a47831e07f2522c4c50a71290e06380cd028129062918530947f03340934a3d8a4a14c251dc3ff0802008251cc28106120b5a51bc18f048a072251ac255041d) (ReplayFast.packedGroup 6 0x11fe0118099010e01344e083f5073226f42418b5b08fd120e245849106e61c9a23fc731092e0dcc38c43ef8906144423f4391809a0e441cbc39313750e460268257881606f61cc8393145102de27d81de80470134023838f037a25ac1c88397037a01341c7804712d601244e5804b140e0fbc1f6809501a2009405e85850ada15bc2b9858d0aee2a542b28ad3144a008c4d382570216186c05b4257809201344e580bd008e25ac012804b140e021c0048a1d046a187412b4023808e01344b58025012a00540338023025a04d4099820713f627a458680b7142a082c50e4585808e01344b58025008115fe09a85fc837b0e6c0de44cf899e275c099899a899f04d40978994899b107c1db813e87d70eac25441bd87da0e3c023804d130618ec0258955009224941f583ef0132025401f81050212243c4a080bd02962dd421c841507fa103449885810afe2abc2c282af056217b42ec89750a96261426684cf089206f428783fb000e0e7c014897f076e23e2498c04b009a011c498895496eb011c0268049124a052c05e804b12aa164c498c23d047626142a589748c77011c026805b00ae18ec4bf8931097a107c348c5570d212dce262807b078d2d6e2958b5a88eb11d42674691812a004c0938b55025519ce3398691033a1c9a5b8c2b10b0123ae47588ed026624aa475c135025e23aa2fec5fd00cd2dbe0268047071e25aa5b6c04d008e0e3c4874b6b809a0124023838f12492da60268047071e25025b3c4bb08c92d9621486d8872f102c4dd439187220e5c514462d84fa18b25b1c61705312d8629c8b5f8132021c25e83f4951312f45444b0986062c225aec5bf05352d6e026804b09b2120a34bc2f30a71149e19582b10d2d143e293850f150d08de0258049062a0ada0a6c14d046d2b3e17a82e88673155c56740b7816e0ce40c04b59817e04cc08945f58a5a153a2f7c41d0255132e1d084cb0bea17ba5abc07d16ab0bdc29c4b5380b2015c4ae82e5126514161b3851c8077021c042835900760082280c5010a6614125a8c143028e03140954b4f8c0e127a5a6c2f10a712d2e26c8b498a561532588c2c516212b16296831515892bf61d583c495770a2406e82a8942f0c0c262807b04592636031806115751ae657e86008d6f069c15545838b061ae42148b410d6d160e2c187168deb0c1c2e6c52b0b991926183854e8b8f018c02f84248b07160c2e386490856160c5a086f48d4307944ef8417142d1a06259898c8b8f171c3504645897614e22e3c52505fa017402f814501a203b454786828b0710b42c18b410b8e10a432245c79682017402f82fd028a034407684290b8e1a0259ec05d00be2cf25a3c5ff0b8509b617d805d00c209b44ea469f80ba017c0a24583968210a434f43cf879e133c2fa8582968b17045534a19882e28622e3caad0b8e18ac51e4b438c4616fc5534b4180c6017c513471780c6017c38b8429144e1c0a562c5590aa115a617f856893ab12fc11649b783ca0b6c25089998c0e17524c6c06300c22b122b4c1a7045d04c60988568856b149415a4131826226dc09989988ad326344ea42b5856a14c42b4862a967f0fd41e14b3d85fa05ec0a14017802e023c07c49b189a6140a4c6c9b1026a264a098c12f0262263259dc195032e147259cc5350522157628e819705d908ce02c82330b05011602281830ab90f3602d83cd037d2cde05380af11d92cd607182aa966705741728124966302dc597c15901412cb61f28386965708fc10b8b29831207f2591c1571645224e24b849311252c9e24684910912223a592c44708c12c7658e80a100be0bb2540ca8114792c8e12083268bfb17f42bc4b218ae215e258fc4c108c92c76030824701412c6e25b84aa8b27010c2c946198c3207a258cc20b162f06140f44b15807a0082589c4550a5e14720adc073045903260ad80c901f12c46141830105492c3e0ae82e5048e0c9a586c2e514a12c2e2e085de961301ec0a34b0781be0a92582c1a705450b3e07382cf05492c0e22184a4960312cc29c4aff8976141a57ec5c705312bee14282ec95f30ff42064af780f62bd608e814495e70ff4578c37308192bbe2ad827309fd1cce0d180208e5f0be429c472d823a1c6e1d584268e1b0dcc23546fd8ba6170455646d183ea297a35fc44d09511a9e1d584208d130474211465188a20082284c55b04e60d32251c6230a61063625185570e5e1ccc0c6837309261c6a0c6c70d08521bf41fe818d085a19442e986250b821ccc20680d101da1a24284829a831b015c02c86d10c4616fc353871b031a146c13d82db06e61afc206828501a20a6c34446a78946155c39784930e6518e6075840c831b128c386842d0ca21a9c37e818d0a7a18e402983fd06e6103428e80eb01b61bce228844f00411b463998a410de506360c686a70df9142628485308d4f10a4386418d831a1cb41d5860987fa10820c6c4a30e1a1564368853500ae016424d842d0ca20ff42108423074e047435f8a3905b61a9c13d827f0a5a1a2428e80ed081a0aa4231818d08b9128e304870c84df016c02c84a284bb09741374aed89ba0282575c5230a622a06540832e95d303b41544ae784aa0842572c2f50a712b6616f85388cdb07d425546098c12015c02a8059085a194429c82fd06020c0c17b86d10d1219b435f827f05b6)) (q (ReplayFast.packedGroup 6 0x2ae2d0859d0b7606fc053c37d01e501a60128041000201a41c040a38096011c20c895280d3013c27b804b009a0fbc27c826903a60b442368047071a1614339894c809f026404383f48083011c012804116de25ba020c001008e0104012863a808304140238049004a248405e804b12a2000404c8087007e0eec47a8029076625b41e5835307ea001c49d804f0b1e2b4c0208967029e24b416f80b6809f0154025804712a2025c01f80150bda15dc2af862f0742060c4ac849b129607fc103821700d2029c4af4041804a011c01f8105009625440248921077623d400083b312da0f2c1a98007127602f456980f312ce10444b88a5707fa109c2a182df16c1001e0148055017a052c2f480a50af215d42dd8007037e06ec0784025872600060268257009e06f412b8105009a013c0008025013202540438013073628b41dc83f50776269c05180410ade15dc033812d0266294c4f4855b169a0492027c1090001000e12a83328003095c082804d000227ec00189f7009e0134012899b014602ac15f804d1336028c1a840ab809a266c0518049138a012c4f98025025a133c05589fd02a21592055c013012a049416a804d166627d4055820d03a627c2055c04b009a27cc0c28239014618440f44003820a01340248001138a02f402589f304ae0254009857d046a15b42d3858d15a627f4001812d0156266c2678b33024a27d416a8b188157095c000804f809a0e6c1cc8a01077627fa001c04d0092271405e804b015a27ca000c3cd0002013c12b8105009201344e880bd01561622000c04f04ae04140558095010e01340258049002600240968135025e0f3450689d1135a27bc0a5807d024a081c16a80010446086c5018a1b0006060c11c86188003004c04a812505aa012402689d10096283451083550afa00042b68a2f0b4e2ccc58b8a1a879b0e6c12b4355809a004c11a823b0472287c5998a0e844b148c2b58412843b008c32342198092011c085404f809e052c12b81050092013405580250732273c02083bb0ade263c2bb85e8809f095c0828099010e2d7c1fa804f043208741124351804a15c2112c0ab004a013401f853909f613cc1cc80410ada15bc2bb85e9134a26bc4d4823507662acc4d5421d8132021c1fa8b5f07760ed40558025009a00fc29c84f306a208f41cc8a310ae6010210cc257009a04140258219133a0eec1cc8a0a84330124026804b138e02f405580250afd013e12b8399044a095c08280ab004a0134025804f133a2c842f4404f844a095c08280ab004a0134020856d0ade165c2bb85e9043226a41d9804e8433013410c82d505c229e44ca4219812e012c023801503fa087410c81da809f02ac012804d009200fc020856d0ade16342d185770bd2263c4d589a3017a013c2bd82390c5e2a6c15783cd07f60d54287422584ae04140558025009a01241dd83b5044a01042b78a950732273c05e80d286a30e645194225810e04b4004807d025e02ac0128095009a012c024803f0026088411282f5024a27b44ed89e313d627744e18351000602f4317856e804710f401145e9826a17a2317c059030a157a2fec0290bd3029403345d9897a119a2ccc0290c5d162e2c5859885bf0254009813705be04922cfc4c500f911c609a859e887702942bf425784ae2d7c04c808707ea011c0268105009625540688b5b08762614238873106821612293c517081910ee023804d12d6012449281091282095c04c808707ea176416582d30096255427b89630876260c2a5852712e9176631b825686830dcc206851708c9095e023804d130225ac0848941068210f412b43418046095e38984990bb21c3a082c04d008e095c1a085e90bfa041448745fd808e0e34082890c8bd30d0412b804d008e18ec4b54395809a011c49f8945071625021c0c04d008e0e044bc8395130110661c58956880f23f41c588f6872f25841c5896487030e3c2fe434187320e4c12b804d145204144de4257881623e412b8407072e0e4c1c0433d86820cf21c0c04707a202540258049007e004c489890312120ecc1dd891106a611cc1c085e90bda0e7c20a8419120a1a440938109028d23e61c78407809a101c20589c1009a011c1cd890e91cf079451c4691812a004c09582f7024d101e12b842f009a0264043840b076626fc1dc83f5080e10841b986910dee125c37f4691809a106434889b2872f011c026840b072e242a38cc16702151bbe11c8a9a8c37137c56b4391823a0a2c17442578722186c12b80470816041431dc38d12d1095e026810504ad186e31d8391009a186c08281bc8c370e4402680470c3518ee2058390879f188c2df8a7a87230f3c0268047121e0e441cd89c087230e4431bc099010e1c4c1fa85d989222d6c38543cf8726011c48583cf0212241a1e7c047122a0e4404c80950c6e1bbc21c837f07fa1c2c20683cf16da244a1e7c049008e240c0a5804b12120264043803f07ea13bc26c83b30776245c48888e7047a02941e7439181320254043804700460e442ec8913122a0fd421c83fd081a0dcc023804b121201344878b5b0c3b11cc2c287308bb30e4402680470bb2186e082896a8bfb0e344be45d9820a011c1c8838d081625a22c2c491092e1c622b9cab30ad9159611d800088ff156c5a6439188fe04141c8447f872611fa241c5bf053d) (ReplayFast.packedGroup 6 0xe5e12e802100f208b20adc25d02b602821cac3d507e90a6e556829b04fa20221c6c23b0a610e2e06d80208703124c24b87d686f70ec41ea83c686af124c24a889886ab0dd431c435386122a021a8c0010dd9088e00086c6830f048c0f882f507fa061c010807306ea0f1c20680bb04450d3e00d801d040a027c1d8434b821a2b8219eca9f0a610cd60ba80a0857f0c7415f42df8172050a167c5590a990afe29685548327064c319425786ce0d642324069898e01a2122c44b08f501161888044847b18142e0829e8477120c311423396160cca022c5590089088e01c823084432b840c98aa6812f025c010421d879e28f210dc377036a11aa0f4c49111890706000867c837f1da42498766837b092428041bb800219020c7c24909fd01162a985510a5601120c3c1ed0242028205fc0bf0b31060e244889282e70bdc57b417186022c1a0b7c2f9059d054e1788a6080ff156403f4151896a1afa015c15f0055053606f8b108293155c5a54111848a28fa082c0d30d7503c608e842481a7015c02c8ae0817b0f9c12480a0816f0f8c1ab40ad8a2a0b9a055c19d042502a60548669096a19ba054c4c309721c7a053c11d0051029614582b8814719fc25e868f0982125434240818622153a03fc3150be901a618385f480cf113425a8466808b0f8412484a709d9010624a848f0932236201fc487092a124c44a402d91222c9c445402b819a17ba014c3fd0845009e22b8020804b063c5344023896e11641d484a88027061c0e4400982f60bf42ac8346800f00dc03e40018092011c0038041000200241c98109123500260008393020a001c0248047002623a409a8167001200040688099010e051c10e892916be0fd4023804900962474026853909e60fbc239864e8027011c00380490002004c5b589288027011c02483bb071a248a004c001071a01040848049008e001c0008105012e012c01f80150726247448d80091246004c49483bb076623a44938029026a0f2c1a985e90aea165c2f3839f0742105424d8691123202fc0a48a9d022208e416a8205123d004e0038b6a8013025c0248047002a016402a8057123e23a448c822105c207f2003c001020a0104012800900460e3c08480bd008e00fc1b98007002600b44c3894500b60d4c013807f015e25940e9894f08e600ac0c181c0804f052c1a983cb00b602f4023806712ca074c4a784730056060c02280270b0e08ec11c80d312ee086c4ae406782960d4c1e5805b01320254023803f046a02dc05184110bda019c4c4402d82120dcc0038013017a026404a8047007e0eec47d88ed00b60f2c1a9802d029623cc0578235016e028c20885ed11fe019e027839e8027012c0238957077623ba003c0bd0096011c0148007087624d2003c02900ca02f404c8087008e00fc003894512860fd41e5835309de019c0408939166e01a40a9814f02a2251c495893d0026152c305847512910206026804b09ee0fbc30e4067846a08f449c84f71291004e023803f002615dc3178067126e04b45994069807e001c014806500aa02f402380130b02028c15885770c5e24f40338937025a2ccc47540078052015405e814b014a001c2f4404f882a10e2016c3530796011c02583bb11de042447683b9012e013400a804f067a13bc27b84fb08e624041f7870b047a132c367816b0936127432788f105ee0812011c009076600940208109020a02f4000804b008e00fc1db8069005a008c4ab8945029604d405285fd000f15e42bb85bb014603cc040837b000d008e0828029004a010408480a916d2052c0118470805b00940008047005901a60238055005b0e3c47e4009804a01040848105017a00040258047007e01a401680a7001202ac0a583b5071a254c4b088f7046a02bc09a85fd0aee028a055c047071a24fa004c001004a00b405380690082042408280bd0096011c01f800901560f2c1c68953127e25844b98235029602bc5b840ab808e02aa004c041012e0254056833501e206f429a8537010e002417a8b5681e314dc1e240b7829602bc2c940ad805a02640438b5f157e0fd2053c0a700b6011c1da80ab871a25ea053c055008e0e3447b40a38b1e029c557402d80020094051804700d20e5c11a804102120e54057814b020a02f401f80ad005a008c0b980ab05a618d2016c0a3046a04241ca80af029602f404a8047002600b456982b10b2a16ec1a585a1029a05bc16a812d025e0494499402d808e25f4016834f02120e54051897705a6052c05e8047007e18d4055816f043602dc4ae862f155d02b6023802500d200041cb804102120e5419580f107a60f241e8898b015a25da078c047004a01a40008397008204241ca832b065203c420380a3046a02bc0a58105012a021c01f8013001206ec1c5802312e606fc0b8812d025e01f44978207024a2ccc16a895b030a07a42d78232837f052c05e8047007e168405585bb00b2015c2bd895b125e0ab458741bb82120e5419580a3046a02bc0a580bd008e00fc4be8977069e00b40df8aaf0c5e25740dd821b808e004c096812f166624ca0dfc329012e02540238b53037b0b2c19341bb817a189a078c001004a028c0238069072e08d40208109072a02bc0a58105017a00fc02a8135015605c40b78023065625f44bb834f000e02de02383d307a2262c056c54b1311))) (q (q (ReplayFast.packedGroup 6 0x85617b859480cb03840b8870f00ca04743d488c110c2207c44e819d088e17e410a864e80cb0bdc17681450aba078c03287a9103e184613e86108e1f1f9c385c11d0abb0bdc17483fd0ab91b76291852510251b3e51d86c786da103235fc1a1035a0082284c2d30a111a460f182e50692094c56682988cfb155c26c814909fe2ad427e46738ca22072327c6511185084631282108947149425140a586220bdc29682c90149101e414864f080d19462ab8641897a2d522aec55d0a921a222bfc57f014114a629487ae8c7704741fe863b084e0d5432044cb85ee04742c740a58516132c052461784fa2d8a294c82711661fbc451819d04fa0fe4294861707f5193e294827d0c2d050e0a28101028517e613e85f907ee061a2fcc27d0a5217e2230c36b08c118460ce86108c8f111c250455d8aba127a320c3a70b2d18ee17b849f05da0ff459d463987be10e231bcb4708c118d608a83e7087105c616881708b1f0c442c74469889611a2317c4bb079518b625d846c8c4f0b4c004461d821a04fa30cc1b108d918462da82988c171304008807706ee0dea2fec27d0a4a0aca2f8c05d00c602140498b3e8bdf165c17345ed81722a422f4c451034611aa04bc373012d026606d840c812f025c04c44c98892132425045e788521f9204cc0990bbf0384206409989820bdc28b851b0e1a026453145af89321f4a2d3c8010b4712643ea45a185d20bac03085968b3b017c03082ea8b330954108459785220a4c0104595851603f618e852d01f9163e17582e900c214542c743b98772161a2c2c311068d0dee1bd83c489e70f541d8409989820ffc17b858101320ec453383c501660fd204cc05f0a2e130438680990b0a0f1403b84f28b2708fc0ff409787fa2d04053811d081a109c06d80eb012d163e2ac831114de0bac124854e812f047417b8577074e14f42a18b39012e29ba2c6c5330a9d162604f843881fb0b9c01282c101fa02922c3c559062215422c2c05f0982038420685170e1a10041ff83b107aa0f1c399458189762afa2bfc17d069115f607084f68af714bc0e3844b08f9106629784188af3120423e83e587ca0e0a2bbc4c116a9084617b85b30bbe0cb4199830702ce0b9c0a381e300ca084210ac25505ee16cc2ef8a35042a078c03282e7028e0c1c0b383308aeb0a2c18e82e88ae30a2c18e82e6815b02b42498499111902b646d8497112d011617880450ab202b228fc255033a18b2279c1a31475056e0ad851f097a155c5aa8571085a13ca2b8c8b108561de22b7c4bf15c9147e1fe8423014e056c25e81490a3e15bc2b845738faa12443fd45718ae2237444c848b11c115c62b8842d0f0e12243c0457191a2231c24488cc8adf144425e8a7e847b10b43c541d183a20fba0adc15b047a12f42ab8b550a1d115e29784570a39159645e855f8852232a287c50f116a10ac3be450f885210b43b944cb804a0b9a1e3c07706ea0f1a09cc1390819127e17682e9048e07fa209c7e108521fa21e8c3d10e8a10ac3ef43d1885210b43a1429d904210a440c423d847a056c25e829d0aae05245aa83d1085212243b643d189121dda14ec15b097a08f42ab8b5507a20a721c6c0d107190e86298840d0c4603445ae429d8ed610a43ba423d847a056c0a4842b085a1224457423d82b610ac216855707a222b2116c4bd08fd061e2e085eb053a08b4230415b893e029c0c3849f047a056a1cbc865085a1d7a11ec3fd06e6103406880a7073a08f41cb842d0f12112425d855709960e8426384130ea508f625d837307fa10340688397073a157c11e88cf0892143a2afc4bb0ac9127e0ad855f09760dcc1fe840d01a2108c24f851e8acb066c236455f86e60e5c0538565085a157a2b5c4510346119a2b2c7eb09221f3a28fc55715b2154224fc5110a3e1c3411dc531033608ea1cbc4bb089611920adc0a702b615ac0c3856f0ae2029c1ce83fd0e7e06742238397093e15943024397897a0e5a2b8c15b0ad6029c0c3856f085a1ec40ce84bd088e0ff41ce85650c0a143a2b7c0a70adb1e1421688ca8acb17042f585648ad7029c2b5856d0912125c0a487648adb029c3b1849102921dfa2b5c42d0ad6122424b8149110515ae216856a879f0b2c1e7456b910212440a488c48acb2c94116829e8abf1d040a484910e91143e24f8397898e132a116c36b01a210320c3c7f1085a1d320adc3fd08460f2405383a3074e12fc17a812100c6061c21681bb02b5061e1d183a7097e0bd40908063073e056e0c3825d072e08b4148815b05cd14161fe803d00721032280c4bb04ad10ee129843a89f3234421488c087a312ec1e844f782f6051a279c4290edd128e13e800509450f3e0e383ce87a3095c1e883b0815b0c4405644cf82420c8421185130aa1104e2098a7a8997155c2eb854d0a262b64211449d88da119c1bb865089070c1c545447584e60d12203c829080e1ec2239c19d07330e6451e4471833a10f613e85f10a6110ee0b3833284eb09d45584419838e2a5a209cb4f0b85101e0ce83fb84fa0a621e9c3650a090f461ea83e109f90f3e29780a482b7056c28043cd84fa0f321b3c36708b90f360cd82988797112c23343c9880a048c21143b98a2a054a1d0c31d0a5a15420adc06307c2093c0ad40ad815a15421cfc0010db908b617a83b509f608b21ccc27d0be1) (ReplayFast.packedGroup 6 0x209621388250841096e181825a8eb31d644208757885a1d5a3acc42b08521d62471c0e1161123361b683a715a915fe0308063157108a617f81a70451096e12d857e918f137427f48b984fe0ee60f282da82ab05640aa83b89163114c26f84aa915f059421c441b86ca106c1d848a586220d12324c4c70c91228e0f88a5e9143137c23d47798896130453f476d8aae136425d877909f91c2e1f3876c81e30eac07841358a56137c23e4015803e006400a800f05ee17ba099c4530e1504be09a8133025d227e260846c913b134456b4135826a04ba44bc2490409225651c83091551224e16381c703b1222e2ac87670aa104be4cb812f132104ce09989d282270304089485f967607f2413c15d05ca158a16cc28105b120960af8124903f12ec5774819896a2062126c0e70555004e126801288cf05ec17e8508854706bc22582a30a6e119a161c2c31509206e01e863a83f307e40f68004840308040fe81970951206622684aa902f0b2411b481389a613fa3d6c7ad0bb910f626984aa8423094c10841db8a4a076c21e47e1897e29723efc523151d1f6e229866c8f93047428d82e88f7f1454289811d0d120bdc56e41db8336076a3d7c11d05ee0ba23d6c5d10f451e9e070810a8f4709fc16c41d784ca075a3d0c52b09011e4e2ab85f48f1f0a0418482b28813147420482a88f170bd4571466d897219b22c2c5590b091c2e259870a8f0f01ec56a44a38602128a10dc4c504351c36260870c8e4f12dc57e46b989861c9a135c2f30d71020e0218082805f00bc541423384662ab212dc26b04b602822c7c311069209ac2c7478185fe2c123bec52b09d6153a3bcc14909b2173455a84fe8eef136c576476f874610823b6c24316611d9e18c83170141161617885848ebf12ac08884848ea7017403183c48e9b017c0318426857714d428341cd85760734160474590fe10a444442bd81ea0af23a1c52f038e15e2306c44f0c19186625d83790c311d06084810703b91cce23c851c8c4b165c312473187fa1004095462594761894010472788a2069423340c7818e05120abc157027d168601081190b411c4e1418b12841f0794107420984120cb230ec1670c391c3e1b883ff08191c2e26884aa8e0b017c03082ec8e0714d40a3463b80c618ea37fc53509fd11d608d84748def08fc0fe46dd83ca0b5a101c18904051ae614282a48ce70574095463b86b2008231ac1170845189606d82f70737046406780fb02810e3e1c7839b12d5036606c80208b330a1c14480208a8f0a3414780208a53046c213450d828e05140ba812a899701ec1e144a381be0aaa19ac179066911d6202842288c312e40fa830300f606ac11744078a8e1472064c0c902810e86249879c871b0474213427b8f7206743ff42118336075a07ec805092a1f62052c48b11c5025e35f82a280cb0bdc190811505d10016002809700ca1c1438488cb01fa146c13d828505161fa4052882081fb019404b800505ee084407e88208423001403280970e16227c46585230ca2232423a87e90f5609f45468531091a034431288c50a560e342cc886280cb001404b8065085222e404b800500ca237417b83fd023a109c28680ed0fea118438540a586aa14941d0406588520294145828504f6146c1088065000a025c26584130df61bdc36e83550741029610880050e16025c2148407014a2062203c065000a025c108870b0a4a10a411688bb0a62188c3018005012e0bdc188838d05ce14ac0f184c9116d08460328005012e0a44108828b050a09ec28d8413053a10a41aa85250df61bdc1d0c59706da0e82108c2f701fa025c002829114ee101c0328097000a0a4414e84290ca2149413e885f117609545468a3d01a20842203c291000a025c23a841285230ff42944065812e00142b28097000a1c9c395863b0e150016032828505160a4400287ed11a21eb42398824800b00143398407088e0a44032828b0c6a1e4c3d184a30f4118d623984930ca2209a002c065050a0a443398407051609ec3df85250fbe111c2988623000a0fe43ed44078522019414287f1080e1ec2230c28b04f6146c17b811d084e14340688a8d0a46149440b438d8ab218d2148c67305220194145846108520e32230c67305220194142842908c118d617b83110b1e161c31a854e880f019428d827b033a101a31dc5150c750a4603282930522146c21486730e061bfc1aa80210d230db42ef467380ca193e28d852985ee047421380e10a1b10341db8144880f0a642e185ff164a08561b585de80cb143403284070f5a067446882151142148c21e882489470fe425144078a1a101c223870b052e019410a84930ca214a2013c455004d101e032870b116a143422388a507f2085420345eb87fe1b1a2cac45700411436286855d8622189a286c50d00ca0bdc23a80e10b2a1f243c787bf147a194431285990fdd143603287f108eb0bdc07682d105490196214806488e30b1c2ad847480cb08542ae80650e160e361c6865109261e9a1c6c6dd033a0e3423884470bd60fdc286840d0c2f0dac2fcc6b9164911c636e8471103517ae30b84930ce50e3636e838c8abb01940b8870b08c3194424987e4853f17ac2e0829f05320344285846108190196214806502e21c2c3d482f70e1e06740a9855906220294173881f04fa05ec348406580ca)) (q (ReplayFast.packedGroup 6 0x820f5c185047207aa307c2f503ea183a35bc2ff0d6d0ae60888613057102f603080bc8dcf022404e83f48d7b056c30440b18a0e0f0c05880068d1b155c409468b83ea20622f6c51b07fe100435f85ec8cfb145428c847c800f0f0c00383be8c7314d429b826909fd06660f981988c530eac19d45cf821a0f92113c5350a6e09a40d58067044e13fa167c42d0fd5089e29a853703560b3c57f86b9044d169e18485cf0701167e3ba842b115911b626787d287cb1eb419742278776089a0cfc19f035200821e0c849085a1d6a1c0c30905b103f61c080fc859f06ac23640e589be2c6a049c04d06be291c1f283830126027c046809d07c60b3a06bc0d701ca0082167c5150a360f0434385970a8e0b3c19385548783102c07280e10782167c1df45a3874e2102267c4cf0b9916862ab86bc83670bfc0d9413588a604d221ec4b30879162e25a8ac88ae712cc44e402f808e00ba290c2f70b41133e5ad867c88af10dc267428d851a115a05fcb590b1602fa218c41f0c71107601c8a8287ef0bdc18186f687d3107c52c413b8292092c2e641378b4620044018137029215ca09bc7ed10061f741fb8a410c5217dc21487e30b4620042ab842f085a110455e813707fa1d2c1f48537083e04ea1fbc3f70fea200c24b87d487ef1fb420e87cd02d61d2c07087d50fba168c400868b0d1a1db43fd85210c4229c457887ed07ee0ff454384310fc5148640185210a6115ee263857a8b4713bc2d388028b1f0ff42ef4587897e293209dc42702760f0a1c5c4c106e618345b3851708a210341aa838a883b163c40141538a36144c2c3841d02a5163e37385a686730b1c19c43458ab20bc42c743398ab20d120bcc4d900fd04f621a8338826f0ff421387ed085a1d2c09b85df076e102c09f41378fda10a43f183fd085a1d2c345868d0b46200425e81370052109c0ac83df0aae2af409e840d076605e43bb82750a0504de3f6842d0e9604dc56046fb821a109a373c55b0fda10b455e82fd0e95112e225870c8db713041d3836f078916561d58533095e12b428b85410841158e21b84250842057428985548963028421a84e5084a10842b185130a2e161c15f8555161e12c2113c231044e0bd444b44a180b22a621a2c3450aa1105e25a841688f3156417888a486570aa428b871a852b191c5a28604843f2a8455b4191838e11e419581910529022e22682a90982105c3938189006a087c04543458ab20d1c1a2870b0a9d092e1258ac2845708ac2a84331807200d40a242d7810a023c0c042838942266416b412785061c4c2ca40c5818a049a052c4af076e08ba020c3091472176c198402d805a010405284970922235a052c041014a237a1f5c4b707d5029622f804101491b3e1d58ac688b7116c15444a385a2128a366c4b903ea0bd411746bd89a6153a350c3ff0e8509862ab8261118d135626b84d48d0f0dd420642c585f22b7a071c283058a038c153466b86060502329c06307be2cba31cc15f0c71193617e81468b5316a414c45ed86022ba2064c0c9021515be25c81f5095d15a6010845b03f60aa61d58aca836706cc07782a8811701f404580b314ca07fa284c6cf0041132e04385ed0172206c1e14477896e1314002446b877e0f14059807c879701dc1ba83c4830713142654157898606ac1e5403f82ba055a016c02d030600fc44d441b874a0cea20bc44d08d5083605d820c87b7151428e433b896e2b5a195c4770e650096567802505dd09b62a685110951083612183da84172cec10241c986ba2c52099c5570add04c61ef841a825f1bf43d1410f897e09a4114401785ea005a00cc131003204bc4da4019865604bc4dc401794be0574173400b92121c5c136800b092e242a005c50904da002c13488fb0606240a005c50900c2002c09986e6801719ac39080170d0e002c136806300c2017c00c82cb0d421af40028902803319ac39086cd0122023c03180610d4a10ac32680050d7a0c9c0f28309143223f2005c0170a121b9c005817b0e1210b4326401784da005c48080df1205005e47586bd05a209b4048808f00c6017c3668019021e1a94193801706120cec20b89e6821f053448140198a1215a433582d111d61af41368019038e0534329810f00ba018402f899113be083410589d90396279200cc6cd0d7a0244047806100321a9419381c90612284c09981e50e41142648486db0a1109b65a0826c8dcf1c5c37386e309221c72375c06300c22ada36dc717092e126439245098e2e1bac24986e284db1c5c48486fb092e1b6a005c00b003209b42848273036e224c47c491580c6018402f82ef0a36109a489c1e504aa2252484c4c11211244651e8a731471240617c82c3858624022b4c05d00c212fc2b4490f80ba01842b4490d92162d0436d490b88521b7a484c3730ea5241e0cd83ca920b0c04076869e8dcf1c5c24b84890dcd240e215864c8ca71c5c32984890c991c161788704920323ac2c148ff83ca225247ec05d00c2017c4c989e1041a2a9247dc05d00c2275247cc2f10b0523de145870491eb018402f828b14bd11fe25d847e8f43112c3d048f38122023c2c183268e5f156c39748f1838e120428c82b891df018402f8a0891db0bc417548eb80c2017c1798afa914314ac22988a0893b130424e48e985fa1602293c3730a4e1c32420c01d0806) (ReplayFast.packedGroup 6 0x64607080370322221c0b98240832300dc070817302eb1084249874481fb0fec53d819b01a201da01bc00b006e128c1c8819106a203f413f80e104861c5c0ba83fd0ded05d644d80e1005a103405b817506d62284372879f015a09541078b248487124c43a8a410c4618ac2df85e50532066c0ce80770f390906214887c832300b42958891111e215c3e880e110e2290437d86230c560b2c35085d10bca103420780b7060e23c20bac303161201ec1eb81430862060a05ac3ab073d00de01b852d094600b41c881c7026a02b4350817501fa09fc07082cb081a0dac2fc819b03b2077405a86f3048105d6146888101c210a443c835508ea142203bcb090876025201fc883085221ea01bc0e1006e144c1fe8401007e0ffc28b802d0af2070c03b8562807f00fc28681750dd100de251802d0dda0384206852b06d60e4437d835101fa09fc01b835b0322187c121811100920e84056419186062c2403d8167028604342d340378a56003401b803d006200fc12181e103222c8c2aa46fb9122223c42b8871101a1f4452083090c4618ac2e885e5081d1bde214887e8ddb0384206852b06d60424376803f076e0ef430d8391015a1bdc07e827f074317e4372819d07411bde4478857101a244c3cc46f38e822c22372c6e50fb11bb608488e286cb0c0c1b246e98a6a08aa121c1dd03b21d04028803f00f6090613c82410486155201fc703045600fc2a844a382e20a1c14480ed094606b42844391872220fa350c5170d411b960ce879e881f1e8c197840f06591086440842910f101160a980450841097e138825e8dc30e7437d46df8aae2c0236cc42d0ed100060008708817b000405e46d780021bda11cc00104711076000841c8bdb00042f6419f8002067a06bc00101ad0e2e000838a84eb000413a421f8002087a329c0010ca5009e0008026824f000409344d5800213520e4c00103911b3e000881a841b000410645098002142212dc00104b51afe00086f284bf000412f46b18002222a2f7c0010bdd1a6e00087668d1b00043bb45218002148219ac0010669189600086248c77000431d4599800216622a3c0010a8d19b600086be8b2f00042cb449d80021272335c001152519860008b1c861b0004186456980022ad2131c00104c5028600080a0804300040104563800228ea2b0c489099e1d92258c4b3099d121614282d10f01097606a866c83df1b7c2678882813f000425e855709a61a041d586cf013e12042b181ef04ba29d42584481897a134c1d586cf07d608042888125848e168204fc001013e023404e8124850707941414473898a2972208c32d03c6094c50b43398a5a0ce2207c10d04aa059c3358798880b145428c82870b42294421e4179910605e440543cf8aae293a102c205112e091c2a743c388a61d7a1d6c35f0ebd0e7e25b861a8673000418a833881ff0b3417c8265034e03fa1c8c839092620f21b2c4c500f608ba1adc80f092620421a8c85b09262172107c20f0c010b1606382c509f909b600084b309a6155c27e80c70d0209b42548ab50a22168219ec269018d0b16000852d0bea2ad42a640ff8d6e078407f834c80db01b41e142c385ee1f241c642af855e0b9438d42af896e0eac2a584ac81e31a9c0788517055d0ac61fe872c855f0eac1548827084908de17b8af48447000438d81230ad1086625c81f50b2a2b92108c31d079d070628e80d580022a8204bc0d5012d060626f87da812f000404b4125875a12c206cc4b71699031e259868c81270eac25b86a7084a292c2028124809707c403d804b06b60d9456a404b80020bdc290802105ca031a024c45309be12ac2998b48808f000407480d880030d4400080e70125000610880490096011c00081c1102e1a6c0c081dc84230b4c02442098ab62bfa0efc559149d024e02482c5035e024a0edcb010009075e25e872e83a704341c041bb85ee0e420b7c4c31499013618482091471012602482cb00021bb4024816f00021a6c02680470096076a0c0c19b0731013602480010d36074c026862314790136000869b009a06042df810114f5060600086e1000212245ad86e482df0b440e0404d80021ba402684930dc1013600086e9009a012c24687a10dc904060688526812b0c0c03d84c504610126024839f0432038421681ba810f03b4180840d0a360a92024c04906d600041cf808707fa2d92043c095010e05ba024c22306a20004025804902020adc183818102ce2bac36b41818432102c070839f13f205ac0dd41018002060437081d702020e7c2148af30db1075e1a880010d36149429886230b7e08640688a7b01ce07020c0c0010d360d441118049008e060420587190002075c0e0826b06a61ac20ebc5250a62188c2df804b008e09f414c82110679060600086d706a2000434d85250096281402489c90562288c2988621055e01345148411081e28ac2b084890a96152422184850dc905be2ef8180812700bc1698047009608dc00081c106a21a6c370839908e6066c0eb8660805f0b4c0b782c50586146c28a851905121c7435f802f0126012c0ef848104e600b238ec16f0a361b1a38bc889092a234a161c2f901ce0b0a389c4a9095e092442f434189820d02385c31d0b410d5e42a8495107d02b605688dd06ae2392107c5b7041d1c2651d840c8def147411cc4050806)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c3c882250f8d07be24882cf0e9107a61b9831282db05b401584990922125c46b81e789820b120b6c02b02da079c2488497006e0c0c2c0882b0a4a14c431185bf0922125c01b882b04d20f3404a41e782da002c1c580050922125c01580371056119c07f416d82da00ac0f3852506e60d04068823a83cf124401b8751085a208a0b6c02b092e124409ec77f085a04f207fc491092e00ac3d988d5109608940f4402b8ef200fc3bc802a81db06bc126402b851e126424b846f006e236c41681ef0056081c076886901fe213451e862b0bca188c2df84850fee0fec53d819b01a210b403b878281ff28f431585e50c421724292830912220d4c3c7832d03ce1bbc0b685b881db0a3c24c849700160bec132852b0ab203b442683110efa153c1a484e902aa10b412d878281db0a3c24c8497006e20b429280ff0a6218842e486230b7e1fdc13e8265154e066c16981e103b206e41598307020e0d0a015c497051e07bc24c8037105a236c3da802b10d20894426842d000a1e0a015c28f0932125c0f78037105a14942168783000a213401580d101da2a3c3fb438f871e25bc1c98a2c87af1d3c2168820875b094c15ec4c7057908960f2891081eb0fe41124037806e002c1d680f5073b113c1ce40f58362068c2b1852d0592151c06b80f4875b00dc0e6c373113d03d607a851d039a033c2318325063a2be42ef812887430c341a1439d86de2c7a01cc0350072051a19ac335028d0c8e19184dd0f250e0e1c1848d0b5d0e0e3eb84910ff90d6e1b9858a862713041a0889f01b60a3211dc23b113d0b260d881a300410a36306800b08ca145c288828c837b07fc11f81bc81ef0b2418980f7056d0b16005860d06e60d04232845101ad001e1ef8006853f0fcc1f880a0842309cc10441e990ce124442b4037853e00dc01f813d892e07a201bc211006e0b142968557053e002c01f8497092223540a685870c821fcc3d9884b114e29043ef84290c46034445b85d1097a04f41fe8af911720984086833500521334213421184220a7c1ad835111890d6e108829f085a1dfc1a8c491007d0b162ab800b0966134c1624327885a1d1a185c2f1061e11c2182c2fd0af9080610084ac85830ff428e42bb8a6e0aea15ec5370dfd07762b484fc81df03bc0ee429f806e0a3e005830a84e30ff414f424190c610b43ae4037806e084624b803e83bb03740104127858e09c41a140e38a5e071c16581dd01c6049a0eec28f057906ee18e81ba806f00dc0a68240806f00b401b87f70482002c0ba803710d222a416581c70a5e002c52086230c5616fc2f28211109a2a9c0cd81d903ba094c028832d060e2a5c15b867d01ee0ae627584e901410ab61aa80db00410a7e282861e851b1074206428381b6000201bc499006d090e21488b6848309043c184990ec509061208499007d090621688c881c706b407141ef9102076e24c88c883af134457741bf875e12a20bcc30315a10096145816302be0094160413b86120a0a05bc14904861732026c439045500fe01f80b7048100fe01f804d045a00da026c04d007e00dc09d82ad060a06fc216848902f106fe01b803f062a173424487648277076c026803f006e0d44096813b03ae0c9c216879710ee1f3c15c819d07fa043414f81ef084e18140df839d051a22121a8c037007e160c026846707ad075e01f81d7006d0c1601b807f062a155c17e84f51555076e21581da85731e5c3e7819d03de1bd455241db816e076a0f7c4891105076e2148760837f12cc269852b08a60eb42b9404d807e220402681be82771f8401b40b7807e01362338036807f013401f80370aae1904120404d807e224401b804d111202dc36c86e50fb2038441f827f085221fc1fe8481081a185c44c40b78aae161c120404d807e00dc444855715121b6201fc03f009a00dc0f780370aae04cc0ed864307ad013601f80370aae220402681db037d01360998036807f00dc01f88570d9212241858858807f01341a880370572155c1ad8383007e0c1455e403f89122434070803f07fa10341d084d9029202dc1f781c702750e863cd8873033a2d0c520403f861600fa1c1c90d097a1224236435b8d6a122441d830b897a133a15cc04d006e155c25f830b085a14e424482b911050c2e2ab8587097e14e424487650573136431c404d86a21f441ad83830f3220e4371803701c222044388a4108521f7c311862b10f216fc2e885e507fa12045538355081a1b1c446804d11720794406810d0c6614b42a382cb084e0c2c15c83b7017e26821c1c0370aae161c1ad435187060d4401b81ef885a12f424481ee86a30d441c1c3a1006e24341c183d7897a15821c1c383006d0e8601b855715121d8a1cfc4d309f9076e17b81da8723079432343838aae2a2207fc55901fd00be073802e837f10b43b14037806e0d6c0df8383006e0d6c0df8493085a221a1c1c42d11110d6e3b18351885a2202193c755085a20da020c2550081064626f8190851b079456d424382ca162419342418db22222107c25904ce02820c8c023070622820bec17d02ee295405e811d11d900de01b855d006e0384015c2fd0ab214e40c882fd0ab2144c1fe840102f600ac0a0419185fa10341de84f682eb0bf419c402b8ce600ac2a84037806e064400282b102ea09044434175832200dc00282b102e9) (ReplayFast.packedGroup 6 0x12dc52683cb0c1201042ca8541023607cc0df41cf9682035625b83fd05620eac1aa871b0d4e046c06a83eb0a8a1c4a0e5c4b701b907062b181c082730ef409c41c9886a1dba0d7c2fd01c20c140a083bd0e6210320b6c43509d22d22073c2fd05a6039a092c1af0a4103c6092843c80f317ac1fe8687044501ce25b82f503ea1b3403c8073071601742cb80ed073605b402683a50959027e269809f07d6145c28880f10b4106be0fd80ec835b125c22f803e834f1b8456d41a1896626c20bec52d0e1505c625981d681cb114c072416b87ce05f20aec69f0669012e030804a81e30abc078414982fe0d0a094c2fb11ea0ce2087c2f70ae103be06b8af881cf05ec1a640e38a2e0b3420640dd8ab2292a067c5970ac600842058224818b134c40c40a585ea07d405240b782be0282059c0670055025e03782de81231afc36b4087853e0aea042c18b06c5013627384e50141011e2ac83170ef901061d5871b084a145c2a083ea806b2bcc01a403189a612cc56384a90a220492013c58b00550066132859e800f03742958007050a0bcc47582d1090a025c0b883b104d6007c22a8361047e0312003c019000e03741fe8b4101c500661688047000e039c57c836b005e03bc16886b71682057406e8019010e089c15385370336133c01383b90bf6180455185b7072e0f0408780b311ce079451a8834804f1e1446f87b70452232c435884f105e05ac0204019800e0b4406e802f08a60524018400781de001c0a6850e800f0b4402382d101ce1adc01780dd016e03bc003805f00ba021404888f30cb21b5416b8018800f039c04380e705a20a3435b80dd0a5600bc15282a70a3a14dc29a81ad004e013409480cf045610e41ec8006803309e400c415d81ba06bc15182f908d1052629581490b9a1364125847c8093012409a413d827a10b42148770823f1e9421487aa821f1cfc21687b080e301c41e240dd94fa08ec16883590aae12f406e81a705fe1e0408782690a2a1464143820502ba08c207fc4bd0aae134c340829f063503761ac84bd0aae0b4407f80e70bd60de40e784811682021c15381a10cda080c0e4811f07e60fc41d980dd0c120a7c34682750a92072c128411f9682155c27e84db0a8a00a408f82750a0d0d6607f802c824b155c0cc8125049b155c269824d0b4108a61ca88dc83b312bc25484e71651073e077850e809b0224046804c83670f343c641999492184c2a7415d89a6155c28183b5095104a6094815d02be1542077c0ef0332039c35b419981de00ac25c82ff121e069c55d81d90366035411481cf03320d62114c0ef005612e448781d90366069c11481f306b30bfc5228abb03b2035401083ed08110a2621b8634849b2b0c2a640ef81fe03ba0e5c1cb09fd044608886ea843f00841d7821e837f0d6403080d5037e0082077c0ef005612cc2ab84d305a229ac0738405054e13f40d084810aae134c1f8824d087a14442d088af0a9909365948a51013610e44e641c996820b0457c8a6d0391044628b874c8093114c26f852b02220124255824b0b1903be0158a7d067600b2018c3fd07262d04017852b08a60b04143828901de0934412866d00610cee25b852b09be0cec1af83c2856b0a0418482b486c3116429584df06c211ea1f6c53b0045031624f80c5013607fc1cd43cd885a234a1cdc2e702ba0bb2114c4b904510de63a9839a85f30de417c439b851a10321cac84f03ca1eda19fc395078900c61af85370786138c206863b0062078419f839b01f2042a1dccb2501590ec60d68b34849b2d041268393803a0e4a1cdc09b011209e21c5c45907150e4e1d7882487170ea4565437b885222fa1b4c3ed08810d6625584ad00c603521a7cb2d06d108fe47582850dad089e205836d044d02ce11e88d0813309d457f407d92120dcc04c40358a4e24241b984c10e1e0dec01a80010d7201f404680b30762299a105c09506ca08fc105403d812a285c5b981830312018401e83590d9e148423a834e868314b41a043838336084a1b8c37301c21e1c5b9870f15f213ca0e9c1d302810d2629383730d7206d400043418aae154218dc2750a05089e11382a486271c44216865485f30dc42cc42cf94b2056a166c0eb01b61afa162c3fb14f604060cd8100844f146c1134097850a025a012c31b00490ace1ce849c805f0be401742ab80e2132a150c909071503b62ce85ee805f0b34076802e83b3146c0ec428d8a3610041ff866d054d0996214825b885a1daa11dc0e705a224142f6823a810f146c3638226808f2414023836d010d0936077866d055508ee3638046844f0a1c07786870b310766143828905421a1c363802082db0c8418f866081930bf4169817b0191058e14083b8812f0b44179809704d5058614082da827b1dec21588b281d3148c2928814819f145c28c8511019e058c0b0855081bb10dc30440998a2e026435f404781ba06b40d0804681bb0c042d282ab01d21662023c301008e1664152402b81ba00ac016816d01ff06bc0e640dd82da037401f816d0056076409e83010922125c01b84bd000a1604415872f01fd076601b810f034e09a451b82d103b104f6248849702da00ac09e80dd897a0dcc1a0862d01ba0a32112c303073505b60b681ef83ce00fa0b6c02b006e125c248816d026e0e0c3e087f303de1604474822705ee)) (q (ReplayFast.packedGroup 6 0x65637e80d282d7016c02a8631133d054e216863e817b001c34940ab8e2a02ac21686568157001c34980bd0d8a034c2ea859100aa016411d8729015611cc33a40bd8ab20bc41888153085a195c08e838d0f7e1a2414482eb0a9e02f40b584a70689028e0518a4b032310b431e417582ea02c20c7c07b067e2dca0c4c0210b2e228a00ac015000905d6556809080ff0ff403f8af882cb090c462415b8b82021e04383fa829f066c38640c3848e030a099c173019104460888190812f0c0c04b413180221202089c14f0225048e25981d68243069c402411189c2106a077c45f077101860308066816304443f780ef0fd602c40ab87e9092a1f3a088c0b1097e03bc3f58683099d03be05887f1091a00ac19e87ee8187168424181a081631fc4045c0b10056030c1e883730115030e06187eb01de12243f440ef81861fac015844d0e1a031424687ee818b06f406240c38ef202c60d687e8813f000409b40998722192436e40919092024441b8099100e027c2488846813f001c0ba87c2813300dc4244091908a212424b8836810b013412e406d80220b3a030c4b303fa2062008c557097a2d5404f80850122018409984bd0d2e01b400883e9013204c413840998312063a048c08502662d0425e80b107e2065429c4085897a1a5c35e406d80da171c1e481cc80db12f409980610346063c1fe839d00c206c432284bd0e9a165c0e68123084e0bbc1d1816504ea08140424061826612f40078577013e176444f86190a2e14642888451031e1d3404881230792109c17783a30766059404c400f80c2003c25e83ab02220cac22d84ad0186048426b84d5053e01b2007c133097a003c002826108ae02c45a0829e816312f4058400f80c212f434b806307460e9c0ad841f026203bc00782030a96059413a8503063e0a7a098c15b0a2a152417740ef81de12f403184ce81df0d9c25e869702b604c41d380630a3a03bc2cb4195897a10dc130808481df0dd40774061897a04cc0da83ab031e07dc0cb819500c206dc09884bd086e0a7c1ed84fc836f1a5c0ad418f83fe164c0c741b5897a14e41708a26814b06ac052408b83b2022a0d7c373004d069e01581ad0fee1fbc1b981a70116179a0d3c02b035a1fdc1b981d90fca10a43f741a587fa0dcc2ef41038646155c25e8503044617d200fc30300f6040c1b24011803e00440db41878b9a23cc267413b850207942248895075a04ea0bac1b507310516329830d0305040e0a281e3069503fe55685bd154609fc1818365012a078c12982db046604340b38ad081ef0c2403440ed847214a401040cb82ce1332064c2b10009021e0cd80b2810b09d4043407f876e109a020c3710082036c03f844d043615fc0d281bf004101fe1b781c680830dc42bf8348803b00ac43788330612214a00dc01b003a2144020807f00090106467801d0082214203fc8cf003a214421482b1117d010617b873500f610a445f811d07fa193c46682ed03e203da00ec01d003601fc436804110620c2400380690ffd010600d801d05aa01ec020852d0e6a233c21488bf01da23341fe83550416151c042406980d2034455685bd0b7e2a8c2ee84110c6501a603d8303161205140b385ce8083006c00e88cf00820dea00ec0c9005a001c3ff80c911b209ec55385bd15461ee42ab80cb01fe23840f2801d00d218ca07fc0cb064614b42ab82d509a612cc2d082010a9a0c941ef80fe8197001c3ff80c911b209ec55385bd15461ee416a807f10da20c451c88e703c6238421e84b30a22098412640c983d2006a061c123043d01fe239801b119e1cd421488bf01aa00bc4678429117e01fc41888e1000a2144061823b11b1030e3dc81e50ffe09f41fe844704f6061c2e98605034e058a03fc01b0e6a05d200ec7b903ca1ffc13d829480371e2421688ce80130b4c061827300fe00240e88b3d03aa006c159802c80370bf40bd82d300120744064801b003a032c52180dd0a66130425b834708ba152428e40c982f60bf4081814080130b4c004407f82f6189c03f830f02ca06bc19b407f85a605ec313816500fe1e9a004c3e30012059459e825e8187152c004407f81860322000c57f00fe12d42bf8000847f0bc41458705067108c62ad8230847715642f9422b86ee105c305419383262ab2052c4c3089a029420b40d7858e035a0dac19b089506960da81a50041080e2cb82ee83fb2cac27f41bd8312080c25981bd04c207f20dec20303f20bdc0c48061037a0a7c11d8115066208aa101c005040508ee2c083f7018d06f625e818903ae06f2118c4b309fd08ae0c48007036d076615883ab0f0e076210cc6d10a3215ba076c07b0db60ff41a486b90559005e17a8219089a1a2c0fa821b071603b42cb86d1002e0f742034209833a09fc2fc4033806611aa006c01b001a06da102c24f09fd0766260844d082e0eac0ec41cd897615ac30c839d0041035e1918273062a2b141d08208800311341b981cd0bd206c42b18001040a035a113c44d07d5071e1d4878681ef0d54312407f838e03dc03f8315024e0ae2112c28b063a1e2a093c17f024d00560f8801484470c9414f420586da008c1d4834e8343155c26981a10b4215340b2829e82bb03840ae40f18a26145c078412585ee12dc1e3812503e712dc1b683a9077d075e2ab839e837f07cc1b240418756) (ReplayFast.packedGroup 6 0x3c004825f03ce0b4c1a185a3071200fc1fa8107071d01865a081ad00c1003600380f9001a0782030c2d3008a10d421b825f0012003c0f3800700c20c541a1817f0142071407d82b680c303a429886230b7e05d414d8326801301142ac800901cd01162ac802b001e01142a883190125011601585130d4d003e0f3855900c2003c02240618622245421a82d300c205542c2406185a6097c23c40358aae13fc2a781dd0a9900ce01a80330789016e1e9835d07890006000808280b30bd42c0401f803e176c03b40578b5228d202ac61b06be2282029c87f035e00fa023c22b00fa1c32020c435086e098a017c2770291009e2ac804702da028200bc3d9016d004e269855700c10006055803702e602ac00b8027091a12640c680010302198a000c0270156126401f80ab0002004c013800700aa016457385b30932056c33f4027804e004e00986230156290434e40278156009c0c68491007e005c0b980a5008200bc3314041800e19fa017c0ab0166066c05140278156004c00b85cb02e6014c01380070302137c09a81a70ce206e40e180eb0bfa1c8c18384b5089606c40a882570a420c4a013c17300a612c200bc0ab0002005c00985dd02e6009c1968307005e1b0c2ab84d30b9a01840c684890d7500be0558001002e05cc1948493091a1aec0c681570091009e0b980ab04a6031c36184990d65005e00985cb02e602ac0008059002e14943c788950372094c0138007018e04d4017868e804f01640558001002e28e42e9815b0026149444a82530b961e3c0dc8173018e04d40164017800e19dc02c80570442066c05580b30081004e00380170336004c013807302e5009e00b819b0ba202ac05981ad010d005e033802700b6004c2df81730156014c00b809e80cf009c02d8173002616fc23080a880b7004c1128172804f02ac01b85d10b7e000402b80268027001c03380130b6202ac02d80790ce2124c33440798002015402c8ae70d1e0674391405b8b62016a033c5b102e61134386819b000e016e03c85bf0156196c1fd80370cb9009e013838101a6019a013c67907f61a52009c1730156001c00981ad004e113402d80370101016e0b98013000e02ac0d68027089a1c340cd85bf0b62022c1fd803700b5004e05e85d102e6065400982f70dbd02f60b9844d018a1c32054c0ab013f06b404f408b8156022c0d6819102761a1202dc0790cb9010605581ad0d45009e325842d0e0d004e00380868003000402981730966004c267818c8027004c1a880aa80030004055805b0027000400980070d1e02ac01b80b30d56066c0d580a30ce1004e02080ab0422207c054802b006e009c0b883b3070a0eec0c6801302d502a605980aa8147015402c80c880cf001c33b400181560004017c48d0319000605581ad00021de452086f080030104311802f0002019c00385d1032a08b4043409f8d460fec3424087820a1a12033c0ab00b706b43914001800e019c31186030b7e16c4000847f00b501b6280806c80b71a3c16286aa80030004185873700b604a4338405b80b6015402c84a5042611240cd844b0319019e3118067010e1b0c02980d6810f001c31185d101a6048431185d101a602c42ad80a280cf17442df805700b2001c03380d302c219da033c007015619e40438694805f188c02080ab013e06b40178067015102062e8805700b2020433b81610cf102a62ac82070152296a040c5d101a616fc34a814f07f5019e301805b00b21294264826f0a16063426380ab035a174402b80590ab214ac2a7830706220b7435d816f02a60242017c0ab035a188c30185d100ae016403384c904de0634263802f0d4619a40b185590a56020435d402f8c060164264818d098200bc48385bf0b6201e405e865c80f3015402c821280cf02ac0d686230b7e16c402a805900ce1aa438f866f000e04dc53d81010425019e05581ad00ce19a4226870d00f219942148666817b0fec32d4079889a089c15482491652156406c406780ce001c05e4067815606b431185b100aa0164109819b032e068431185b100b20154109819b0ba2034c05581ad0b7e014c03386a30d7629ec06880788343019c37c41978852019c38340bd815606b431185b100aa0164342838300cd027e0208195000e188c05e8197013e188c05e85d101a6068400086c08343014c1788338832f180c055848d04de15ec0c640bd8ba2001c34280d3047e1aea020c0ab006e068434c80ab0056015402c80410cbe03ac365844d02b616cc0a7821280830a5c34c80ab0056014c0ca86cb0082056c2e98017017906560d680aa82e700ac055413b85ee1602075c05500b21842064c5b507f502f633d80d30d5d02ae0558657085a1c52055c715032e02f435680ab03761b12055c0ab0da6001c34980c90cea015c02c80d3032a08842e880d10336177403b40c98e2a065c05586d300ae016c02a8059000e1a4c06486c501a608842ea819b033a1644303872915ce1cf403385d916061ce2064c207019102f605e871500a604ec33a81b70d8a10a4380807b02e6233408e80eb01b606220dbc0ab01ee1b4a09dc0ab0da6015c02c81b70d8a225411082550336067439e87290c5e019c0c68739027616020dbc2070e2a001421482b10e0106d636881f505260bac19080848343001c33d40ab8e2a02ac0cbc4290e01))) (q (q (ReplayFast.packedGroup 6 0x44688007026e14b439d827f0852004c03483fd0f76177c1aa836b06e60db40018547033a0b0414c84430c6d00862118012803f11d4009401587fa004a008c095098a0bd41b281f1001a2dcc05d84fb031d00361b68010800715942b68035002a213c020886b1196001c3fc8415001a00ac184882f068214b446f8555098e007c3db803b005e095446e80290006043401b88b8803f003400a884f008221ac0158309105e14b423a80070ff21cac1fe8609003e0d541d3818b00410036006842f002a213c020886b1196001c3fc872b00f6293c1e7801f0a7a237c0cd8aa70b8a0ff42ef8355119a17dc0c581ef033e0da407680db0195003601a8015109e0104435872b0f6e00ec114800d158200c201dc72b01a9003600a884f0f6e00d4020886b0e5608a4006803191be09541fe85df06aa22540f7836d105e01442a38418801b01044358015109e08a429b8437086a22ac39584cf04ea006c1c381ef06fe0034184882f020629241658a14801b14d401a8015109e001c3fc8041032628940688109001a00c201ac0070ff20054427827f008221ac39583070056150c52780d50f6e237411486dd0326174406885dd065e0cb40b382550062237c0068ac080570054427804110d6001c3fc83fd005218242ef810d076e0f94097816701a200d200ac0a7002a00fc2a18a4e802b00ac39582f7007e04743d782c3002a0bac28d829303f21a241448435014201bc04b823700762dca020c0dd07fa0c141de85de807f00ac0024035823a213c08684150e561934381814710d60c0418187f90f6e00d446f8255119600bc001832d060e0c2441785f5098e00dc45c80d511b900de2ea8567087e13c201ac1470c9a1c0c006c3010ff20c0c435811d022e0434465800d02621edc427872b11ba08a445c88ff0ba220bc2ee83fd0a5a0c8c19981c903320a7c21f82751421003608e884f06021fe413f83030f6e14dc086872b04a6133c00d813111ba003415e89b6806301fc09f402f84aa232c2778013109e081c2ee85e10b6216fc2e88567005e059c0b480310ff22ab421f84f1005a131c31488dd045222e405f8ae680630c040a680df03a620ba017c02f000e1fe2017c5e30bee17742e888cb109e081c13f83fd03de0da421780290d4e043411482da8057157c011c2b1002500461ba80ce800300dc000400b885202c2004c3731212038c02281f300460e2c37380408003079c0d68009000207bc431802b0852004c05a849110cd0006000800903de12644168557001620243208010801707bc004800100160b540158491009220aa005c3d7079e12644164001801200ac24d81ef001614940968031005e0c242988911056a0d4c31186210c56010c0a585d10b92179416c878f065a030411a818503d602bc2d585ad094216ec2cd811301e600041be80f4805f00c4004800b000e038429285310c56179431185bf001600bc3ca80fd0f8900be0178133023d00c62928009001600ac10380e10a62188c2e880350aae1a04320803101e2177c1db803f012210a406a8012807f0c241a9861d05b100d6004802b03de002c10381db0852073c0094025891e07ba009c03500260094150802b0d0200fc02384b1116d00fe012849100a500d601f80351176011e0d68024806b009401a803f006e207201fc057004900d6012800700a612640098025008e066c1cc87e48067012c3488624804b014c00980250ca2230c24a81e91179009600387e700a6004c421827f004a230c2ab82a1079e12f445e87a901ba06744308aa70b8616f42df860715461774245801b0a56017404c88c0804b014c012803e803f007c07f402583d2004e00988b50056004c45a835b0049004e009850e8033122c00d4013802600cc00c875880670d6c0098007006a009425d875700b201b41b98032803300640088034802700d428782d50056004c0124035827a0154216803480ab22cc0298499116900fe24a88bc806b1dcc24c8052804b06b412d88ac803300242874011803214b40be831d068200943c984db002210e200cc00b035a00fc015400b835a0904005849103dd002e01584b70056015400581ad005a006425984d3006a031c091851104a602ec1ea843d0cd6078c44a884b0642175c21b816480bb039429584b7131a030c2e6403f896e1a9402e84cf007e1244415405d905a015e24c81ee80a3123c24c801a803f034400f40458e1a0dcc0d881a305060b22020c4b7009a129c038402f8056009e0fa82f7097200bc117860f04ce06a4013821900c606d2013c1f505ee12e4017822f0352183c133805f004d00be17b805d00de01d40da802782320454042401984da00aa007c27d00ad0036222844911b900260d780090ab2001c00682fd006e06b4007809b013a0c640bb80190a56185456084ed004e154c068815f028100660038037035a0034007817700120bf404e8089011e1ac40af814101a2009a007c00d02f60024006800f0032001417e8b51005e050409580cd02720372017c0d1000e00dc0d68009004f0a7410e84128033072c006400f83be003600481ad00310026022843700122d04006854b0d1a0b4c017400d801201145a08041046200aa004cb410ab210cc03080d1008a079c004800f086a10dc12f82d300a205fc006810a801f0c540934009808a10dc01384350d36) (ReplayFast.packedGroup 4 0x7b44778027093600cc006814502b20234027400d801a00f2019c09505ee07c447780390065003626281f111de010c05c800d031d007e26281f103da23bc17b801305d205e419882930556051400f4017942e0bdc173851505d604544778259041e099c00b855507c208340c14017802e0f7c0c14027804e0062010c36500b6067a00fc01f004200fc0c4404787b2013a022c49503dd004e08e8012807f100c009401780be005a018c121004a07bc0f4849500010096018801b0086009401f403180861de400081ef007612542168030805710a40154043851e006c02181e70001010e24581ee8083046c009400388520dac2c7801280030004001403f800206ca00dc001003500ee0008716806f00041ab403580022192018c0010f1900be00087bc805700043d840298002234a00ec0011051006600088d1000208f4000801d006221bc01780290056000c25e8187003207ba00ec001006221bc0178007026e239401a87bb005200ac419801d0a3e000a01ac001006221bc0178853000e04dc01480f7106500c6000855905fa23440178853000e04dc11d8a4f1582000c3dd819d154e170c21485ff002603bc1fe8214805f000414884f8805300a4015c00111a210a40d28012805300044298029060e00040f780030916006c2e680ac8053)) (q (ReplayFast.packedGroup 3 0xdb40cf80410285000e01280050086000419d8007003200dc022803b005e000c10440078086001c0184005804a11dc008800d000a010c00380dd001222c4295861b09be002c1af82448017003400280230016003400081e3000a008c009819d085200a401a800f0039004e00680050056008a004c00d000a010c00980090001004e00d800d000a008c0218429090e00a2008c00d05ee043c0fc88f7000a07ec2ba81190a5a0a2c0e0801300ca0c7400882bf008e0492008c4e5009a01ac0ae400d801a131403d8a4f0a7e004402f811905ca0b8c010401185ee01ec0a1400d802e003410b88ef0021003600b8095003e) (ReplayFast.packedGroup 1 0x4a07a400080430059000629580250006000408880188003010c000849b000a10a401d4005808613142f8830300f6001400a85df0416)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16824 : (runProg 6 (evenMask 217) (s16824,get4 s16824 0) p16824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h102 h106 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u100 := (R u108 (R u106 (R u76 Z2283 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16824 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5412,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1073,Z7469,Z1073,Z1073⟩,(R u121 (R u106 Z2119 106) 121),Z3783⟩,⟨⟨(R u7 Z316 7),(R (R Z5687 u100 100) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1248 57),(R Z2663 u116 116),Z4284⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z6730,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,(R u126 Z1545 126),(R Z2927 u116 116),(R Z4643 u124 124)⟩,⟨⟨(R Z808 u112 112),Z6864,(R Z808 u112 112),(R Z808 u112 112)⟩,Z1791,Z3386,Z5043⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5488 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,Z7713,Z1110,Z1110⟩,(R (R Z2342 u110 110) u125 125),Z3858⟩,⟨⟨(R u71 Z333 71),(R (R Z5798 u107 107) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1317,(R (R Z2741 u54 54) u61 61),(R Z4344 u112 112)⟩,⟨⟨Z641,(R Z6754 u28 28),Z641,Z641⟩,(R u127 Z1595 127),(R u57 Z3020 57),Z4680⟩,⟨⟨(R u84 Z892 84),(R Z6972 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R Z1894 u38 38),Z3471,(R (R Z5278 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5559 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),(R (R Z2479 u44 44) u64 64),(R Z4074 u100 100)⟩,⟨⟨(R u1 Z398 1),(R Z5833 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1393,(R u126 (R u102 Z2815 102) 126),Z4407⟩,⟨⟨(R Z701 u110 110),Z6786,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1650,(R u127 Z3245 127),(R Z4940 u100 100)⟩,⟨⟨(R Z940 u20 20),Z7153,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R u102 Z1972 102) u110 110),Z3566,Z5322⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5630 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u84 Z1215 84),(R (R Z2585 u54 54) u58 58),(R Z4206 u100 100)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5864 u124 124),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,Z1481,Z2863,(R Z4490 u100 100)⟩,⟨⟨(R u71 Z748 71),Z6831,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u65 Z1700 65),Z3321,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z7334,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u71 Z2019 71),Z3617,Z5391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5425,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1077,(R Z7591 u28 28),Z1077,Z1077⟩,(R u108 (R u106 Z2166 106) 108),Z3809⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1271 121),(R u52 Z2668 52),Z4295⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z6735,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,Z1554,(R u57 Z2941 57),(R Z4652 u112 112)⟩,⟨⟨(R u65 Z843 65),Z6875,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1817 u107 107),Z3413,(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5492 u112 112) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,(R Z7741 u28 28),Z1124,Z1124⟩,(R u62 (R u46 Z2351 46) 62),Z3863⟩,⟨⟨(R u7 Z338 7),(R Z5804 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1339 u122 122),(R Z2766 u125 125),Z4355⟩,⟨⟨Z649,Z6759,Z649,Z649⟩,Z1606,(R u57 Z3034 57),(R Z4687 u124 124)⟩,⟨⟨(R u84 Z902 84),Z7009,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u102 Z1903 102),Z3519,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5570 u112 112) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1171 71),(R u57 Z2518 57),(R Z4096 u112 112)⟩,⟨⟨(R u65 Z424 65),(R Z5840 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u76 Z1426 76),Z2826,(R Z4424 u100 100)⟩,⟨⟨(R u7 Z707 7),Z6792,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1656,(R u127 Z3256 127),Z4947⟩,⟨⟨Z969,(R Z7249 u28 28),Z969,Z969⟩,(R u7 Z1984 7),Z3572,(R Z5345 u112 112)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5640,(R Z270 u38 38),(R Z270 u38 38)⟩,(R u84 Z1221 84),(R (R Z2610 u116 116) u122 122),Z4231⟩,⟨⟨Z483,Z6714,Z483,Z483⟩,(R Z1496 u125 125),(R u127 Z2868 127),(R Z4502 u100 100)⟩,⟨⟨Z768,(R Z6840 u28 28),Z768,Z768⟩,Z1706,Z3339,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z1044,(R Z7355 u28 28),Z1044,Z1044⟩,Z2030,Z3644,(R Z5397 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5452 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7638,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2207,Z3825⟩,⟨⟨(R u71 Z325 71),(R (R Z5696 u100 100) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u121 Z1279 121),(R u52 Z2674 52),(R Z4306 u124 124)⟩,⟨⟨Z620,Z6742,Z620,Z620⟩,(R u127 Z1583 127),(R u121 Z2955 121),(R Z4663 u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z6922 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1825,Z3425,Z5203⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5501 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z7797,Z1128,Z1128⟩,Z2402,Z3875⟩,⟨⟨(R u71 Z363 71),(R Z5819 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1358,(R Z2771 u125 125),(R Z4374 u100 100)⟩,⟨⟨Z654,Z6772,Z654,Z654⟩,(R (R Z1630 u30 30) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4702 u124 124)⟩,⟨⟨(R u84 Z906 84),Z7059,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1923,Z3528,(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5579 u124 124),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,Z1177,(R u121 Z2542 121),Z4103⟩,⟨⟨Z440,(R (R Z5848 u112 112) u124 124),Z440,Z440⟩,(R u84 (R u76 Z1434 76) 84),Z2852,Z4451⟩,⟨⟨(R u7 Z722 7),(R Z6808 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u1 Z1666 1),(R u127 (R Z3260 u125 125) 127),Z4961⟩,⟨⟨(R u84 Z1002 84),Z7273,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1995 7),Z3591,(R Z5357 u100 100)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5674 u100 100) u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,(R u84 Z1225 84),(R u52 Z2620 52),Z4243⟩,⟨⟨(R Z514 u12 12),Z6719,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u126 Z1530 126),(R (R Z2902 u54 54) u64 64),(R Z4599 u107 107)⟩,⟨⟨(R Z780 u12 12),(R Z6845 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u106 Z1746 106),Z3353,Z5033⟩,⟨⟨Z1054,Z7404,Z1054,Z1054⟩,(R u102 Z2059 102),Z3716,(R (R Z5401 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5482,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,Z7654,Z1104,Z1104⟩,Z2310,Z3835⟩,⟨⟨(R u71 Z329 71),(R (R Z5703 u100 100) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u52 Z2683 52),Z4319⟩,⟨⟨Z631,Z6748,Z631,Z631⟩,(R u127 Z1589 127),(R u121 Z2962 121),Z4674⟩,⟨⟨Z859,Z6937,Z859,Z859⟩,(R u52 Z1834 52),Z3445,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5526 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1141 7),(R (R Z2449 u107 107) u112 112),Z3955⟩,⟨⟨(R u71 Z369 71),Z5824,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1389,(R u126 Z2807 126),(R Z4396 u112 112)⟩,⟨⟨Z683,Z6782,Z683,Z683⟩,Z1640,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4715 u124 124)⟩,⟨⟨Z917,(R Z7118 u28 28),Z917,Z917⟩,(R u102 Z1962 102),Z3545,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5593 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u84 Z1209 84),(R u121 Z2550 121),(R Z4116 u124 124)⟩,⟨⟨Z472,(R Z5855 u124 124),Z472,Z472⟩,(R (R Z1470 u30 30) u61 61),(R u127 Z2856 127),(R Z4482 u100 100)⟩,⟨⟨(R u71 Z740 71),(R Z6819 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u65 Z1692 65),(R u127 (R u126 Z3294 126) 127),(R Z4972 u112 112)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z7310 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u71 Z2012 71),Z3613,(R (R Z5361 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5681 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,Z1232,Z2657,Z4259⟩,⟨⟨(R Z545 u107 107),Z6724,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u126 Z1539 126),Z2920,Z4627⟩,⟨⟨(R u76 Z795 76),Z6856,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u106 Z1758 106),Z3375,(R Z5038 u112 112)⟩,⟨⟨Z1064,(R Z7445 u28 28),Z1064,Z1064⟩,(R u57 Z2095 57),Z3763,(R Z5406 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5413 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1074,Z7547,Z1074,Z1074⟩,(R u121 Z2126 121),Z3803⟩,⟨⟨(R u7 Z317 7),(R (R Z5688 u100 100) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1265 121),(R Z2664 u116 116),(R Z4288 u112 112)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z6731,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,(R u126 Z1546 126),Z2928,(R Z4644 u124 124)⟩,⟨⟨(R u1 Z814 1),Z6866,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1813 u100 100) u107 107),Z3388,Z5044⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5489 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,(R Z7733 u28 28),Z1114,Z1114⟩,(R (R Z2344 u110 110) u125 125),Z3859⟩,⟨⟨(R u7 Z335 7),(R (R Z5799 u107 107) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1336 u122 122),(R (R Z2743 u54 54) u61 61),Z4347⟩,⟨⟨Z644,Z6756,Z644,Z644⟩,(R u127 Z1597 127),(R u57 Z3021 57),Z4683⟩,⟨⟨(R u84 Z894 84),Z6975,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u102 Z1899 102),Z3498,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5564 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),Z2507,(R Z4076 u100 100)⟩,⟨⟨(R u65 Z415 65),(R Z5835 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1421,(R u126 Z2816 126),Z4411⟩,⟨⟨(R Z702 u110 110),Z6787,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1653,(R u127 Z3247 127),Z4944⟩,⟨⟨(R u84 Z947 84),Z7181,(R u84 Z947 84),(R u84 Z947 84)⟩,(R (R u102 Z1974 102) u110 110),Z3568,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5632 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1217,Z2596,(R Z4207 u100 100)⟩,⟨⟨(R u76 Z480 76),(R Z5866 u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,Z1485,Z2864,(R Z4492 u100 100)⟩,⟨⟨(R u71 Z749 71),Z6832,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u65 Z1701 65),Z3325,(R Z4996 u100 100)⟩,⟨⟨Z1023,Z7336,Z1023,Z1023⟩,(R u71 Z2021 71),Z3618,Z5393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5447 u100 100) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z7605,Z1079,Z1079⟩,(R u108 (R u106 Z2177 106) 108),Z3820⟩,⟨⟨(R u71 Z321 71),(R Z5693 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1274 121),(R u52 Z2669 52),Z4298⟩,⟨⟨(R u76 Z593 76),(R Z6738 u28 28),(R u76 Z593 76),(R u76 Z593 76)⟩,Z1556,(R u57 Z2946 57),(R Z4654 u112 112)⟩,⟨⟨(R u65 Z845 65),Z6877,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1819,Z3415,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5494,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1125,(R Z7745 u28 28),Z1125,Z1125⟩,(R u62 (R u46 Z2358 46) 62),Z3864⟩,⟨⟨(R u7 Z339 7),(R (R Z5805 u107 107) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1340 u122 122),(R Z2767 u125 125),Z4359⟩,⟨⟨Z651,Z6764,Z651,Z651⟩,Z1614,(R u127 (R u121 Z3055 121) 127),(R Z4688 u124 124)⟩,⟨⟨(R u84 Z903 84),Z7016,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u102 Z1905 102),Z3521,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5572,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1172 71),(R u121 Z2535 121),Z4099⟩,⟨⟨(R u65 Z430 65),(R (R Z5841 u112 112) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 (R u76 Z1428 76) 84),Z2848,Z4447⟩,⟨⟨(R u7 Z710 7),(R Z6796 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1657,(R u127 Z3257 127),Z4948⟩,⟨⟨(R u84 Z997 84),(R Z7250 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1990 7),Z3574,Z5347⟩⟩,⟨⟨⟨Z284,(R Z5641 u124 124),Z284,Z284⟩,Z1222,(R Z2611 u122 122),Z4232⟩,⟨⟨(R u106 Z484 106),Z6715,(R u106 Z484 106),(R u106 Z484 106)⟩,(R Z1497 u125 125),(R u127 Z2869 127),(R Z4504 u100 100)⟩,⟨⟨Z774,(R Z6841 u28 28),Z774,Z774⟩,Z1712,Z3341,Z5030⟩,⟨⟨Z1046,Z7370,Z1046,Z1046⟩,Z2035,Z3661,(R Z5398 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5473 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7643 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2210 u44 44),Z3829⟩,⟨⟨(R u71 Z326 71),(R Z5699 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1280 121),(R u52 Z2677 52),(R Z4307 u124 124)⟩,⟨⟨Z621,Z6743,Z621,Z621⟩,Z1585,(R u121 Z2956 121),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u65 Z853 65),Z6923,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u52 Z1828 52),Z3427,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5504 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),Z7802,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2412,Z3881⟩,⟨⟨(R u71 Z364 71),(R Z5820 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1363 u28 28),(R u126 Z2800 126),(R Z4375 u100 100)⟩,⟨⟨Z657,Z6774,Z657,Z657⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3201 126),(R Z4703 u124 124)⟩,⟨⟨Z907,Z7061,Z907,Z907⟩,(R u102 Z1951 102),Z3530,Z5298⟩⟩,⟨⟨⟨Z194,(R Z5582 u124 124),Z194,Z194⟩,Z1182,(R u121 Z2544 121),Z4104⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z5850 u112 112) u124 124),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u84 (R u76 Z1437 76) 84),(R u127 Z2853 127),(R Z4463 u124 124)⟩,⟨⟨(R u7 Z723 7),Z6810,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u1 Z1672 1),(R u127 (R Z3261 u125 125) 127),(R Z4964 u124 124)⟩,⟨⟨(R u84 Z1007 84),(R Z7297 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u7 Z1996 7),Z3593,(R Z5358 u100 100)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5675 u100 100) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,(R u84 Z1226 84),(R u52 Z2623 52),(R Z4246 u124 124)⟩,⟨⟨(R Z515 u12 12),Z6720,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u126 Z1533 126),Z2912,(R Z4603 u107 107)⟩,⟨⟨(R Z783 u12 12),Z6848,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u106 (R u102 Z1755 102) 106),Z3357,(R Z5034 u124 124)⟩,⟨⟨Z1056,Z7416,Z1056,Z1056⟩,(R u102 Z2072 102),Z3722,Z5403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5484,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z7668,Z1105,Z1105⟩,Z2332,Z3837⟩,⟨⟨(R u71 Z330 71),(R (R Z5705 u100 100) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2719,(R Z4322 u100 100)⟩,⟨⟨Z632,Z6749,Z632,Z632⟩,Z1591,(R u121 Z2963 121),Z4675⟩,⟨⟨Z864,Z6939,Z864,Z864⟩,(R u52 Z1837 52),Z3446,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5527 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1146 7),(R u46 Z2458 46),Z3963⟩,⟨⟨(R u71 Z370 71),Z5825,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1390,(R u126 Z2809 126),Z4399⟩,⟨⟨Z686,(R Z6783 u28 28),Z686,Z686⟩,Z1641,(R u127 Z3242 127),(R Z4716 u124 124)⟩,⟨⟨Z928,(R Z7130 u28 28),Z928,Z928⟩,(R u102 Z1963 102),Z3550,(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5595 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1210,(R u121 Z2551 121),Z4191⟩,⟨⟨(R u106 Z473 106),Z5857,(R u106 Z473 106),(R u106 Z473 106)⟩,(R (R Z1472 u30 30) u61 61),(R u127 Z2859 127),(R Z4484 u100 100)⟩,⟨⟨(R u71 Z742 71),Z6821,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u65 Z1694 65),(R u126 Z3305 126),(R Z4977 u124 124)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z7313,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u71 Z2013 71),Z3614,(R (R Z5383 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5682 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1235,(R Z2660 u116 116),Z4263⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z6725,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,(R u126 Z1541 126),Z2924,Z4628⟩,⟨⟨(R u76 Z796 76),Z6857,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1767,Z3382,(R Z5039 u112 112)⟩,⟨⟨Z1067,(R Z7446 u28 28),Z1067,Z1067⟩,(R u57 Z2097 57),Z3775,Z5408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5415 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1075,(R Z7589 u28 28),Z1075,Z1075⟩,(R u121 Z2128 121),Z3805⟩,⟨⟨(R u71 Z318 71),(R (R Z5689 u100 100) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u121 Z1268 121),Z2665,Z4291⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z6732,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,Z1547,(R Z2929 u116 116),(R Z4650 u112 112)⟩,⟨⟨(R u1 Z823 1),Z6868,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1814 u100 100),Z3390,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5490 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,(R Z7734 u28 28),Z1119,Z1119⟩,(R (R Z2345 u110 110) u125 125),Z3860⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5800 u107 107) u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1337 u122 122),(R (R Z2744 u54 54) u61 61),Z4348⟩,⟨⟨Z646,Z6757,Z646,Z646⟩,(R u127 Z1598 127),(R u57 Z3022 57),Z4684⟩,⟨⟨Z897,Z6985,Z897,Z897⟩,(R u102 Z1900 102),Z3505,Z5286⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5566 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),(R u57 Z2509 57),Z4092⟩,⟨⟨(R u65 Z418 65),(R Z5838 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u76 Z1423 76),(R u126 (R u102 Z2818 102) 126),(R Z4415 u124 124)⟩,⟨⟨(R Z703 u110 110),Z6788,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1654,(R u127 Z3254 127),(R Z4945 u112 112)⟩,⟨⟨(R u84 Z948 84),Z7195,(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R u102 Z1975 102) u110 110),Z3569,Z5334⟩⟩,⟨⟨⟨Z247,(R (R Z5636 u112 112) u124 124),Z247,Z247⟩,(R u84 Z1219 84),(R (R Z2607 u116 116) u122 122),Z4223⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5869 u124 124),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,Z1487,(R u127 Z2865 127),(R Z4494 u100 100)⟩,⟨⟨(R u71 Z751 71),Z6834,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u65 Z1703 65),Z3326,(R Z4997 u100 100)⟩,⟨⟨Z1032,(R Z7343 u28 28),Z1032,Z1032⟩,(R u71 Z2022 71),Z3619,Z5394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5448 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z7613,Z1082,Z1082⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3823⟩,⟨⟨(R u71 Z322 71),(R Z5694 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1276 121),(R u52 Z2671 52),Z4300⟩,⟨⟨Z599,Z6740,Z599,Z599⟩,Z1574,(R u57 Z2947 57),(R Z4655 u112 112)⟩,⟨⟨(R u65 Z847 65),Z6892,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u52 Z1821 52),Z3422,(R Z5054 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5496,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1126,(R Z7749 u28 28),Z1126,Z1126⟩,(R u62 (R u46 Z2364 46) 62),Z3866⟩,⟨⟨(R u7 Z340 7),(R Z5817 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1341,(R Z2769 u125 125),(R Z4363 u124 124)⟩,⟨⟨Z652,(R Z6769 u28 28),Z652,Z652⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u127 (R u121 Z3057 121) 127),Z4695⟩,⟨⟨(R u84 Z904 84),Z7017,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1911,Z3522,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5574,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),(R u121 Z2538 121),Z4100⟩,⟨⟨(R u65 Z431 65),(R Z5843 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u84 Z1431 84),(R Z2849 u63 63),Z4448⟩,⟨⟨(R u7 Z713 7),Z6798,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1658,(R u127 (R Z3258 u125 125) 127),(R Z4950 u124 124)⟩,⟨⟨(R u84 Z998 84),(R Z7251 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1992 7),Z3579,Z5348⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z5645 u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1223,(R (R Z2612 u116 116) u122 122),Z4235⟩,⟨⟨(R u106 Z485 106),Z6716,(R u106 Z485 106),(R u106 Z485 106)⟩,(R Z1498 u125 125),Z2874,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z778,(R Z6842 u28 28),Z778,Z778⟩,(R u106 (R u102 Z1743 102) 106),Z3351,Z5031⟩,⟨⟨Z1051,Z7377,Z1051,Z1051⟩,Z2047,Z3663,(R Z5399 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5475 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z7645 u28 28),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2295,Z3830⟩,⟨⟨(R u71 Z327 71),(R (R Z5700 u100 100) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1282,(R u52 Z2678 52),Z4315⟩,⟨⟨Z628,Z6745,Z628,Z628⟩,(R u127 Z1586 127),(R u121 Z2957 121),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u65 Z854 65),Z6925,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u52 Z1830 52),Z3428,Z5229⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5506 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1135 7),(R u127 Z2441 127),Z3923⟩,⟨⟨(R u71 Z366 71),(R (R Z5821 u112 112) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1364 u28 28),(R u126 Z2803 126),(R Z4376 u100 100)⟩,⟨⟨Z663,Z6780,Z663,Z663⟩,Z1633,(R u126 Z3203 126),(R Z4704 u124 124)⟩,⟨⟨Z909,(R Z7072 u28 28),Z909,Z909⟩,(R u102 Z1954 102),Z3531,Z5300⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5584 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1197,(R u121 Z2547 121),Z4111⟩,⟨⟨(R u76 Z469 76),Z5853,(R u76 Z469 76),(R u76 Z469 76)⟩,Z1447,Z2854,(R Z4464 u124 124)⟩,⟨⟨(R u71 Z733 71),Z6811,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u1 Z1678 1),(R u127 (R Z3263 u125 125) 127),(R Z4967 u100 100)⟩,⟨⟨(R u84 Z1008 84),Z7298,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2007 71),Z3594,(R Z5359 u100 100)⟩⟩,⟨⟨⟨Z290,(R (R Z5677 u100 100) u107 107),Z290,Z290⟩,(R u84 Z1227 84),Z2632,(R Z4247 u124 124)⟩,⟨⟨(R u76 Z522 76),(R Z6721 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u126 Z1535 126),Z2913,(R Z4624 u112 112)⟩,⟨⟨(R u76 Z785 76),Z6849,(R u76 Z785 76),(R u76 Z785 76)⟩,(R u106 (R u102 Z1756 102) 106),Z3372,(R Z5036 u112 112)⟩,⟨⟨Z1058,Z7427,Z1058,Z1058⟩,(R (R Z2081 u100 100) u112 112),Z3756,Z5404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5485,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,(R Z7690 u28 28),Z1107,Z1107⟩,Z2334,Z3840⟩,⟨⟨(R u71 Z331 71),(R (R Z5794 u107 107) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1312 u28 28) u58 58),Z2735,(R Z4335 u107 107)⟩,⟨⟨Z635,Z6751,Z635,Z635⟩,(R u127 Z1592 127),(R (R (R u121 Z2964 121) u122 122) u125 125),Z4676⟩,⟨⟨Z882,Z6964,Z882,Z882⟩,Z1871,Z3469,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5529 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),Z2463,Z4059⟩,⟨⟨(R u1 Z389 1),(R Z5826 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1391,(R u126 (R u102 Z2812 102) 126),Z4400⟩,⟨⟨Z690,Z6784,Z690,Z690⟩,Z1643,(R u127 Z3243 127),(R Z4723 u124 124)⟩,⟨⟨Z932,Z7145,Z932,Z932⟩,(R u102 Z1969 102),Z3563,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5596 u100 100) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1212,Z2556,Z4195⟩,⟨⟨(R u106 Z476 106),(R Z5858 u124 124),(R u106 Z476 106),(R u106 Z476 106)⟩,(R Z1473 u61 61),(R u127 Z2860 127),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u71 Z745 71),Z6824,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u65 Z1695 65),Z3317,Z4985⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z7325,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u71 Z2016 71),Z3615,(R Z5386 u107 107)⟩⟩,⟨⟨⟨Z294,(R Z5684 u100 100),Z294,Z294⟩,(R u57 Z1239 57),(R Z2661 u116 116),(R Z4266 u100 100)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z6726,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,(R u126 Z1542 126),(R Z2925 u116 116),Z4631⟩,⟨⟨Z798,Z6858,Z798,Z798⟩,Z1770,Z3384,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨Z1070,Z7454,Z1070,Z1070⟩,(R u121 (R u106 Z2115 106) 121),Z3778,Z5409⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5424 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R Z7590 u28 28),Z1076,Z1076⟩,(R u108 (R u106 Z2164 106) 108),Z3806⟩,⟨⟨(R u71 Z319 71),(R (R Z5690 u100 100) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1270 121),(R u52 Z2667 52),Z4292⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z6733,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,Z1553,(R Z2930 u116 116),(R Z4651 u112 112)⟩,⟨⟨(R u65 Z840 65),Z6869,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1816 u100 100) u107 107),Z3412,Z5047⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5491 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,(R Z7735 u28 28),Z1123,Z1123⟩,(R (R Z2346 u110 110) u125 125),Z3861⟩,⟨⟨(R u7 Z337 7),(R Z5802 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1338 u122 122),Z2761,Z4351⟩,⟨⟨Z647,Z6758,Z647,Z647⟩,Z1600,(R u57 Z3032 57),(R Z4686 u124 124)⟩,⟨⟨(R u84 Z901 84),(R Z6994 u28 28),(R u84 Z901 84),(R u84 Z901 84)⟩,(R u102 Z1902 102),Z3517,Z5289⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5567 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1169 71),(R u57 Z2512 57),(R Z4094 u112 112)⟩,⟨⟨(R u65 Z422 65),(R Z5839 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u84 Z1425 84),Z2825,(R Z4422 u100 100)⟩,⟨⟨(R Z704 u110 110),Z6790,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1655,(R u127 Z3255 127),Z4946⟩,⟨⟨(R u84 Z952 84),Z7220,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R u102 Z1976 102) u110 110),Z3570,Z5335⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5638,(R Z269 u38 38),(R Z269 u38 38)⟩,(R u84 Z1220 84),(R (R Z2608 u116 116) u122 122),(R Z4227 u112 112)⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z6713,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,(R Z1495 u125 125),(R u127 Z2866 127),(R Z4496 u100 100)⟩,⟨⟨Z758,(R Z6839 u28 28),Z758,Z758⟩,(R u65 Z1704 65),Z3335,(R Z4999 u100 100)⟩,⟨⟨Z1038,(R Z7353 u28 28),Z1038,Z1038⟩,(R u71 Z2023 71),Z3620,(R Z5395 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5451 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7636,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2204,Z3824⟩,⟨⟨(R u71 Z324 71),(R Z5695 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1277 121),(R u52 Z2672 52),Z4303⟩,⟨⟨Z609,Z6741,Z609,Z609⟩,Z1580,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4662 u112 112)⟩,⟨⟨(R u65 Z849 65),Z6910,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u52 Z1824 52),Z3424,(R Z5201 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5497 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,Z7777,Z1127,Z1127⟩,Z2401,Z3868⟩,⟨⟨(R u7 Z342 7),(R Z5818 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1355,(R Z2770 u125 125),Z4371⟩,⟨⟨Z653,Z6771,Z653,Z653⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3059 121),Z4699⟩,⟨⟨(R u84 Z905 84),Z7021,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1914,Z3524,(R Z5295 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5575 u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u71 Z1175 71),(R u121 Z2541 121),Z4102⟩,⟨⟨Z436,(R (R Z5845 u112 112) u124 124),Z436,Z436⟩,(R u76 Z1432 76),(R Z2850 u63 63),Z4450⟩,⟨⟨(R u7 Z716 7),Z6801,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u1 Z1663 1),(R u127 (R Z3259 u125 125) 127),Z4960⟩,⟨⟨(R u84 Z1001 84),Z7265,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1993 7),Z3589,(R (R Z5356 u100 100) u112 112)⟩⟩,⟨⟨⟨Z287,(R Z5648 u124 124),Z287,Z287⟩,Z1224,Z2613,Z4239⟩,⟨⟨(R u106 Z486 106),Z6718,(R u106 Z486 106),(R u106 Z486 106)⟩,(R Z1499 u125 125),Z2878,(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R Z779 u12 12),(R Z6843 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u102 Z1744 102),Z3352,Z5032⟩,⟨⟨Z1053,Z7378,Z1053,Z1053⟩,Z2048,Z3668,(R Z5400 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5477 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z7646 u28 28),Z1103,Z1103⟩,(R u46 Z2304 46),Z3833⟩,⟨⟨(R u71 Z328 71),(R Z5702 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1288,(R u52 Z2680 52),Z4318⟩,⟨⟨Z629,Z6747,Z629,Z629⟩,(R u127 Z1588 127),(R u121 Z2961 121),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨(R u65 Z856 65),(R Z6936 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1831,Z3441,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5525 u100 100) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1137 7),(R u127 Z2443 127),(R Z3947 u112 112)⟩,⟨⟨(R u71 Z368 71),Z5823,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1388,(R u126 (R u102 Z2806 102) 126),Z4392⟩,⟨⟨Z681,Z6781,Z681,Z681⟩,Z1634,(R u126 Z3208 126),Z4711⟩,⟨⟨Z915,Z7073,Z915,Z915⟩,(R u102 Z1957 102),Z3534,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5592 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1205 u20 20),(R u121 Z2548 121),(R Z4115 u124 124)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z5854,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,(R (R Z1469 u30 30) u61 61),Z2855,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z739 71),Z6813,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u65 Z1689 65),(R u127 (R u126 Z3292 126) 127),Z4971⟩,⟨⟨(R u84 Z1017 84),Z7300,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2010 71),Z3611,(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5680 u100 100) u112 112),(R u102 Z291 102),(R u102 Z291 102)⟩,Z1228,Z2652,Z4255⟩,⟨⟨(R u76 Z525 76),Z6723,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u126 Z1536 126),Z2914,Z4626⟩,⟨⟨Z787,Z6851,Z787,Z787⟩,(R u102 Z1757 102),Z3373,(R Z5037 u112 112)⟩,⟨⟨Z1060,Z7437,Z1060,Z1060⟩,Z2083,Z3762,Z5405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5486 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z7698,Z1108,Z1108⟩,Z2336,Z3854⟩,⟨⟨(R u71 Z332 71),(R (R Z5796 u107 107) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2740 u54 54) u61 61),Z4340⟩,⟨⟨Z638,Z6752,Z638,Z638⟩,(R u127 Z1594 127),Z3018,Z4679⟩,⟨⟨(R u84 Z891 84),Z6965,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1893 u38 38),Z3470,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5530 u100 100) u124 124),Z88,Z88⟩,(R u71 Z1158 71),(R u46 Z2469 46),Z4067⟩,⟨⟨(R u1 Z392 1),(R Z5830 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1392,(R u126 Z2813 126),Z4403⟩,⟨⟨(R Z700 u110 110),Z6785,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1646,(R u127 Z3244 127),(R Z4935 u124 124)⟩,⟨⟨(R Z938 u20 20),Z7152,(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R u102 Z1971 102) u110 110),Z3564,(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5626,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u84 Z1213 84),Z2560,Z4203⟩,⟨⟨(R u76 Z478 76),(R Z5860 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1476,(R u127 Z2862 127),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z6829 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u65 Z1698 65),Z3319,(R Z4989 u124 124)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z7333 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u71 Z2018 71),Z3616,(R Z5390 u112 112)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5685 u100 100) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 Z1242 57),(R Z2662 u116 116),(R Z4267 u100 100)⟩,⟨⟨(R u76 Z583 76),Z6728,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u126 Z1544 126),(R Z2926 u116 116),(R Z4642 u124 124)⟩,⟨⟨(R u76 Z801 76),Z6863,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1773,Z3385,Z5042⟩,⟨⟨Z1072,Z7461,Z1072,Z1072⟩,(R u121 (R u106 Z2117 106) 121),Z3780,(R Z5410 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16824 ok16824)
