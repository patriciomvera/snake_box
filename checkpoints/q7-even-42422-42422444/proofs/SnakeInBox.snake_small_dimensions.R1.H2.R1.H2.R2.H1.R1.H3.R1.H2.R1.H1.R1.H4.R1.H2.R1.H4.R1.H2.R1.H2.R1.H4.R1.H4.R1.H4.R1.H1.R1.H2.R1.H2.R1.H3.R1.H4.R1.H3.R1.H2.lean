import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s34360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211609) (lf 8781541999571487998020) (lf 90117)) (node (lf 29140078370853) (lf 1080992560946429963) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 1008906378532159542) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 7305703363693911605260) (lf 16040911075) (lf 16040911075))) (node (node (lf 1138699) (lf 92361661317131) (lf 1138699) (lf 1138699)) (node (lf 11879653543) (lf 128649974579228) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 1008926169741606984) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192090855) (lf 7231844335302459260950) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 1116987274916986924) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 8264979106917989695528) (lf 16040452267) (lf 16040452267)) (node (lf 14564352197) (lf 8855473108646722584676) (lf 14564352197) (lf 14564352197)) (node (lf 206716307161176) (lf 972862188216320026) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 32437673631771) (lf 117656804573256) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653868811560468630) (lf 918833285130944564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 630813) (lf 7453340364479616499720) (lf 630813) (lf 630813)) (node (lf 3244321) (lf 7674728331454972461094) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 918826688060915740) (lf 125906229469349) (lf 125906229469349)) (node (lf 56629748359235) (lf 9150548930943806783542) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 8781559983183671934988) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835717) (lf 125353654517788) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 1080983764853276700) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 8412697194487219961932) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 7305703369191469744150) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403111059) (lf 1008905281637974068) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 8265123222106065813544) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 6493884492663606050824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 7305793446681575456800) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 1117004865827602443) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 8855355988668131672116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 936823495592640520) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 7969849217236121141290) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 918833285130780700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 8855464076158700388406) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549839528) (lf 7305631310497920057364) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 81605370723245044590002182) (lf 810740301231980584) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1117024657037197340) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 9150566962934502342742) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 7453376400973216923670) (lf 811059) (lf 811059))) (node (node (lf 12147925125) (lf 100064618414134) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 9150395803058917769260) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 7305604282303086018568) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 8781587015776552484896) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 1035947770391609434) (lf 6375858207) (lf 6375858207)) (node (lf 8523341883) (lf 9371927873127721943092) (lf 8523341883) (lf 8523341883)) (node (lf 123709555343520) (lf 8781316788803793485836) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473723) (lf 7674737344151785357360) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 1026920777309929500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 8265123232001670463546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 7969849205141493235732) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187857) (lf 1080956278606266408) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8633886966795087544360) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118928) (lf 9150593986731289870426) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800631) (lf 7305631313796454940698) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659209) (lf 1116992772206690358) (lf 10134659209) (lf 10134659209)) (node (lf 4228309031) (lf 9371972904725949218860) (lf 4228309031) (lf 4228309031)) (node (lf 16711950553) (lf 7305658325498614562824) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 909817290991157284) (lf 3211543) (lf 3211543))) (node (node (lf 123156108132496) (lf 1144037459110920203) (lf 123156108132496) (lf 123156108132496)) (node (lf 4228259873) (lf 9150639001836842729524) (lf 4228259873) (lf 4228259873)) (node (lf 195719848542276) (lf 7010483400919983849484) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342663) (lf 7453376422963449479230) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 8781560015069509140550) (lf 155659)) (node (lf 88253503491431971867082756) (lf 1117024658043895920) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 55530236715075) (lf 1116992771199664182) (lf 55530236715075) (lf 55530236715075)) (node (lf 16040911047) (lf 8781442889593360089100) (lf 16040911047) (lf 16040911047))) (node (node (lf 614411) (lf 100059182235659) (lf 614411) (lf 614411)) (node (lf 11342749833) (lf 1035940071326973980) (lf 11342749833) (lf 11342749833)) (node (lf 112713566560397) (lf 1026943867054456904) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 720658410059857942) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027202705) (lf 837768490630152203) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 981877083783888936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761350267028) (lf 9150639028225121796196) (lf 118761350267028) (lf 118761350267028)) (node (lf 69826975227999) (lf 7453250305681208459296) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 85231410240267290920763402) (lf 125353386082376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 450601) (lf 1026919677798449204) (lf 450601) (lf 450601)) (node (lf 69825498701915) (lf 7305793433487435923464) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 891803991993270310) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 125906229436549) (lf 1053934678895296540) (lf 125906229436549) (lf 125906229436549)) (node (lf 56630687948871) (lf 8486484158687564480566) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081639) (lf 7453160227091591118868) (lf 16712081639) (lf 16712081639))) (node (node (lf 918828891648401546) (lf 128652189450268) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 129204361715875) (lf 1035951066443415580) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731143) (lf 9150566957436944203852) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 792716004097916950) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 1035926879402246196) (lf 14161240211) (lf 14161240211)) (node (lf 1080961229026328744) (lf 9371927866530652176424) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804250415303) (lf 5903624711100845686792) (lf 135804250415303) (lf 135804250415303)) (node (lf 3252619) (lf 882793494203629600) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1008923973604081750) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325083) (lf 8412679166894570913844) (lf 12819325083) (lf 12819325083)) (node (lf 53332690018385) (lf 5903624713299868942348) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506477) (lf 7674755355251759988778) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707747) (lf 1026919677798285340) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535120453641) (lf 9150620988537844842550) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 7453223277486374420500) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 837761898996252712) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 774711499716657192) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553310987325458780586000) (lf 9150593984532266614870) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023603) (lf 7674755344256643710998) (lf 2023603) (lf 2023603))) (node (node (lf 10256777044238822162438) (lf 963870385144250422) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 7896026213243641315372) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248956297302) (lf 7231844327605877866504) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3162383) (lf 7453250307880231714852) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 1144034160575987723) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309487) (lf 8855446060660679245876) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181492323) (lf 7453160222693544607756) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7674755358550294872112) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 1144014369366392860) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206375243971) (lf 8855446063959214129210) (lf 129206375243971) (lf 129206375243971)) (node (lf 69826572574827) (lf 7674737328758622568468) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435957261) (lf 1116985075893731368) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 6863008542915004121128) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 8634103170363527299168) (lf 1728595) (lf 1728595)) (node (lf 17114800375) (lf 7453232287984164061210) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563860617) (lf 1144014370239397942) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841255) (lf 7527091336166825705524) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 8781397851398063046664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 7453250308979743342630) (lf 3326231) (lf 3326231))) (node (node (lf 2886000675) (lf 1117018060974129252) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 9372062981116543303732) (lf 4765294659) (lf 4765294659)) (node (lf 195719848296484) (lf 7674566187574735667212) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162443) (lf 8781541996272953114686) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 972886377472131142) (lf 548883)) (node (lf 99517145063587) (lf 1144050653854679160) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311491) (lf 9150503894947532996662) (lf 125907840311491) (lf 125907840311491)) (node (lf 15503777959) (lf 7453376395475658784780) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 112159514787868) (lf 1663115) (lf 1663115)) (node (lf 32438747504683) (lf 1008923970718318620) (lf 32438747504683) (lf 32438747504683)) (node (lf 114362968260748) (lf 1080990361923141704) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411994831) (lf 7453232285785140805654) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 98965375221812) (lf 1812111379) (lf 1812111379)) (node (lf 7583703085) (lf 1116985074618269736) (lf 7583703085) (lf 7583703085)) (node (lf 52232775721031) (lf 9372063007504822370404) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884563509310) (lf 7453277327278972731424) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 120407194820755) (lf 128652189450312) (lf 120407194820755) (lf 120407194820755)) (node (lf 991285) (lf 1116991671688036404) (lf 991285) (lf 991285)) (node (lf 52232909938767) (lf 7453376393276635529224) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227943) (lf 8781559997477323096102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 819749693805658140) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 9371927874227233570870) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175112361) (lf 7231817312605183361044) (lf 16175112361) (lf 16175112361))) (node (node (lf 385041) (lf 136348502523932) (lf 385041) (lf 385041)) (node (lf 8633859947400709554314) (lf 1144037459110920220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 9150611993433217990732) (lf 16040730831) (lf 16040730831)) (node (lf 202317723467824) (lf 7453340372176197894166) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1243008891726479364) (lf 1080962874132037643) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1080961228892078224) (lf 9150593959243499175976) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1108004270019068102) (lf 6493929528659879837704) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3482023) (lf 891800693458386976) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 1117010363385823243) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 9150548929844295155764) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 6493920523659648335884) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 7305766433879904206896) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 1116991671687872540) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933166948361) (lf 9150666024534118629430) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164155175485482) (lf 7453250299084138692628) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695883) (lf 1008898684568207400) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 6715425583125804515368) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595533) (lf 9150639020528540401750) (lf 132505178595533) (lf 132505178595533)) (node (lf 135255098540210) (lf 936831192174034966) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14429642899) (lf 1008906378532012043) (lf 14429642899) (lf 14429642899)) (node (lf 3557187621) (lf 9371765739143089799212) (lf 3557187621) (lf 3557187621)) (node (lf 16711885015) (lf 7969714090555602108424) (lf 16711885015) (lf 16711885015)) (node (lf 3293455) (lf 7453340379872779288612) (lf 3293455) (lf 3293455))) (node (node (lf 855771900802187414) (lf 1035951066443415563) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 860289795624386718) (lf 8855464075059188760628) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 7010456379322219577356) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 7969930285327948841008) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288670245) (lf 1080966172666970140) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 9371972912422530613306) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324327) (lf 8781559987581718446100) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 810742500255236140) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 8043600163634562908200) (lf 7449468967) (lf 7449468967)) (node (lf 1794259) (lf 9150621011627589025888) (lf 1794259) (lf 1794259)) (node (lf 17114783975) (lf 7969849208440028119066) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942537) (lf 1053944576715079738) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322663) (lf 8412535051706494795828) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698496154) (lf 7231916385199915925512) (lf 14698496154) (lf 14698496154)) (node (lf 3277083) (lf 8781442903887011250214) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 1053968763756265483) (lf 15235063971) (lf 15235063971)) (node (lf 6644359235) (lf 8264979114614571089974) (lf 6644359235) (lf 6644359235)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 8781560010671462629438) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 972888576495386698) (lf 1138821)) (node (lf 99517413531813) (lf 810740295393411100) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311429) (lf 8412679167994082541622) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 8781541968785162420236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 119856096296988) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 1117010363385823260) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 1117024657037197384) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 7453250300183650320406) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10134659219) (lf 963869285632622644) (lf 10134659219) (lf 10134659219)) (node (lf 97318524526761) (lf 8486466136592473571368) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232641470487) (lf 5682227753418909384712) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114775742) (lf 7453340377673756033056) (lf 17114775742) (lf 17114775742))) (node (node (lf 981871590588432522) (lf 139647037456456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576115755) (lf 8265060178308352278580) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364418639) (lf 7674755336560062316552) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162411) (lf 7305703380186586021930) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 56628003282983) (lf 1080958476085461020) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035941177349128326) (lf 8855446061760190873654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664420122792) (lf 6125039689778361270292) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 385031) (lf 139647305891868) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 1053968763756265500) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 9372062994310682837068) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 7305793441184017317910) (lf 16174948529) (lf 16174948529))) (node (node (lf 12147925139) (lf 1144013270459334708) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 9150666016837537234984) (lf 3959873587) (lf 3959873587)) (node (lf 1108004270018969750) (lf 7969669054559328321544) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227913) (lf 909815091967901728) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 1008926169741606923) (lf 4228112411) (lf 4228112411)) (node (lf 1482925) (lf 8486484157588052852788) (lf 1482925) (lf 1482925)) (node (lf 123709555343520) (lf 7453151215494289850380) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473717) (lf 7453367408067613327408) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3506547) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 918834384642424860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829979623499) (lf 1144016568389795898) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 7453277320681902964756) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 1035920282600914984) (lf 1433759) (lf 1433759)) (node (lf 11879686285) (lf 8043591156435308150824) (lf 11879686285) (lf 11879686285)) (node (lf 132505178579089) (lf 8412724223781565628506) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147479) (lf 6125039693076896153626) (lf 8121147479) (lf 8121147479))) (node (node (lf 100615985488019) (lf 1035927976698888203) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148056213) (lf 8855401020266358947884) (lf 12148056213) (lf 12148056213)) (node (lf 16711885015) (lf 7969732104954111623176) (lf 16711885015) (lf 16711885015)) (node (lf 3195157) (lf 7969885242734605287460) (lf 3195157) (lf 3195157))) (node (node (lf 6509830173) (lf 1117015861950873696) (lf 6509830173) (lf 6509830173)) (node (lf 1144019320927797406) (lf 8855473082258443518004) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772442819) (lf 7969687071156861091852) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 7305793463174249873470) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205152083120300038) (lf 3473791) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318121824421) (lf 117653516124188) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634058124478159274122) (lf 9372062984415078187066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 7453178242589612261398) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 1035922481355735084) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 8633895973994342301736) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 9150666047623862812768) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 891797394923503642) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757323341960) (lf 1116994971498381370) (lf 118757323341960) (lf 118757323341960)) (node (lf 1107989974220161190) (lf 9150404814656219037748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 745549) (lf 7969786148149640167432) (lf 745549) (lf 745549)) (node (lf 3490077) (lf 855775194974240806) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 1117019159478976523) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 8855274924974350483510) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219142) (lf 7453250294686092181516) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342673) (lf 8781623061066245931070) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 7969930296323065118788) (lf 155653)) (node (lf 55528357437477) (lf 1080992562758418538) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 1026920777310076982) (lf 15235375299) (lf 15235375299)) (node (lf 15504007367) (lf 7453277316283856453644) (lf 15504007367) (lf 15504007367))) (node (node (lf 106507) (lf 92368305192988) (lf 106507) (lf 106507)) (node (lf 11342766217) (lf 136347495497756) (lf 11342766217) (lf 11342766217)) (node (lf 44535388872717) (lf 1035947767908483144) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 7305631311597431685142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14026940553) (lf 1144008872412823596) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 9150422822457658785832) (lf 12819226791) (lf 12819226791)) (node (lf 14564237461) (lf 9150621013826612281444) (lf 14564237461) (lf 14564237461)) (node (lf 16712130777) (lf 7453223284083444187168) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738724379) (lf 119856096297032) (lf 50031738724379) (lf 50031738724379)) (node (lf 450613) (lf 963869282075738164) (lf 450613) (lf 450613)) (node (lf 1567305452923486236) (lf 7674701293364533772296) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3277089) (lf 7453376409769309945894) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 125905424130181) (lf 981877083783626780) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630151028807) (lf 9371909859828724056118) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175128805) (lf 972854491634925580) (lf 16175128805) (lf 16175128805))) (node (node (lf 774698310208405636) (lf 126450682527755) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129204227498147) (lf 1117012562409111580) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989323) (lf 8486484170782192386124) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762365821102) (lf 7453277321781414592534) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013723795) (lf 1008905281906409524) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8486484150990983086120) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215052822) (lf 7453115184498247565320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195139) (lf 7453367399271520305184) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 1117004867103031372) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814563866) (lf 9150503893848021368884) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658223678075989245982) (lf 972852292611670024) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375405) (lf 8781505956480817807402) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 963869282075574300) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964805) (lf 9150611981338590085174) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 7453205263087864905748) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 819747500218302504) (lf 1187979) (lf 1187979)) (node (lf 1351106279510458404) (lf 1144050653250650140) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192781) (lf 8412724221582542372950) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 7674737329858134196246) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1237015) (lf 100064886849590) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 9371756731943835041836) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 7453178234893030866952) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 972865486751203360) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614550798358) (lf 1117012563415990362) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 8412724202890844700724) (lf 8523341879) (lf 8523341879)) (node (lf 1859683) (lf 5682272791614206427148) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 7969885249331675054128) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 1053942375476805660) (lf 1384489) (lf 1384489)) (node (lf 113813212455107) (lf 9150566947541339553850) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071985919098699946) (lf 7305793440084505690132) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1140957193) (lf 1080956277062172683) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8855247895680004816936) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609906966672) (lf 9371954915616207143002) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798679) (lf 7453205266386399789082) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563860629) (lf 1116992772475125814) (lf 14563860629) (lf 14563860629)) (node (lf 4228309015) (lf 9150666019036560490540) (lf 4228309015) (lf 4228309015)) (node (lf 1794139) (lf 7453232278088559411208) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 8781559996377811468324) (lf 3227927) (lf 3227927))) (node (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 401441) (lf 9371999930721760002100) (lf 401441) (lf 401441)) (node (lf 195719848542244) (lf 7231844329804901122060) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424585) (lf 7674737351848366751806) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286731) (lf 3178845) (lf 7969930297422576746566) (lf 286731)) (node (lf 88255274378863047984037892) (lf 1117024657037197323) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 1144014369366540342) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 7453340366678639755276) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155211) (lf 100064886702108) (lf 1155211) (lf 1155211)) (node (lf 11879653513) (lf 1053954470104891420) (lf 11879653513) (lf 11879653513)) (node (lf 114912724033677) (lf 1117015860944044104) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735759) (lf 7453223278585886048278) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252833928) (lf 98960878764039) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 1008898681950765096) (lf 1450033) (lf 1450033)) (node (lf 14094467220) (lf 9371999957110039068772) (lf 14094467220) (lf 14094467220)) (node (lf 69826438225983) (lf 8781415878990712094752) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85232590831888008332066826) (lf 126452897726536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 991287) (lf 1035926877187407924) (lf 991287) (lf 991287)) (node (lf 53332690001999) (lf 7453367386077380771848) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309861) (lf 7674755353052736733222) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1080956277062172700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 8634058111277509328950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175128745) (lf 6125012668180596998164) (lf 16175128745) (lf 16175128745))) (node (node (lf 918828891447050372) (lf 131948911755275) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 129205167055019) (lf 1053965465221333020) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449862223) (lf 8412724216084984234060) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 8781442895090918227990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 1035926877187244043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855234388183685070992) (lf 8412724196293774934056) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441649815) (lf 7453151213295266594824) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 7453376406470775062560) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 1035945568885194763) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12550824091) (lf 8486466143189543338036) (lf 12550824091) (lf 12550824091)) (node (lf 53332690018337) (lf 6051198665889813790732) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522861) (lf 909820589526040618) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774371) (lf 1035926877187244060) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933166964745) (lf 9371981917422762115126) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098538) (lf 7453232284685629177876) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 92368037019688) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 7895981175048344272936) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 8855464093750886432854) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1859795) (lf 7969903249436533407766) (lf 1859795) (lf 1859795))) (node (node (lf 10256777044239291965446) (lf 981884780365135883) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 8264961094718503436332) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486510664) (lf 7305631303900850290696) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3211535) (lf 7969759141945038684196) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 1026943869403299936) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866551) (lf 9150593965840568942644) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504023779) (lf 8781325796003048243212) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 7969903263730184568880) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 981886979388424220) (lf 3288670247) (lf 3288670247)) (node (lf 129207314784459) (lf 9150593969139103825978) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574823) (lf 8781541973183208931348) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 1144006673389568040) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 819747495990444072) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 8855464099248444571744) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 7453250302382673575962) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747849) (lf 102263910105146) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 7896026217641687826484) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287405265141786) (lf 6494019600652427411464) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162395) (lf 7010555472807673069606) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 1117018059967332363) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 837769591081353270) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 7969714092754625363980) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7674755366246876266558) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 8781623065464292442182) (lf 548899)) (node (lf 125905424130211) (lf 1144050653250650123) (lf 125905424130211) (lf 125905424130211)) (node (lf 15369543875) (lf 9371864823832450269238) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526599) (lf 7674737324360576057356) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 117653515763723) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 1026938369496236060) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 1144040757645852744) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411994799) (lf 7969741119849947774998) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 918833285130780683) (lf 1812127763) (lf 1812127763)) (node (lf 7583703081) (lf 1144006672785145896) (lf 7583703081) (lf 7583703081)) (node (lf 52232775720983) (lf 9150639029324633423974) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388927) (lf 7969786161343779700768) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073901723) (lf 131950455947336) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120606761) (lf 1144013269854912564) (lf 8120606761) (lf 8120606761)) (node (lf 69825364451415) (lf 7674737322161552801800) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260711) (lf 936839988267057190) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1026915279751708700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768159698950) (lf 8412724203990356328502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16711983273) (lf 7305604288900155785236) (lf 16711983273) (lf 16711983273))) (node (node (lf 647185) (lf 136347495137291) (lf 647185) (lf 647185)) (node (lf 8633913991695816810634) (lf 1035953265466703900) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 9150621000632472748108) (lf 13893198023) (lf 13893198023)) (node (lf 16175194321) (lf 7969849206241004863510) (lf 16175194321) (lf 16175194321))) (node (node (lf 1243022085866012676) (lf 1116991672695062580) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1466419) (lf 9150611973642008690728) (lf 1466419) (lf 1466419)) (node (lf 972895731106496662) (lf 7010438362724686807048) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3383707) (lf 8781541979780278698016) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 1117010364661170262) (lf 4228128799) (lf 4228128799)) (node (lf 855786745484361882) (lf 9371909858729212428340) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738332016672) (lf 7010429357724455305228) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375413) (lf 7453340386469849055280) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 1144013269854748700) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933703852041) (lf 9372026953419035902006) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962059) (lf 8781415872393642328084) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302663) (lf 1008898681950502923) (lf 1302663) (lf 1302663)) (node (lf 11611234445) (lf 810740296735686696) (lf 11611234445) (lf 11611234445)) (node (lf 132506252353743) (lf 9371999949413457674326) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023543) (lf 8781587010278994346006) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 1008906381418037302) (lf 12282224791) (lf 12282224791)) (node (lf 3557072917) (lf 9371783753541599313964) (lf 3557072917) (lf 3557072917)) (node (lf 1777879) (lf 6272631650169745866760) (lf 1777879) (lf 1777879)) (node (lf 3326223) (lf 7969849213937586257956) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 1053965465221333003) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 9150611980239078457396) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772475619) (lf 7231817308207136849932) (lf 15772475619) (lf 15772475619)) (node (lf 3178821) (lf 8781587024572645507120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786647049) (lf 1116994970222805020) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 9150620990736868098106) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 972858889681436692) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5436088337) (lf 819749693805658123) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 8264961092519480180776) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 9371981940512506298464) (lf 1728707) (lf 1728707)) (node (lf 17114783959) (lf 7453367395972985421850) (lf 17114783959) (lf 17114783959))) (node (node (lf 87970997764232) (lf 1080966172666970123) (lf 87970997764232) (lf 87970997764232)) (node (lf 135802505322647) (lf 8486322028001467220020) (lf 135802505322647) (lf 135802505322647)) (node (lf 120410617757850) (lf 7305703361494888349704) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293467) (lf 7305766428382346068006) (lf 3293467) (lf 3293467))) (node (node (lf 11476983971) (lf 1080990363466727526) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 8412553067204515938358) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 7453232280287582666764) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 7969930293024530235454) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 972891875030270032) (lf 1204357)) (node (lf 95119098552453) (lf 819747494782369820) (lf 95119098552453) (lf 95119098552453)) (node (lf 15369543813) (lf 8486466144289054965814) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941351) (lf 7674755338759085572108) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 123151744991243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532266470469812234) (lf 1026940568519524380) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465223) (lf 1144046255204073544) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 8781415873493153955862) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 981883683873701940) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 8855401018067335692328) (lf 132503030849709) (lf 132503030849709)) (node (lf 65427317907527) (lf 5903588682303826657288) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114710206) (lf 7674701306558673305632) (lf 17114710206) (lf 17114710206))) (node (node (lf 981886983952621706) (lf 981896878281670732) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638576050203) (lf 8412634130898297126964) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364418591) (lf 909801897828368392) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195179) (lf 7453277332776530870314) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3260783) (lf 4630585349) (lf 4630585349)) (node (lf 56628540153895) (lf 1116987273641295900) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575395639430) (lf 9150593966940080570422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131956832239784) (lf 6272613642368306118676) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 385055) (lf 774711497837576203) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 1117019159478976540) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 8265123247394833252438) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124760752) (lf 7453367393773962166294) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12147925125) (lf 1144013269854748683) (lf 12147925125) (lf 12147925125)) (node (lf 12282405043) (lf 9372062974519473537064) (lf 12282405043) (lf 12282405043)) (node (lf 1108003719927611542) (lf 675614717204676616) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 8781559994178788212768) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 1008926172627337306) (lf 6375596059) (lf 6375596059)) (node (lf 12483723436) (lf 8634058110177997701172) (lf 12483723436) (lf 12483723436)) (node (lf 15101264032) (lf 7674512144379207122956) (lf 15101264032) (lf 15101264032)) (node (lf 3359035) (lf 7674728336952530599984) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7231862348606289805445) (lf 3539315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 963870381587218460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99739700883462732043010058) (lf 9150503897146556252218) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139978) (lf 7674638249566820237332) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695903) (lf 1053934680841994280) (lf 1695903) (lf 1695903)) (node (lf 11611185293) (lf 8264952085320225423400) (lf 11611185293) (lf 11611185293)) (node (lf 132506252353681) (lf 8486511200076538052698) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147447) (lf 6272613645666841002010) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 1080963975187660854) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517749035156) (lf 8412724198492798189612) (lf 99517749035156) (lf 99517749035156)) (node (lf 16711950553) (lf 6272640657369000624136) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 891802892481642532) (lf 3227925) (lf 3227925))) (node (node (lf 10625756950164884652048) (lf 1117015860944044043) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9371806279240076607646) (lf 9150620987438333214772) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772442787) (lf 6125039685380314759180) (lf 15772442787) (lf 15772442787)) (node (lf 3227975) (lf 7453367415764194721854) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (node (lf 92919941079177) (lf 119852807815196) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 981896874993221704) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332567638062) (lf 7969687076654419230742) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11879456909) (lf 1035922479140667403) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 8855256902879259574312) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 9372026976508780085344) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 7674755346455666966554) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757994446984) (lf 1144016568994218042) (lf 118757994446984) (lf 118757994446984)) (node (lf 1107989974220161174) (lf 9371765743541136310324) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 745501) (lf 8781442887394336833544) (lf 745501) (lf 745501)) (node (lf 3522847) (lf 8781505954281794551846) (lf 3522847) (lf 3522847))) (node (node (lf 15235113123) (lf 1117019160754192486) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 9150422830154240180278) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219110) (lf 7969759128750899150860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 1071961172301561918) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 7969903275824812474438) (lf 286725)) (node (lf 55528894308389) (lf 1117021358502264843) (lf 55528894308389) (lf 55528894308389)) (node (lf 8338874188302428700867) (lf 1035927976699035702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007335) (lf 7674638245168773726220) (lf 15504007335) (lf 15504007335))) (node (node (lf 221195) (lf 98965106622492) (lf 221195) (lf 221195)) (node (lf 97318121808009) (lf 963882476215304220) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 1053962166686400584) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090831) (lf 7453205264187376533526) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11879587985) (lf 819754097288069172) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 9371783751342576058408) (lf 16040452263) (lf 16040452263)) (node (lf 14497235140) (lf 9371981942711529554020) (lf 14497235140) (lf 14497235140)) (node (lf 16712122584) (lf 7453232291282698944544) (lf 16712122584) (lf 16712122584))) (node (node (lf 32437673615379) (lf 123154362794056) (lf 32437673615379) (lf 32437673615379)) (node (lf 3691421737) (lf 981883680853655604) (lf 3691421737) (lf 3691421737)) (node (lf 53332690034775) (lf 7969849198544423469064) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 7674737338654227218470) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 1008898681950502940) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 8265123229802647207990) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999717) (lf 5682272796012252938260) (lf 16711999717) (lf 16711999717))) (node (node (lf 918813498284261508) (lf 126453166161948) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129205167038635) (lf 1144034160575987740) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 8634058123372137234508) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762097385646) (lf 7674638250666331865110) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161207443) (lf 1026919677798285323) (lf 14161207443) (lf 14161207443)) (node (lf 132503030800529) (lf 8855419032465845207080) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748167) (lf 7969624018563054534664) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 7674728328156437577760) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 981902375839809622) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 8043744285419708792884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843297) (lf 5534689831825006821388) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7674737340853250474026) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952419553286) (lf 981883680853491740) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 40136939708425) (lf 9371972910223507357750) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7674566191972782178324) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 819747494782369803) (lf 1187975) (lf 1187975)) (node (lf 1351106279510458380) (lf 6641602578033813061672) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 8486511197877514797142) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 7969885235038023893014) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856606773254) (lf 918834384642424843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 6863008545114027376684) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 7969687068957837836296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 8781623044573571514400) (lf 3244301) (lf 3244301))) (node (node (lf 10805829787) (lf 1117012562409111563) (lf 10805829787) (lf 10805829787)) (node (lf 69823216705591) (lf 8486511179185817124916) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 6493929530858903093260) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 891809489551409200) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 1080963973643681820) (lf 26940786663461) (lf 26940786663461)) (node (lf 129206509478091) (lf 8412724206189379584058) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 7453367392674450538516) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 1116985075625295912) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 9150395800859894513704) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670224) (lf 9372026973210245202010) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798647) (lf 7969714100451206758426) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764233) (lf 1144014369970962486) (lf 10805764233) (lf 10805764233)) (node (lf 3691307031) (lf 6863008549512073887796) (lf 3691307031) (lf 3691307031)) (node (lf 6376087627) (lf 7674593206973476683784) (lf 6376087627) (lf 6376087627)) (node (lf 3277079) (lf 972867685774458916) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 1080989262411497483) (lf 2617548835) (lf 2617548835)) (node (lf 175926021586976) (lf 9150666023434607001652) (lf 175926021586976) (lf 175926021586976)) (node (lf 1603336999258325028) (lf 7305631306099873546252) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 7969885257028256448574) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 936857580453101638) (lf 548875)) (node (lf 88255274414891845003001860) (lf 1117024658312331376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 8043699250522946633782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 7969849200743446724620) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269899) (lf 102258473926667) (lf 1269899) (lf 1269899)) (node (lf 792726454291169416) (lf 1080976068271767580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114362968260804) (lf 1117018059967332424) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735727) (lf 7010510428015306260502) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 98965106786356) (lf 1204243) (lf 1204243)) (node (lf 3288703017) (lf 1035920280117641256) (lf 3288703017) (lf 3288703017)) (node (lf 14497120404) (lf 9150666049822886068324) (lf 14497120404) (lf 14497120404)) (node (lf 1720444884563640414) (lf 7231916398394055458848) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590957989897477251082) (lf 126450682888203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120623145) (lf 1053941275965325364) (lf 8120623145) (lf 8120623145)) (node (lf 69825498701911) (lf 7674728314962298044424) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 7969903258232626429990) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855906) (lf 1116985074618007580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 8855419040162426601526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999657) (lf 6272586620770541846548) (lf 16711999657) (lf 16711999657))) (node (node (lf 139275) (lf 131950724382748) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 1080987063388209180) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 8634085144969901506636) (lf 14027448523) (lf 14027448523)) (node (lf 202317723713616) (lf 7231979443291280621590) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1220629) (lf 1053941277911760948) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 8634085125178692206632) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118211661586583) (lf 5682272789415183171592) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 1080981567373705302) (lf 1302559) (lf 1302559)) (node (lf 12550758555) (lf 8634040095779488186420) (lf 12550758555) (lf 12550758555)) (node (lf 53332689952801) (lf 6124985642184786214924) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 8781559999676346351658) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 1053941275965161500) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852101) (lf 8855491097756464660534) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545428901930) (lf 6494019607249497178132) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 963862688294420520) (lf 1302667) (lf 1302667)) (node (lf 11879686315) (lf 8412490009113151242280) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298454544) (lf 9150611998930776129622) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 909809594409762838) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 981884783653765174) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 8486322023603420708908) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691900407449987498056) (lf 7453205256490795139080) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244303) (lf 7453277329477995986980) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 1026943869671735392) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833775) (lf 9371954894725486215220) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772459235) (lf 6125012663782550487052) (lf 15772459235) (lf 15772459235)) (node (lf 3473729) (lf 909823888060923952) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1008908577555300380) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 9371954898024021098554) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856897103) (lf 7674755343157132083220) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3288473609) (lf 1144006672784883723) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 7527091329569755938856) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 9150612004428334268512) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 7453277323980437848090) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942549) (lf 918836583665713163) (lf 14563942549) (lf 14563942549)) (node (lf 100617327796375) (lf 8043600170231632674868) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698561738) (lf 7453250292487068925960) (lf 14698561738) (lf 14698561738)) (node (lf 3195163) (lf 7453277330577507614758) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 1117018061242564708) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 7896044233139708969014) (lf 5033746499) (lf 5033746499)) (node (lf 15369543845) (lf 8781370831999322030092) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 7969903271426765963326) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 1071965570348073030) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1144050654123114616) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 8043744286519220420662) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526567) (lf 7969885229540465754124) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 117657073008668) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 1053959967663112220) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114362968211596) (lf 1080992560946430024) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485263) (lf 747680007824130070) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5570256915) (lf 963869285364187188) (lf 5570256915) (lf 5570256915)) (node (lf 7583703057) (lf 8265060171711282511912) (lf 7583703057) (lf 7583703057)) (node (lf 48934106488855) (lf 9372063008604333998182) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114775790) (lf 8781442900588476366880) (lf 17114775790) (lf 17114775790))) (node (node (lf 120409073868947) (lf 136348502523976) (lf 120409073868947) (lf 120409073868947)) (node (lf 991273) (lf 7896125296833490157620) (lf 991273) (lf 991273)) (node (lf 52232909938719) (lf 7969885227341442498568) (lf 52232909938719) (lf 52232909938719)) (node (lf 3309863) (lf 972868785286086694) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3539307) (lf 872488965) (lf 872488965)) (node (lf 8412526040113757855876) (lf 1035922479140667420) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 8486511180285328752694) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081577) (lf 7453178241490100633620) (lf 16712081577) (lf 16712081577))) (node (node (lf 253963) (lf 136348770959388) (lf 253963) (lf 253963)) (node (lf 8633913990596238000266) (lf 1053967664244621340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 9150639015030982262860) (lf 16040714443) (lf 16040714443)) (node (lf 16175194289) (lf 855766398881218582) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147925139) (lf 1116991671687872523) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 9150620980841263448104) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 7305586267904576503816) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 7674755349754201849888) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 1144031961552699403) (lf 6375612447) (lf 6375612447)) (node (lf 1532085) (lf 8265123228703135580212) (lf 1532085) (lf 1532085)) (node (lf 123709622460577) (lf 7231790286609372577804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 7969849220534656024624) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 837769590141796380) (lf 127005875298467) (lf 127005875298467)) (node (lf 12101460473106039095364) (lf 9372062982216054931510) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 131407411962027) (lf 7231916391796985692180) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433735) (lf 1026913083346157608) (lf 1433735) (lf 1433735)) (node (lf 11879686309) (lf 7527082322370501181480) (lf 11879686309) (lf 11879686309)) (node (lf 132506252353741) (lf 9372026971011221946454) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523817079) (lf 972859989193064470) (lf 8523817079) (lf 8523817079))) (node (node (lf 14429708439) (lf 1026920779659116598) (lf 14429708439) (lf 14429708439)) (node (lf 1387137825643986964) (lf 9150503889449974857772) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930391) (lf 6493992579054663139336) (lf 136904298930391) (lf 136904298930391)) (node (lf 3522835) (lf 7453367401470543560740) (lf 3522835) (lf 3522835))) (node (node (lf 2214830097) (lf 1080987064931844192) (lf 2214830097) (lf 2214830097)) (node (lf 1144019321196298398) (lf 9371972909123995729972) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15504007363) (lf 7305604284502109274124) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 972874282844225584) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751766537) (lf 1144016568389681180) (lf 2751766537) (lf 2751766537)) (node (lf 8634058124478226456714) (lf 9371981919621785370682) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438291535) (lf 5903651740395191353366) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5436219409) (lf 94567328710700) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 8412535045109425029160) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 8855491120846208843872) (lf 1728659) (lf 1728659)) (node (lf 17114783927) (lf 7453376403172240179226) (lf 17114783927) (lf 17114783927))) (node (node (lf 972865490509791368) (lf 1080966174479351866) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 135801968320663) (lf 8633895980591412068404) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410617757850) (lf 7453277314084833198088) (lf 120410617757850) (lf 120410617757850)) (node (lf 3326235) (lf 7453340380972290916390) (lf 3326235) (lf 3326235))) (node (node (lf 12013854883) (lf 1080990361923141643) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 8486340043499488362550) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 6494019602851450667020) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 936853182406590526) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1071971067906211920) (lf 1335429)) (node (lf 125905692598437) (lf 837761893560287260) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026932878448541828) (lf 8634040096878999814198) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 7969903243938975268876) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112709673787525) (lf 123154631229468) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884532267569981440010) (lf 1035947767908483100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 8043744298613848326220) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 7010555464011580047382) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 981883680853491723) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849705) (lf 9150548923247225389096) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641372183) (lf 6051162634893771505672) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 7969849211738563002400) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 981886983751221386) (lf 1008918476045942860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 32439015923739) (lf 8486421107193269551156) (lf 32439015923739) (lf 32439015923739)) (node (lf 105784551419033653416149022) (lf 8781559980984648679432) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 7969786166841337839658) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 819754091852234780) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035945575865442438) (lf 9371954895824997842998) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136354878750888) (lf 7010483405318030360596) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 647199) (lf 774711504212951080) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 1080992560946429980) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 8412697199984778100822) (lf 62127843434569) (lf 62127843434569)) (node (lf 974947) (lf 882787996645490710) (lf 974947) (lf 974947))) (node (node (lf 1220741) (lf 837769590141796363) (lf 1220741) (lf 1220741)) (node (lf 12550840499) (lf 8264952087519248678956) (lf 12550840499) (lf 12550840499)) (node (lf 1777753) (lf 8781325793804024987656) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 7969930276531855818784) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 1026940571136852058) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 8855419039062914973748) (lf 1564735) (lf 1564735)) (node (lf 15101198496) (lf 7969660049559096819724) (lf 15101198496) (lf 15101198496)) (node (lf 3391803) (lf 7969876242132420296752) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 981884780365135900) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99740291179273090748661770) (lf 8265105217603160948794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139946) (lf 8781442893991406600212) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695919) (lf 1053934678895296523) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 8412526037910170271784) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670284) (lf 8634085152666482901082) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8523800679) (lf 7010483408616565243930) (lf 8523800679) (lf 8523800679))) (node (node (lf 7896026205551422750854) (lf 1080963973643681803) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 9150593961442522431532) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 7010510420318724866056) (lf 1843417) (lf 1843417)) (node (lf 3293461) (lf 7674755351953225105444) (lf 3293461) (lf 3293461))) (node (node (lf 15100813471) (lf 1117015862219309152) (lf 15100813471) (lf 15100813471)) (node (lf 516145) (lf 9371981916323250487348) (lf 516145) (lf 516145)) (node (lf 8634112179769926238370) (lf 6272613637970259607564) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260743) (lf 7674728344649111994430) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11342585993) (lf 98965106622475) (lf 11342585993) (lf 11342585993)) (node (lf 11342766245) (lf 123151745351708) (lf 11342766245) (lf 11342766245)) (node (lf 44535388921925) (lf 1117004865827602504) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332299202606) (lf 6493974572352735019030) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14026940557) (lf 1080958477897957420) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 9150404808059149271080) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 9372063005305799114848) (lf 14698569923) (lf 14698569923)) (node (lf 9372063017957162926262) (lf 7969903251635556663322) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118757994430600) (lf 1144016569262653498) (lf 118757994430600) (lf 118757994430600)) (node (lf 1107986125593821334) (lf 8264979113515059462196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794701) (lf 7231979435594699227144) (lf 794701) (lf 794701)) (node (lf 3178785) (lf 7305793449980110340134) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 1144040758250029158) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 963870381587365942) (lf 14161600707) (lf 14161600707)) (node (lf 13208400238163494748198) (lf 8781415867995595816972) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490135) (lf 7674737355146901635140) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 909835982688829510) (lf 548869)) (node (lf 55528894341157) (lf 1117021359777448042) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 1080963973643829302) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 7969786150348663422988) (lf 16577847527) (lf 16577847527))) (node (node (lf 352267) (lf 98959536390155) (lf 352267) (lf 352267)) (node (lf 11879653541) (lf 1026932871938015260) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082829) (lf 1117012562409111624) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 7674566193072293806102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14027071633) (lf 819754091852234763) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 918826688061177896) (lf 16040583343) (lf 16040583343)) (node (lf 14497235092) (lf 8855491123045232099428) (lf 14497235092) (lf 14497235092)) (node (lf 2089087) (lf 6494019613846566944800) (lf 2089087) (lf 2089087))) (node (node (lf 50031738740763) (lf 123151745351691) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623157) (lf 1008905279020531764) (lf 8120623157) (lf 8120623157)) (node (lf 53332690034767) (lf 855758702299824136) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 7969885243834116915238) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 125905692565637) (lf 1026913080728420380) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151012419) (lf 8412697182392592056374) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504023721) (lf 6493929535256949604372) (lf 15504023721) (lf 15504023721))) (node (node (lf 7527046280383705464964) (lf 128649974218763) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082649251) (lf 1026943867054456860) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 8855419052257054507084) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 7969786155846221561878) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12013756563) (lf 1026919680415924276) (lf 12013756563) (lf 12013756563)) (node (lf 797232803100295312) (lf 9150566937645734903848) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311441748119) (lf 5682263782215928414216) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 7969876233336327274528) (lf 3227907) (lf 3227907))) (node (node (lf 1946378253) (lf 1008923973335646294) (lf 1946378253) (lf 1946378253)) (node (lf 12819325099) (lf 8265105214304626065460) (lf 12819325099) (lf 12819325099)) (node (lf 6510338137) (lf 5682263784414951669772) (lf 6510338137) (lf 6510338137)) (node (lf 3440941) (lf 8781541985277836836906) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 1008905279020367900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 8855473083357955145782) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 7969714097152671875092) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 837761893560287243) (lf 1302673) (lf 1302673)) (node (lf 1351104630041640972) (lf 6715389554328785485864) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 62127843385361) (lf 8855446079352376918102) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023635) (lf 891795195900248086) (lf 2023635) (lf 2023635))) (node (node (lf 10256777031044682629126) (lf 963870384875814966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 819749695013699628) (lf 12282388627) (lf 12282388627)) (node (lf 1549291054346977352) (lf 693629115714191368) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293453) (lf 7453232293481722200100) (lf 3293453) (lf 3293453))) (node (node (lf 10805829783) (lf 1117012563684425818) (lf 10805829783) (lf 10805829783)) (node (lf 96114251522628260181950494) (lf 8634085131775761973300) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 7305586270103599759372) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 8781541988576371720240) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 1116992771199516700) (lf 2751782949) (lf 2751782949)) (node (lf 120410282221763) (lf 8486511182484352008250) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929895) (lf 7453376399873705295892) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 1116985074618007563) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 9371756729744811786280) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898653840) (lf 9372063002007264231514) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986667575) (lf 7453223280784909303834) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563942551) (lf 1144014369366392843) (lf 14563942551) (lf 14563942551)) (node (lf 34638307581975) (lf 819754093060210740) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087579) (lf 747672311242735624) (lf 6376087579) (lf 6376087579)) (node (lf 3293463) (lf 6494019617145101828134) (lf 3293463) (lf 3293463))) (node (node (lf 2885984291) (lf 1080989264223535204) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 9372026952319524274228) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 7453205258689818394636) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 891817186132803646) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 8781587036667273412678) (lf 286739)) (node (lf 95119098552483) (lf 1144046255808168048) (lf 95119098552483) (lf 95119098552483)) (node (lf 13758931139) (lf 8265060179407863906358) (lf 13758931139) (lf 13758931139)) (node (lf 16577781927) (lf 7453367388276404027404) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 9328721948) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 1117004865827602460) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 1053968763756265544) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485287) (lf 7305658333195195957270) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1543675923) (lf 98960878764043) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 1080956277062434856) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 9372026978707803340900) (lf 1761367) (lf 1761367)) (node (lf 1720444884563640382) (lf 7305703374689027883040) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85232590957989897410068490) (lf 128651921014856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434217) (lf 1080962874132201524) (lf 434217) (lf 434217)) (node (lf 53332690001951) (lf 7969876220142187741192) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 909818390502785062) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 810742494416699420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 9150566945342316298294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081637) (lf 7010456383720266088468) (lf 16712081637) (lf 16712081637))) (node (node (lf 253969) (lf 136347495137287) (lf 253969) (lf 253969)) (node (lf 6862972516324592599178) (lf 1117015860944044060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 9150593979034708475980) (lf 14027448519) (lf 14027448519)) (node (lf 202317723713584) (lf 7305766419586253045782) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10182836931262867980292) (lf 1053941278180196404) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080961229026295952) (lf 8855446054063609479208) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 6272568599774962565128) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 7969885240535582031904) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 1117010364392734806) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 8855401024664405458996) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288977) (lf 6272559594774731063308) (lf 6510288977) (lf 6510288977)) (node (lf 3211569) (lf 8781623050071129653290) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 1080962874132037660) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120437257) (lf 9150639002936354357302) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630361895557480490) (lf 7305676346494193844244) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 981877083783626763) (lf 1433739) (lf 1433739)) (node (lf 11611234469) (lf 9150359772062875484200) (lf 11611234469) (lf 11611234469)) (node (lf 123709085573325) (lf 9371981935014948159574) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 8781559988681230073878) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 1008906381149601846) (lf 12282159251) (lf 12282159251)) (node (lf 1482805) (lf 9150404810258172526636) (lf 1482805) (lf 1482805)) (node (lf 15101272279) (lf 7674566185375712411656) (lf 15101272279) (lf 15101272279)) (node (lf 3260687) (lf 7969786163542802956324) (lf 3260687) (lf 3260687))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 140200551833759) (lf 8486529193584326639668) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789635) (lf 6272586616372495335436) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 8781560002974881234992) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 3416479) (lf 40134926016521) (lf 40134926016521)) (node (lf 2751782921) (lf 1026922976333217820) (lf 2751782921) (lf 2751782921)) (node (lf 129207314768067) (lf 9150611983537613340730) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574767) (lf 7969903248337021779988) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957257) (lf 810742494416699403) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 7896026211044618059816) (lf 4228243495) (lf 4228243495)) (node (lf 1761491) (lf 9371972933313251541088) (lf 1761491) (lf 1761491)) (node (lf 16712130743) (lf 7453340374375221149722) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563844233) (lf 1035930175722176523) (lf 14563844233) (lf 14563844233)) (node (lf 105015642742935) (lf 8264961099116549947444) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698561690) (lf 7969759126551875895304) (lf 14698561690) (lf 14698561690)) (node (lf 3244315) (lf 792724800190939174) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 1144039658738401380) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 8043618185729653817398) (lf 5570617411) (lf 5570617411)) (node (lf 125909249589412) (lf 7453223273088327909388) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260747) (lf 909831584642318398) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8781587038866296668234) (lf 1106053)) (node (lf 125906229436579) (lf 774711497837576220) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931077) (lf 8265105215404137693238) (lf 13758931077) (lf 13758931077)) (node (lf 127008828350631) (lf 891789698342109196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 119852807454731) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 1080981565829988380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1144042956669141064) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 6494019608349008805910) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 82814444134824463330082835) (lf 963869282075574283) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91882494582086001678942224) (lf 9150503887250951602216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641470535) (lf 5460866824533992112136) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204243271870) (lf 7305766425083811184672) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 837756402512576650) (lf 136348770959432) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1531963) (lf 8043699249423435006004) (lf 1531963) (lf 1531963)) (node (lf 69825364451359) (lf 891787499318853640) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326247) (lf 7010555475006696325162) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1053936877918584860) (lf 1368103) (lf 1368103)) (node (lf 963883583311200390) (lf 8634085132875273601078) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549855972) (lf 7969687075554907602964) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 385035) (lf 139646432673803) (lf 385035) (lf 385035)) (node (lf 8633913991695749628042) (lf 1117018059967332380) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714439) (lf 9150666036628746534988) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 8781505945485701529622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220755) (lf 1116991672963498036) (lf 1220755) (lf 1220755)) (node (lf 3959857203) (lf 9150638995239772962856) (lf 3959857203) (lf 3959857203)) (node (lf 9076770979996205891734) (lf 7453160220494521352200) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 7969903254934091546656) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 1144031962425442390) (lf 2080595991) (lf 2080595991)) (node (lf 1532077) (lf 8412697181293080428596) (lf 1532077) (lf 1532077)) (node (lf 15101264080) (lf 7305577262904345001996) (lf 15101264080) (lf 15101264080)) (node (lf 3424565) (lf 7305793455477668479024) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3473779) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 100060390408220) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1008908577555415098) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 7305703368091958116372) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 1035920282332479528) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 7896017203845363302440) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 9372062999808240975958) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 1071939182069006358) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 1035927978913873974) (lf 14429905047) (lf 14429905047)) (node (lf 12148170917) (lf 8412679162496524402732) (lf 12148170917) (lf 12148170917)) (node (lf 15101272279) (lf 7453223270889304653832) (lf 15101272279) (lf 15101272279)) (node (lf 3178773) (lf 7453376408669798318116) (lf 3178773) (lf 3178773))) (node (node (lf 53328528777233) (lf 1080987063388209163) (lf 53328528777233) (lf 53328528777233)) (node (lf 1144019321196232862) (lf 8634112153373526245428) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 8781623053369664536624) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205152082650513412) (lf 3441023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288670217) (lf 112155286896668) (lf 3288670217) (lf 3288670217)) (node (lf 8634058123378647646346) (lf 9150639005135377612858) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438291503) (lf 7010456384819777716246) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9731940489) (lf 963864887586111532) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 8486322021404397453352) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 9150639026026098540640) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 7969885237237047148570) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757994446996) (lf 1116994970222805003) (lf 118757994446996) (lf 118757994446996)) (node (lf 855784546461073558) (lf 8855256909476329340980) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 794715) (lf 7674638242969750470664) (lf 794715) (lf 794715)) (node (lf 3375389) (lf 7969849215037097885734) (lf 3375389) (lf 3375389))) (node (node (lf 15235080355) (lf 1117019160485757030) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 8633913996089433210934) (lf 14161584323) (lf 14161584323)) (node (lf 65427854647335) (lf 7305676342096147333132) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244369) (lf 972881979425620030) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1071975465952723032) (lf 1597573)) (node (lf 99517145063557) (lf 92363808899100) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 909804096851623948) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 125351036682251) (lf 112711552868493) (lf 112711552868493)) (node (lf 96218878664867) (lf 1053962166686400540) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449747535) (lf 9150548943038434689100) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 7231916392896497319958) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161191059) (lf 981883684142137396) (lf 14161191059) (lf 14161191059)) (node (lf 97318390276241) (lf 9371909852132142661672) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215151174) (lf 6272523563778688778248) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 855771896439357472) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 1035940071326973963) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814629418) (lf 8633995059783214399540) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 7969930263337716285448) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 7453340383171314171946) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 98960878764060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 8486529194683838267446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549855912) (lf 7231844334202947633172) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 647215) (lf 810740295393411083) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 1117021358502264860) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 8855419057754612645974) (lf 53331750395977) (lf 53331750395977)) (node (lf 811091) (lf 8781532967083465801750) (lf 811091) (lf 811091))) (node (node (lf 1482901) (lf 837769595577647158) (lf 1482901) (lf 1482901)) (node (lf 12148170915) (lf 8633886968994110799916) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 5903651732698609958920) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 936836689732173856) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 1035947767908483083) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 9150566944242804670516) (lf 4228341815) (lf 4228341815)) (node (lf 123709555343520) (lf 666609716973174796) (lf 123709555343520) (lf 123709555343520)) (node (lf 3440955) (lf 7453376415266868084784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 1008906378532012060) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291233317385855918090) (lf 9371909862027747311674) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 130857655943338) (lf 7453340371076686266388) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7600842271574581133446) (lf 1053934681110429736) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 8486313014205142695976) (lf 1433647) (lf 1433647)) (node (lf 1008921229322190992) (lf 8855446081551400173658) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800663) (lf 7231844337501482516506) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805764245) (lf 1080963975456096310) (lf 10805764245) (lf 10805764245)) (node (lf 3691405351) (lf 9150611975841031946284) (lf 3691405351) (lf 3691405351)) (node (lf 2040025) (lf 7231871349203642138632) (lf 2040025) (lf 2040025)) (node (lf 3162391) (lf 7969903257133114802212) (lf 3162391) (lf 3162391))) (node (node (lf 15100813457) (lf 1144037459715145824) (lf 15100813457) (lf 15100813457)) (node (lf 516129) (lf 8855491096656953032756) (lf 516129) (lf 516129)) (node (lf 1876069) (lf 6493974566855176880140) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 7969876249829001691198) (lf 3293511) (lf 3293511)))) (node (node (node (lf 756683911430455428) (lf 9060286475) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824393) (lf 125351037042716) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 1008923970718318664) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361574202983892762670) (lf 7010483406417541988374) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715081) (lf 1116987273641295883) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 9371765736944066543656) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 8634112179761805312100) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 909811793433018394) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 112159514787912) (lf 1269787) (lf 1269787)) (node (lf 1107989974220062870) (lf 8633913994989921583156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794653) (lf 7305766411889671651336) (lf 794653) (lf 794653)) (node (lf 3211553) (lf 7453367402570055188518) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 1144040757645852683) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 981884780365283382) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012120989734) (lf 7231916387398939181068) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3178841) (lf 7969885260326791331908) (lf 3178841) (lf 3178841)))))))
set_option maxRecDepth 524288 in
private def p34360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37a8c4c14f025545ce0f5822e8f371e6c14e5039811e40e23a7c06122e503063a780c0a27b018489e51878212460e25780de946b28d404d4a55878629523a6c28b00fd1d2602e80c100ba1d243a6886b10ba1cd43b18071230605128c2c6ab0995460e131835d04b146063eb8734a2ff42dc3ec517d87da454a8bdc00500e1432e86580c0a2f30ba484f5177821245d23f5c86d0fd545d604782f501bd11d60488474a2e70d84123517184de0174060874910d61cd403a800521410c8e19180dea2df1c2c2d150cd818243340a347db81821d243a6886b10ba1cd43ed8073000e10aa23cc09108f1414682884cca2db01a417b80dea2cf06e40429166a2d70d8484f516986ce42b28b3c11306ce43e28b2c29d001e06228b1c667192d4586065832ea2bf16942d0515b893201741f6915aa2bb01748adc4490859455e8ab80c0a2b31fcc26551578e9a43ec03a511580ba00e40f3911505391d4e3a980c0a2ab01740a351538c8a1182827c5ad209d454687d87f68e530174394514f8e920302850d0a1048145168a280c090a721bc42986c295d30f04574514d8d720cba8a5c05d04d200e40385149818e0364385867d228f1aa419750ad80ba435c4088795047e003c00290aca1af017439e876721ad432e8658244a28b1d3c3e3c83d0f8d450e16b91418d720caa89fc2b9064d44f608981b7010e0e6c1b38189225a44ee867876ea27320443d05137839e0de23eac85d0fa91f863e487e0a26b1ad41974a35946a03023a5c74b0181413e06084cd209e1d22899c1eb045544be02e80e3225d44c60638326a25f025c03990fb0e8944b60898144852b0e6c14a509780d2425a895c2f907ad44a60438294a24f07341c0512590ea1ef643787bca247433c3c05121907a1e7a88fc297223b025c88dc7a110221d1a88cc0fb05ae0c9a88bc08b01f60b5c877472d8e5a1fe288ac7a1002a2044395511385ee096284bc2f7212d201e4378806a223433c3ce486390ca218a3a8c75101811eee12883788e671ccc3dd510f8dbe1634388510d839a0f6a885c0f9218521c64398871210d442625880dea20f0d4c104510581ee1e3284dc0c7019a426a859c2970f370304859879aa20721ac3cc510183d217d412350ff90ba1e4287ec78121f7217439c50f380c209b487950f980be0304866814ca1ef21cc3dd50f581b60f6a3d7c79b0f5e0c5a879c03700e11d0e43687428f5b1eb418b50f1a05a2062853c6c3214e2062877c0510145437e043806103d2437c14b878f21db21b43cd50cba1961e42875c06121bd43160d781a30182026451ac74910d61d023c6c08b008e028a397ca351496081c559472d81821cbc3a947218f1a1e54390872d0e6a1f7c86250e98e9a0302394c0c10e921d3439087290e6a1f6c862d0c500e9439e1f490e5818210b43a690e390ba1f6a870c79510221f7a86fc1e9048143761f6851d0865436e01a80e32139436602f80ed04ee03043a4874d0e421ca439a876321af01c40018144a1ab012c82a47af90da1eba869c091095a037a868d0cd0181432686480c0a19f21743b150cd8ec6432e42e874ca1931d3c863d06902891ec639687b0a18b001c21650c38116426a860c86b0ebd1c9602f8724a17f017c01c80eb213b01c4060909d0e6942f641e8770a15342a43c650bb836e051285cc86b0f1942de436876c8faf21ac3eb50b581821db4859c86d0e9542c63be81da833702340cd4725822603043a4874b0e9a1c8439287290efa1db43b181db031616140a350af8eca20f43c950ad828a01c4855c75f215321ac39a475990da1d62853c87310a108d60478234a14b1cb43ca50a390ea20be437882ea1431e54060872d0ea108d617f82b2845b08b400e8234a13f07a411f47ad81821eb484ec86b0e91426e02780a2a13301a4181909783d60962424c8790d5e1cc63988848a12b1b543879093a05e1c02848c01f005e08aa1eac04d2085067e046819e87a70f5406c83d2a11f1544382508d83ea07dc368508b82ae0df2844c6d70e01421e36a87108f6b21bc3da50858c6a0c9a841c6e3084a147a840c6ef0e091f2e0f780308e671ccc3e5507f8dc21c4242ac8550d8541f608283268ff721cc3fd47b790ca1eda83dc02b005a177283cc2ff055d41de17e82b0a0eb1054246507388d61232273c70d0d5a21c4439884289bb137406584e6a0e307b416782aea0df024425983fb08f141b603584390dee10da835c7dd20d320f43b2506788724196301860d0da107c606880d7006107be0f781f10da114ce37b853300d612cc21c506380d612cc21b480d90d62032830c0c501a6078282fc6e90e09417606c81e0a0b7190431d90598dd61c1282bc06502020a1403f505580ca0a2403f5053820a0cb2828c7d7209f21ac3f9504d85f61a9229cc5390d8e14ca825c5350a661bdc824503f81220fd481f5049895e411e03583f30871411625784e4a0870194081807ea08301942578438a07f12142568470a07b12bc21b503b8452085c018503986020aca81bc1f3055d40d6430881b90de206a819c6cf0d8e09441be50318c3a4092817c85f205b21cc438502b8ac21c12814c4f309ea00c2813c3110d613fee19c83bf073d3de67fd8fe70bea3de2812c1f305fa09825fed02517fa151460b50258a82150c600502386220b0a810c42508a9) (ReplayFast.packedGroup 6 0x10be031842e885b018c21640978106025a22ec08908b910ae031842a8867018c219443180c610c20c6c0850319090e0308242848f0184123424180c20902122c0610489053602f814c828f017c0a3414980be05220a5c05f0295051602f814488b7022422d445f8112117a04cc08301310a76043829c88c302242304299810e0a62419c86510a920a643288288fc721943f1481d90ca20723d2c86f0f491c9e42e87268f1321743c4475b90ba1d6a40bc86b229d1c7e435871e8fd321ac41b47d190d61fa20e1c7d10385045e3e881168f9f1f443e747c58fa21f123d5c7d10f55205640b88149013205c40447fd902e1ff23f3c8170fcd1de640b8778905b212c419482b909620aa3f2c84b0fc9207e425881e8e5721cc395482590e620b2409c87310491f263e4884090231f2440948058f9220123fcc7c90ff1203e408883e8f1720443c5480b907a203a401c83d10051e0e41e87828e4721b4391478790da1e1a361c85b0d851dee42c86c28eab215c361472b90a21b0a2c1c80b0b05070e3bd81c2822f1d5408b40158e560052393c72700291c8e39180148e3f1c7c00a50ef80c245e285dc11300be42ea84fc1af234d423e0349112a0f31bb48475077811e41da838c08f20f1418e0479070a08b016482a503d80d640f281bc103208911c604884708157022c05540a78116029a818c06920610966034825888e702442394477812211da130c06904c10976034825c84b701a412d425f80d2097a15bc08f056d0abe04782ae8563023c15842b3811e0aca812c08f206d0ad604782b4887301ac21c415d80ce0572052c08b0149028e04580a28153022c0544199811a06620cbc08d032d0676046819c887701ac21d443d80d610f221bc06b086d3ece1fd90628f43040c86a479980d240923c6cee901ee3da43cc82b90f191e6608981b71eda03dc17080870f1a1e6414b81e705b63d1a3ccc1711f1a1d8e02f879d10ba1d8c0a387918a263e3a3b2c30722111d7e3af87651eea3ecc3c883e31e311e467cf81e91dde02147d982e302be397c3c88e0b01ce0af401e81a5223d1e46777815f1cbe3e7c0f480851f660b8c04580f902ca360407690f30e6a21ac3cc829705720aec8778f508ecb1d7c8c9909f0f22466c8d4876523320214172839b03d20a743d0826d22d51e861728d4d0f42348a3b2c08505ca3da46b18f051be60e6c07681a3006a0af43b2519ba336057c1728087235a38d47748d431bae07a415e82970e731e7442e8739235546b6043815f05ca06e41cd91af03d20a743ce885d235946c669581a51a4546be0438df31c960af408881a505321dc40c4509fa326427c3c8ceed1eda3e6c042839b05de07a43c851a7810a04440d08188a13f427c8cd511d8bb200c284fd193213e44748d481e9010e0b941cd8791853a1e7442e8790a13f021c17291930ebe469c0f4815f235a21743ce829d0736350c71a91ab2152427a8d6c2e50f231e4484fc06106c2465c84f51ab81da43ca8d3c0f905ca464c3af8d631dd20174076839b02be392c13b803700e21cd4435879921ad468607c808b05b6028a8c9c75f02ca464a3d0c0e7057a068c3d05191a322068c0d08db8a323379c0d28e428f43021c1cd829d0f4220443a391650006025a8b5c79d10ba1e4403082e522d5459604381b90736469c0c4511d87c23c12863c5ad1f1d1db604387830efe20f4436879f0eda45923b2d11d05311d7e3af87651eea3ecc7cf8eb11dde044c0db82e300c20d94135909f218e1e4a3cac2b922151d963b28eed1eda3e6c751808507360bbc0f4829d0f3a21743b1912c8ecb1e548d091911dd63a643b2919987c23c223b2c0ff06ce1d928c8c2e5010e07a48c891991cf146460f4808700c20b941b391ab06ce07a4043806105ca0e6c8c8829ca357375c15e8297232346443ce51a185ca3da47748e911be6021c0dc839b02260af414c87a110221dcc0c481a3034a3c148bdc16b1c951e568bd87951dd63a641b380f70ecb44b43b2883d0f260184172826b047e079486a8f488f2b468473c8367037a0b943ca51a987c23b8a8c8c85d0f2246423cac1e9010e018407b826b213e1e543c8881110ba1d9c3ce8145052e043c15c90c31c6946860f4808705ca46661cd829d0f3a21743c8806105ca46548c8c26b213d44b60dc806106ce44b28bdcee91d22017c0dc8f69073603dc17290d70f3a21743b1919522591d7e3af91a11ddd4516010802d08711d7e8c88f6d1ed2358c7748e91232a1d7a86bc08701160a7414c81e7057243bc7a3475f837203b402e839b010e0b94896875f0eca21ac41e873521ae1e7c1868298a1af017404390d710221e848bd829c8b23164c2c89145078d46468ca82ef2332350c7768e7901da09b48c8519985de018404291a9073607a414e879d10ba1e448cc909ea35346a47cd443f80d610fa8d4c2ef03723a646b691a384da468a8d3c7710539448627b85728ee344843b851a5820e13828d1c0ed2159465e1359196a3433dd47d98d811d620b8c076826d233f06dc8cec3652159466e1ee8f9aa3330f748cbc26f1ae9464e1ee83df1e212fbe8ca91930ae230c41e08bef07661b34330519586c20d8c74851938ae230aa8c8c1bd21591fc63e487f08ed721ac3b5518f821e051203fc06500fd463608d8030a0af012c82b518b838e)) (q (ReplayFast.packedGroup 6 0x4bc3ad8744a3cf42bc1225165834e00541358eeb05c645748b281b7229145960b58e51022202140309203047e07947a491e721d2433c8b251e7a3ce1e847d452038f2641a48b2c145229145761b2914982ca3a6200ac1a703d20b8c8a482bd052e1e7487f90fb0126005413590ef07c60d947718e7902be45740b28d42a2930f8c8a45151a2a21322879c79d06ca43ca8a4c0151bae3b8c0d3826b2292350c8b29202a29305ac71a826b2292480e86f8ee6a1fb114c2d8807921fa076a900d0cf23ff0d9485d5199857e4662336c6a90c7510a60f4806100e21cd486090b9102e1c7c41f90eb092e0f9c28784290cd947f62418098834f3ba40d38f68a3f703f417481e900c200cc01d8fb90916029c15c8297106e1e7487685f121f61d2c824807908463efa8fcc037035e021407782e900c201c439a91f7a3de205a8f9c45323e547d6017841ca3e7477403c51f188a601e20f7c1ef045d448e2d5851303b6448c0a351ef893a3f328f6c51d029947ae06f83071f9d47a640b90b0a3cf12747d55159902e45628f2c3070d4900561f18014a277162c2c381472276062a8f1c49d1b3547861ae83d081cf039c1e84015834e09ac00a4f3787e610fa39cc7a11bdd152e15c80a6802b069c0f482e1002a03b42a587391e6e379a8efc15f2391477639a91d383d247728aec0ed235601c401a8db88e73152c00a80ed034e07a4170873902be472479bc2bd006a457239cc54b002a03b40d381e900c20b8404391b90e720af46dc8111006e46ac39a873721f642e4881871f0eb243ac14e8f370be20f9c24b84270872384279bd0e9030204c239cc1e905c220dc14b85f10f3a43ec39c466d8be210fc708454b8a96005407681a703d20b843af91d323723a140e7866d019203f479a81631e6e114c03c873523bb42e488191db847e46bc14e466da3723a148b28f0300a2022c33687af8572028a336c1cf00ce03b40f4806105c2021c41b82970f5e44e4336875123b306ec79c477183121dc414e51d38a9600548b28f0300a203b40d381e900c20b840438e43022246ac01b87350e6e42e48818759047e0a5c14e82b923a6475e1c1812ea3a70604051881701fa3cd424e8f388a9700540d3854b0ebd39be87d80748a97437c2a54739a3561ce40b38e288e7303b48d5807923a639bc229844b1cda4124733454ba2ca07240f482e123723a2c0b3815f1ebe1ce472482b9022246ac01b87350e6e1cec85c8759100608fc1ae91d50036014c0ae8f550a1e114409983870a95475607c80a2a3a703b48d580710076399239cc0ed03d20b848c382970e7239223fed0f30f39039e1838714802b069c00a80e70ffa379c69191d182ca47228e7c3e9085947360af8db8a38f1e8478151c38cf636726c5d1b91d9100560d381e905c21ff400a8de71a9a0af414b91390e8e470c6f391912382390a00ac1e900c20b8404391c71a460af441b82970be21e7489c90cf0e8e472c0af8d37036e044c0a387510a1e10a424b8d91087e0f9c1f980150082362a8e5cd232362470469551c782d605948e482bd238d47268dc8dc8a38f07a4170829722721d1c8dc8e291b92471601e81a5012d470601e80968ffb069c3fe91c11a9a470e0b091bca38305ac8dfc15f237234da3fec7fd237e35323d7c2e10f5e0a5a8dfd1051c86452416d8f028cdb125c33680df060e3cea8ded1b91d091ff63fe8d2b2292437c6ab47fd8f1a1ff28ddce2923730d948dbd0ef215e42ea3fec7fd034d46d60b28e288ffb07a417082970f3a43fc11f910502ca0d94714914905b63a2a3bdc7fd0ef546ce07b807ea35f0d748d6c39707a146a687d8078a34f17b411651a18916029a8cdc4530a063e328c3c1e7007245720d3c1a7230d466601f81e7012e446c14b518787c63c123c6c2b92209069e3c68df3057a039c0d3918702d6392c0d28111007a025c3a2875b219e05947489193a1760e1409741a79be6039c15e81a71c96069401e80970e8a43ec8c980711ac5464e6f98e4b007a039c0d280970e8a433c3ad811102ca04bc8c7ce91070642ea0d3cdf301ce0af40b58d63006a01c439b8743034d461e13b8d62a2fb0fe41fb86d0a2f30d740e4806502ca3a4402f81b7217641a4060849701be0c1c8b7cf9122d712ac7c7516780e242ac85d478d8f1a358c13b878d1ac6459486f8f46a2cb03b417080390576079c8aec2970f3a455687d8070a2a71bcc38a478d82ca1e34748514f8e0e19ec7c8514985c20aec897c043223f079c1a9829704121e243ce5115834a0dfa889d0a50e7a01c20d3c1a7012d44062bc8098a1e743fc87750e19e92437e02891a0a1bb0ae4115437f822221aa1bbc3770d920dfa865d0e108591d260348748a18b12ac8a4459183821642392c1bb0e4928d60418a34a143018485050bf80c2432a833c0e5218921ce035906690df021c88a472180c61c82436c1b1217d14ce299853490d70bac8b24295810e0a52432c08922a52176044917c90b712ac8b7485985de459a42bc0632201215625190dc90a3020c897484b8362463a3a6c06b0e9921060359186907f06c48aa483d8936457241bc2e921bd01d602e807480e30174038407780ba01da039c05d00e501e602e8078831302140c4423f80c208fa04dc08301350a6e043829a852f021c14b418b810a062a0c7c085031d) (ReplayFast.packedGroup 6 0x21aa3c4c39b05d61dac8818789001e0a723c8c0fb0342392c027875f85b2028a106c01501f6022c14d8d631ed23ba41068f7505f2072486f8f470ebe02c40778f8b10823e0c01c81e703c216d47c6844b00ee1cd490491031c961e5414b4789873606e40c4475f807201c49048e4b02da057c7c6875f1d211dce1a981328ebf044c0db80710ebb1cd48608790841b358c88b8f47007203ec175839b21ae1e7487d80770ebe435c3ce87890072079c0888353223e21bc10682b90812028c0298f7e853700547b4810105361d746f98ee90ee63c140d183df1eea0be47018e588e8b1d143ad838f025d380e072826323320bb489a8f908ee737cc13181011ed205ac7258111007a06943b98f7505f20724193832f05721aa40b28e91036e380c3a2876f1072025c0c480b1016603a41cb8f8b07ae1adc8a74e0382221d6c86791928eff1ae47c54773834a00f408882eb073606e488a818903c6079c3b787731e8e1d6c89c804b025e0a641a790dc8ebb0a6c1318015073b0404023807e85373ba47b4839d1e0a0a6c6f980151cb203940d181e7007e0afc8cc80970eba1d1472590cf0f1205848c78208853700547748f69073a3c141ef8f75035e1d8c7a381e7053602c40798f8b1f1e1dfc0b0816f1d223e340898513028e1d84876878d8f1a0a5a3bfc7631e8e0be40808e4b0086447c15c86b906590a6e3b1829b1e8d1d760f3811100860d4c0d387570eba1dac3c5909f052208223b1c2f91c050a6e14d81af0ec6392c0b0816f1d223e3408991231f1d1d8e0d78111034e1d5c3ac876b0efe062c2bb81da853706bc0d09105222e392c15c8f4702c205bc0f38e911f1a044c3b180bf1f1e044c0d785130b56051c3b0876921da204414d81830b391d8e3b182968f231e440a34ea38d4a1a8c6bac5d30cc10e7600a8f691dd20e746ba8df302ca05ac7488e4b1d4602c472c8eed807a4572751c1a502260be40808ea305da3e447768f47050a44d2788c68501bd3bb601e82bf24053a8e8cc8e59a0ae3d1a6bac2f9020205ac7258d75016204647a38e03850a44626bacee902ca3a4408981b702e23e3403281c90116037c6ba82ed1f2212c425b8f8f1f163e0c28985a9088e051c3b488050a8d35d677481651d2206dc02f80650392022c06f8497010a45e43a883d122720e5c86b439d9ed23ba400a8f75073a37cc6ba8f47050a05ac0b28e4b06ee46540d28a1a9aeb079c88a917a873b3dd47b4801502d6392c1ce877da22e3d1a3afce4b0e130b64885439d85d60466021878d223d005600a8eed010a3e6c7b682e900c21d7c3be8d75232e46e475181cf073a3c440d780eb0232380c01a81a300e21cd439b873b102e1d0c3c191d3092e02640ed80c908f6169425d84df1f91046607581cf05d2046406480fd1f9247e48f98e5902c63f2a08cc08b01d606bc0e78067010a0ba403081191f7e485440b873500e201e48fd84491f91046604580eb035e0214174806102323f248fd876500e23f3c39a9217102d046607581af039e0214174806123f247bc72c8751102e0464852873521de01e41ae845302ba14ac7e543f1823205721cecf9b23723a8c0f4808505d201847a680e1016603bc0718fc91c06022c3b28fcf1f563efc2fa883721d60ae43c78797221643b43e48e59053a19e433f8111006e0e7439183f107de3f3435887090e621d527d5c08b0eca3f3c7cd81e9010a0ba40308fab0be220dc87582b90f1e1e5c88590ed0f92396414e867f022200dc1cb87070e460f9c81e815707a53eae2579049087210f41fe852b02be14227a6cf4d1c0600d403887370eb2057c9078e589e9b073c03381e905d201847e680f9011602140dd8f4d092e12ac8f54f4d8e96205c8768735052e01c415c8037221639623b2c1cf00ce1d923bec0151eda3e6c1748eed24223c447d5826304ce3d3402587a11f9201fc07b8e03034647bc07981af010a018440b90e90efa433c0ed91ff0b623a8c0b48fca9f5700549088f111eda3e6c0f48eed010a0ba4030875f23723a8c7d580e101ca03cc7018fc9008e058472c8111034247dc7df92190086447c0d382b90eae029c38f848b07d23ee28fbceed1e2239640d081111f36021425791f724331e847a651f783d20ba40308043034e1d5c85c871f21d60f9c82ac5f108713eae7b68eed23723a8c78881af010a0ba4030816102d239647e581a12432380c8cc8f4d23ee3eac82a51f782d23f2c0818fc90b62076c8fb877ca43301941748061011603dc90c88170efa076c2d58fcca433073c24b80df060e3f3c90bc4ab1f99485624b84a923d5484600a8f6d01fe484413182671e9a484e025807ea42300547cd8f6d1dda46e40b28ea2a2bb0afc88f4fab8092012c72c8f4d034a46620d3c04306a604ba00ac015034e0f8c784454b8916152a0d3c1a7002a09ac77582e31f5603d40768fa91ada45748a490bb0ece429411f81e522cb1e847a44fab834e00541358eeb05c645946b6919f1d323eac6fc803500e21cdc3ac815f1ca2483e08881a5026146ae1f984369f5700540d38eeb22ca35b43af91ab03763eaa906c5cd0cc1482e019804f00a201c47288f4924131cdc0888353240f1d6409951ab81f2022c171826b233e3a6403381c9010a01840af8e5123561cd440b849701be0c1c7d6920589563eaa901c353012e))) (q (q (ReplayFast.packedGroup 6 0x1adc7dfc2d906593ee606f84971f353eae0d781b71d091db60b2876c9f370ba40f4808700c243a43a890ff2272476a7bfd1d30ead1e260e482f905d207a40db81130ee20e5c1e8835d236e1e2485d476d83920be4174816b0eda37247149117220a3a2c15c8267225d1db617481e900c206dc3b691c923fe1e261318761064e43b415c82968edb0194043808b220a037c15c84972165063610682e903d2021c0308015031a040407d81050212350c6c08d4d1a4616446cc839b03461db43b8829d0f12076c00190ed0e821d2c25d8098831b083400a818d1dde3dfc6a14f9185d207a415f82970f3a43fc78290ee9eff3dfc7c7c3df1dc53dfe2c38dd71efe3e0e0b28e789eff0d9c0de8427884e3a460b58e34884f0ba40f4808700c200f408781450ec21d9c8348723214a03041f38247092e109c2f884391de9161e17481e9222e441477382b904ce0a5c1b087fc831b083417481e9002a06342c385911e9a3dfc6c08d4d073621ac3c4876d00061d047484f7f85d246647bf90571ea13dfe0f49115227a3dfa7a6c09305d207a40d191911a9a3c641cd829d0f3a433c89681611d09161e0f48f8d0b0e360488a913d1e99161e17491990b0e3d4402581651f05161e0f49115227a161a7c6c09305d207a40d287951b0246c41cd829d0f3a433c896815f1a6d1e563ca816b1cbd1e5617481e907360a743ce90cf225a161e0b2816b1c510a468ca90ee831b083417481e9010e018414887950b223e346c08d4d07361db414e81db0f3e43b485e874b031a161c6cd4f8d9f1a382c1ef8de69f1b00540238f8b851601fa7c1cf471d613dfe7b481611eeb0f7c7214f6987be3a123cac291041a07a43ca8d8110d644f40888f4d9a6e057c6954f47a3723c16131807e9dd3433c0b282988ebb07a4435913d022246d2148c20d05221d7470fcd8107be35323aec2e903d21d7417481e9220a0ae414b879d219e387c78c81a11cbe38860b082989c3f441415c804700fe07a417482970f3a43fc1318bef86c243ba148c291041a0ba40f4808700c21e546c08d23073606e4045829d0f3a43b4867874b225a125c69b885180ce462a3cac20d05d207a400a87951c160e6c14e879d219e44b40b28dc88f2b0ba40f49117220a0ae414b879d219e43fc0b28299225a4654745826721dd0a668ff8eb08523083400a82990522348c3c8c2d905350a4617481e905221d76705919107360a743ce90cf225a05846e44591837206bc78c429ba20a028c6a6804f034234aa14cc01505f60ba40f4808700c20a646c08d9d1b360e6c0dc84ab0f350a6600a82fb0e360ba4043806102ca0ddc1488e0b1c42387c6e4839b232a2fbc255859110b10a468828047063201fa106c0151dd23da414d8d63041a37cc01a80e305320be43ae87911e0a06bc3ca82ed1f223d1c06581091f163d3403988510e6a1cdc148876b0e8644040c64f4d889e11247bf8f8307e6182421c4f4785da3e440d780e3006a3e3439b873b0e861e0c748c0991c9715f40ed4795802a3ba47b4829b1ac608346f982990f223c140d7875d01c600d402e808523323d1c3ca81091f16392c03987350e6e1cec40b87430f06026425d81da9c97038c01a805d089e11247bf8f8300b217b41f98f75083a1d0423d80988f2b0054774829b1ac608346f982990eba038c3c88f05035e00d402e80850f2a1cd439b873b102e1d0c3c184970132076c23d85a50976137c7c54795835e1d7417c80e3006a017404280711f1a098c7c883270572025c3a0916b102d1e4600a8ee91ed20a6c6b1820d1be60a643ae82f901c600d408287910f2a02ec1768f911f1a1cd439b876b0e86025c14881890226057c7484795802a3da414d820d1be60a6477487951ac51e460828ee91ac61d7417c80e3006a392c088879101760bb47c88f4d1f1b01c413191348f233ba46b18e4b02221d7401a87910e6e1d640984f75810a205c24e8f8e8f231d7407191991e8e0be401a87909e9b1cd439b876b0e86062414880968f2b04143ae82f901c600d48cc8f470f221cdc3a18097057221ba3c8c10500e21dfe1318e588ebb0be40718035034606947828e4b020a05b40af8f8d1d2206dc089875d00e201cc13184530efe0cba14cc29b1ac608346f980e3006a3da477480151eea0bac1cd81b905321e243ca876d0e821cd41318097013201cc15c847b1e9a392c7cd8f8b0f22042478281db0b4a0c9c06e84de9f37113c8cd8f7e8f2300540828ee91ed208346f9829b1ac600d47ba829901c61e5413187890e82025c15c8f4d1c961e441934f4d8f121d5c088813085333ba47b4829b1ac608346f980e3006a00540d181a51e0a392c082829900e2098c13a8f470f22396616a83268f233dd40dc839b05d6017417d8f910f22057c8ca83c70e163e3a3c8cf7503720bac04287c70f220302701c563031d0a660d18f05020a3dd40dc839b05d6038c02e80850e6a440c40b829d0532079c15c8f470f2221be14383268f230bec8b7477d8d721392106c29b1ac6083400a911704ea3d1a106c01501f6022c14d8d631dd23da41068f0501d61e443ca8f7505f221bc01c877c90df03ac0d7805d010a01c439a873b21f643043b5878303b621bc7488113107e062c2c28f8e90df019c0e780df092e43a41768f910eca431c7c547958f121cd40388003000a) (ReplayFast.packedGroup 6 0x205c877849706ca138c73c442384de108c0dd81af1e72162c21181bb084e3f3c86f8f608853437c7ae4427835a0be417491dd2295108e137842705f20ba42c88423018e042425d8429006a00dc70d8db923e6058c70e442985d210a225dc2e9239200d4214d1dd00e1108e0f482e908460a5c15c82f909761cd42148725839e474a214c2b9085221bc7a344bb80e212ec01d8035006e383c6dc82870bda0d641164591884e162e17c82e90392474c39a8071006a00dc8e691c888530ba40438039057e37246f38113085112ee8a58071006a37ba213c42704de0be404580fb05d2018404384bb0e6a205c24b84e303d2440c14b82b9053a0e5c85c90c121de0d742c585910e8e3f2a2c8c2f921360f422c5d19f1d09138e03381cf01bd12ee137914b01f60be42719119011612ea271c28701f6022c17c84bb9e8e019c0e78fb8884f0be417481c909761cd48e98269084d12ee0e480fb01160be48a584271f36125c06f806721be3d1a213c0fb05d207a4043806104c64464193832f05721ae435a82971eba1db47b14181831a060410684271dde09bc6eb803500e21cd485c8bee884f3bbc7c78eef05d207a4137836121de1e3c85290ed0e7a0a5c03882b9006e442c71a4181831a083400a818101f604140848591084e382c78c8feb034609bc8dc874721fa3ac472f81631fd9109e2c882e903d20e6c14e826f084506060c6820d04de060216bc73f0ff213320c2cdc9222a38a20c0c18d041a0ba40f48015084e12ec0dc859105ae382c01a80710e6a1cdc8818759053a06040c2815f0262397a16bc1b90b220ba40f482d72216397c088803700e21cd439b91030eb20a740c081a721be3d4225dc015041a063421382e903d2021c030858b08460a741cd8e0b006a01c439a87370e76205c3a187590f06125c9078e5f02be3c640d1809903b611ec2d284bb1fd61ae4271442385d2021c030879d21da43ec87f874b00e201e48758497007600d421185f11c1e411c708458b802a08340c6842705d2162c16b87251e321d1c8618e5e8e8f044401b81a100e21cd439b90b90eb2475c87747258116019c174808700c2071c8858e5f006e01c439a8817092e037c17d8ff109563fba2c5c2e903d2021c030839b053a1e74876911721f643fc3a5914b00e201e487584970076108c2f88f55208e3d5a213c2e903d2162c758839b053a1e7487d914b00e23a2c01a84268b170ba48cf4427a22e372216bc2b905ae461c7a8418d841a00540c687251a86162c2138e79039e040417c82e903d20a2c19382b9052e1e7487f90ef06ba0edc1e844278b16109a3a2c3650289162e13390571dcd109e21381bf1dfd109e174808700c21d142138ee306ca43bc3c990a520d21e0c3a8814b03b6162c77f44278202019417c81c91f36125c06f808b1bae0d94213474582020be417481e90e8a375c3bf81c91dc606a471a80490e8d1dfe3a28dd70202019417c82e903d23e6c24b80df00321d1e1b290ef1f221e3c77390ed050a427a3a2c2e903d2441415c90f3052d1c9617c82e903d2021c0308725018e040408281091a9a36640d7874504c6478c3a5875121da203c14e8297072e0ae41eb83290e0e1aa435a91c28e8b06bc8f18f9a8e4b0be417481e9010e018439287471a9a06bc3a28263064e0cbc15c86b50d720a5c6ce8d990edb43b424f874a8e8b1c943a38d4d035e0ba43a28d37039e019c17c876d1a46068c8cc8fb91aae0a1c441476d835e3b3a3a3c72505d21d1469b81cf00ce0be409987471a4646646ab877f0e4a0ba43a28d370266019c0e787471a4646646ab82f923a61d0414383270572057c8e5474785f2022c86f80df1aae125c1338f9b0376366a099c1cf05f20ba40af8d2b2362044488b8d5704ce010c1a991d30eae04ca3a2c2f905d207a40438061036e47fc8dc876120d2098c87680c1052e0ae419586b50d72367424f8d988e4b0be4174876d0e8e1c943c891991d760584174919920ae098c7248111007a1d1489f80969d77073c17c8ec91e0606bc75d4ec980ca0a1444180df14520b5419586850cbd3aee0e7806505f2435a3c8c0931f991c963a382e9010e01847d5879123321c947428e8b1d9a41143d08ebb1d920104241849d20cd1c9682b811305d2021c7818f6123fe1c9489d90c12161437600c807e9e8f46e474547918126068c8c88e8500923d1a3a3c16505f20ba40f4879104c605ac19382b9052e1e7489c90cf0e8e47147e5d1ff1c511e460e482f905d2474c3a0878123321e24745828502d60c9c71482b923811e060d2816b23751db63b687811f961e443b68fcb1bce06bc0e7806505f23f3486bcfb90516220a863c6830cbd3f360b091909f97073c03282f905d207a404380610116037c24b8fcd04c63f2c0d787512272427e89f82969f9b3f347e7c1af23b13f3603281cf05f23b3e0458fb88f031e048e4879184ce415c6f747819f561e4476787810ec6362a3c0cfcb05d2021c7e68725022644ec0ed92010f013f3613387631ec13f2e3b18fc984ce3c0a767c2e903d20a6c88b82b9052e1e7486791ff1b17099c74547919f560be417481e9010e01843c891b91d0a3b347e490e90ea2030487f9139101e1e0c877829d052e076c1ae8397057216b41e9832d1b161c1c35486b70cf63b3a7e4cecd05f212ac24e8ecf1b16)) (q (ReplayFast.packedGroup 6 0x465414c406d8302029c1068015023209bc17c808b01de03ac0f480ad01620384030806d1c863cd40888037237a073c3b288411e763cac2fa90eb106e1e3c15c872307d23c8c02991a080db0be404580ef016203840e491d30e6a1d5c099803700ee0a44420806d222e3d5c7a3816708963d7a036c03700da072417c808b016203840f085b502f2138c267886f01510a460888773085104ce0e482f9011639b486f8841237239247338e2900721d9403b8e71088a17d4732883700a6152a08cc181014e03bc075820d03d202b40588061002a046478c8e431e6a0e6c0888037053a1e7487d90ff0e4e445c1f38f0304d201dc87584210be207547954119814e08341378181014e03bc05680b1041a005408c8133052200dc3c6839d00a60dfa1cec0b101c2445c051886f1ea10dfe0b3850c852307a43af8e5e826704cc0888037052246e4758429183d201841cd829d0f3a43ec86790ff0e4e01dc89690eb07ce10842f88ec103ab12bc21c41339cbe162c714411983d21d7c7f540a7830202bc1068015014e350c0998eef05f204c46eb80e901ca3bec77181851d2204641b28f82826704cc2c38dd701ca05ac7714133815e38d42c38dd701d2039477d8ee306c2046413387a11dcd0466877879320d2059473c810f0289029e0c0820d002a029c17c811903aa04cc69180e91b32061408c81d50266348c07291bf1a9904ce099816b052104ce0b5816102650a6e277850483ab046417c80e102620a6c0ea82671b32355c07990df1a990a6e027808b05f203848dc8d37039e057c6a680f31b321d944208d9d1b22069e2fa87af106d04c616c910482330be40f480af016204640988d2b2362348c08880e901ca1dc46cc8d4d072e07241e883d706ba1c1c0d390ff21de0616131859082630be405880e1026246443ae82910266073c764829b01ca06146f7429b9bce3bb4781429185220a6c07282670e710a6e13391c685230a4407280f31c350a466f380e91e6904ce8e480e5237904c60b282f903d202c4070813304c60c9c15c82970f3a1d6c8678fcb02220a440d2803d02610a468ff8dc8826702c407091c90f021e247148eed20ae3a2a08cc2f9015e02c4070808b023234ac08881330f2235340798d9903aa46e469b81cf0eca21046ce8d9b1b2217d4875878f216e159c0c541d584c6099c8a18d56834f02cc05880e10f3a20e414b82b9065a1aa435b91c282670be40e490df1aae099c8e991b90eae34dc099818c830b3dfc0c64119808e03847c540a7830208340538119030a07546c081a71a4603946a641d5830a0464053820d0302387c02780e1034e3c148dc81611d61069e89e81611ed10616053820d030202c40b5815f0ed90466053812d041a0604058801502323d340c281d51bcd061600a820d030202c40539117030a355c13387fc830b07a405880e1025a046414d82b9052e1e748678e2103d20a5c3ce90ff025a04647a68161073a0a4208ccf8d0f2a348c3b68d8b0ff9029e10681e9030202b405880e1002a04641bf81851c9621ac72f8f19022203cc7f590571ea2099c02381e900c2010c88f81a705721d5c05390b90e3e122c87583e71fb617c482083e91fc121ae0f4886b02223dd2725c75d022221ac6c0ce0b01ca3c623aece4301ca36e20c2c20d03d200540c080b102320dfc3ae816503091e360f4875e830b392c0c280e91d623fac8dc82670f423d423aec1e90eba3ba43ce878c86ff36041bf8d2a830b07a489e81849c97382c89e8dc8823304647259191222e39640d08fc89cb3099c7244e4b82323e341ce8d8b02ca348a6c5d11702ca099c6ab439d83d21db41ce81e9222e441415c82970f3a433c14c912d1b150e76705839d1b911db60f48d811a6e0e761cd912d22220a7208cc7fd073a3e3408c911723a10e760f4875f0ed904663fe8f8d073a059408c47fd83d236043afc39b06c21ff414e41199e8e1d7c08c91c890df0ae488f47919a5606846a6476d9cbe068478c475f9b0234dc2c5c367236d0e763ca8d2a8303083400a81811dd60e74137858b1ca21db43af8df9006a01c439a87370e7643043a1878323fe026474c815f1e1206bc725477f8d161c523b6c58b1ca209bc775875f1bf200d40d180711e121cd4860815f0efd1d7e1378eeb01f6482c3af458b84de3bac088803700e21cdc3ac858b02611d1e88b8f488b1709bc01b80710e6e1e1c0d28df901f6482c88b80a31e920ae40f29106884f07948a590a9047d0e760c0820d002a35b4213858b05f235b40808eeb073a37e4145832f0e8e1db23bfd1ff1d311db651486b50cbd1d1e0d281a31ca205ac7844725896e10e21cec725073a35b2392c28b1ad9109e00a81811ada0834213858b84ce108a213c1811f3e00546b681011dd60834213858b1e920a1472c458b86c20bbc0f2823f0f2641a48968e9907be0594784442783023e7c106801506c23bac17d8fad084e3d242c583df1e11162e142816506ee197c57c442783720bbc042806103ca08fc85292050ea1108e82b8f48831b04440d34181841a00540c681810846109c6eb826f0b151646084914c8b1700d417c82e900e21cd485c90ef06ca1c9473c442784de108c213858b0e6a452c88b8ee68b1706b417c84bb85d2474a213c0fb01160be4213873522963b9c1439118884f0ba404380612172) (q (ReplayFast.packedGroup 6 0x17d42194ec18bea10c275dc1131c413ac64ac84789d33022425188169d2309a40f282089d1716a42d04e85839a0ec40cb4e798dba1c3a738c1051ccf072406f4e65896e10f272fc6b9095e1382438c87110bd39662e385e688ff11fc23e8db49ca31abc725c73110cd10a6214842a8e13041c07c8dba8c27126c224870908610ffe1ff87150c2610e2724c4490861390e30e82609c6b023c17f80de9c5319748374d3d821e044c6d34d379a7a191469b4e2180be433270fc059006138762ea8e1b8df21b42708c2e103ce0aec14b4e0f81ba032c705c25b1bdf007403f4d57839604840ae478989661e224ffc1b121a2052a198c1cd07620bfc1e843298662032419449f9852619a47d149f1a05e1c424f1c5c50bc527462fd89ab902620624acc4f70add228e08d81968ed719a4387432391460c8c4fc857f13a2156c3b5492b89e2141247dc55b0f5d1e261fd84388ed71e243b586c70a09201e36387048f130c8c4fc878911f60ee449583830e0a1bbc4ac48058bc21e9e40e88308f13201c4028407025a10544f187890106021c10382c70f4e1edc40e8355133f1b042f3498d8dda1c12403c5070d8e1dae191870513f10c8e191876b0a7a141c277898d0a8626aa3d7c4f10a0d1dae3b588611aad1e6e235818c8ed71e6c4f1882f0ed61d944f8476b8f5e201c4518581133e11ac3b5856c937f1bfc31b476b8ed627fc042808909d213c427789bf135615ae2c9856a8f370c8c3cd899f114615ec6e489be9bcf13c42854dd787820e8a6e4c4f1082a142a6cec22106b5366e0ab8d998df614ea691c33b1a45362e37d837a9b0313bc2844d6d89de141a6abc76b13fe353636a87008ffb0cec1ad479d88d615ca281c55d0a090c8e191879d137e13c43b589ff0daa140c282853d0e01140e4518581133e15fc4e883230f3a26fc278876b13fe1b54281840f131a1c042a189ab031a14cc24285b982be16e2191c8a30b02267c3ce89bf09e20224041808710c21e943de882f064623ec16381ff0ffa11ac4f887650c9e278c2e18d43882a17ba695c4d50b81348e37d815706f51936334864c93eb173432d496f88d615b2437c4070a0921ae17f83d6907317442e78030906f13c42b647718d8a17ba191c085010e0edc1dc877086370c6c19147738d1a037a3b5c77313a21dac3c0c55d0b6d1dae451876b0ee6274426a8581133d1dae3b5879d137e1e04402c79b133d1e3618882c48f0311ac2b8878d0ad91dae3b587810d8e1ff62b687af937e1e762bd88a28f0327c44fa877313a2021404480870e321c541de8665060e1934350883509621f3c3e285bd0746074c4b783e506221e023b5c76b0e321c5425a83070d411e6e2c088a28f2b1eac1634791880e12323c6c6c70e3207341d481308f1304fc4954781876e23ea3b9c57f11451dc64b7892b074b0cdc1d247658112021c3b2476d90c620c23b5c6e913f21bd41c589588ecb171c327476385fe0ec4886476180c21f7c87190a521d2002c120475f8112129440b475d811603e406f475b8bf620ac3aa475980a602921e3c39b078d1d5e23a84790e8f0fd424a4741836e06ec0dc8eb48e731d0c3ec4723885a1c268c080748c33017c28e885520d605322c3c03d00be03942c3884b0b1743043a045878352025a2b3c5d30cb5152e01d8445085a10a68c0807288470bec35b84b10d410e760e58121032d0dfe1439140867b0d8c0a242998d6a0cb2148c127067a065a106c101009a3e2a0d3c1bd06ce05120c6c4f70ad9062608d8181838a065a04dc0e90082120c04d4131832e066c094856c825f20143b441198e6a01d2088c5db2239029e30986190da101b637a871480870ffc1fe86d0806f021c175839b0f35005600a820d03020384058806d008635b407580ef01c63c247d48df90e123bac870803705f21ae47df403784d20794728803702223e7c1a98361047e481c3c7404380da060400a80431e1203940988df8808705ac106818100da010c6fc80e91f52046477580af0162005472881a5014e0be40e48423022207940c687570ed642e40c491af047d04661339164814f01b477580431bf239440d2803d030202c4106801522923e7c0888367225a1d843b38759214a04bc11f834f03c607947a4828500960b54115404382d60054106806d034e3bac72881190ec63d24021835303ca05948828e990572029c8ff41a784ce1d1a08ccf9f1ca2059488b91051d323d2415c912d03ca010c1a980a784121e2c3b3406d830202bc05880e1041a005405380eb01de038c0368ee31df6375c08c87091c690466137808b006e046417c81c91082474c77a873500ee11142258ef31dfa1ae424585b509b90466777803703d2046473c836121de1e3c85290ed0e7a0a5c03b82b90146059c0298efd08a23bca08cc367021e43bc857814480db060405380e301de03ac05880e1041a00540368de71c36046413791de830b202c2d0413384de43ba08cc1191c160be40c28db90232382c0e482f9006e474c39a807723920be40b38e1d08a2112c35c8e0f1c220cb482482b90be220da08cc26f0f1901b60c080a701de03ac070820d002a022c036804f04de046417c87091e6a46f40e7876510823cec0d38f2a823301b40c080a701d608340f480b102321d7c78c411983d2442c15c82970f3a433c87f90ef02be) (ReplayFast.packedGroup 6 0x3e4e2a88f92808f011c8d9502585fa40928cac62b0871464e23a847309e20fd428551918bea1c823cac765040e1e521d2c085010e0e923cac7951069463e1a18378a3170bdc12f47db8fb60004006842881cb0bdc07d80e4a30f097c18282f70d7545ee0f5825ca2f30d94776516f81da1c828b5c3e9007609bc1b280770e6a1f5c85c842d017e0912889d113048945a68558072a2cb1b3c1be5133809644ca84bc279212d3e0e1f8817c8e4712d418086570d411c8639187209ddb0794133823e9dcb07a47c14e3d9c7a3bc26eccdd91dda3b9268ac6e30db21b7c68a5163821204142df4c93991e458c6494c8f8cd619a4647515d817e02f411f90af0295453e0f282ef047d453614382cb0bda45260f6822ea28713c42b751418da245f489ec5d70061424e36a90930e1944ee1f9903ca25f1824392507783e641da896c2ef06c242fa517c0eb00e108162ec84690cb508068968201145e081451942018402080c524512d942e289c1038a188d3f07ac130469d8d3a037434f49d18b8a278c33589d0a2471b143658281211a0bdc12d511f80a6028a88ec01f086d3f2e2fa8fcaa0cf07948335119874e418a88bd12922723b8a88ac35d066144468358432a21b245421289289bb306a40d08dd8a20f06fc880c51d028d039616c8326813306a40728098a1fb034c01083a9032d353e365850a9a9713bc2854d499a92353c2208d4aa1e7035406282cd065943ae1498ffaa1c319ac2fc50d78cd60f0c73c50d181da09b417188171c421cd40018070a19b07a485050c38c62107284fc2e921d5109e13484269dd31bec7745087802210ca833c2651fd53c9637a909e9e433c842248f24a03f1f74871906921d200240a34f958d961b1429b4ee18c8218fc2e585ee9daf17142f04ebb85de45a274ac00d086537566ea8ee1034a37926eac1a9034237526b3d0c1028934fe235865a9a530d9c17789fe9a4f0f048434d1b836e3aea68ccd191a52345c0d18d269a33346468d81a51a7d34660d481a11a31260610385e88efb157c3be472380260014391477d93021df4035806900ce01946d18ed51f2a40441b28449210225024c0c06b00ce3a544c088d10a72233429f88ca93031df4382806700d614e406b80d50dd61bbc37486350d4a26046b38ed708a6264c4c5866b133126064a38981088e430a768c6ef20cd3a563be806b00d2019c29c90cd203e3e247688e94a19b019c035853900ca09bc6cb8d67088e26022a5c3e90a953e4e3768f92a03f01ac0348065088e114c6b0501d8626256a7c9c06b00ce13bc29b4d6780d6019c0328da31a7614546cb477d8abe01ac034806700ca14e43be8da31a76359c6cb83650a2a42044a3477d8abe1df43824f6f9f2a145474a4ed780d6019c80f90150a2a3b5a768c51513011df62af806700d614e406b80c50dd61bbc374877d1ede18d4272901d1da2255a7b7c8cd1196230c46b842521851df606b80c500d209bc13b8f930efa3dba0a6c247215e053280ec5f101ae0354062806b00d213943528f93201a17d480e4ed180d2019c76850c380d601a40338ec706ca3e22858c7cf10f5427e034806707960d0c1c0506780d2019c19d837c846308c41dc822ea08b09bc6bd477b8dc61dec841502f8712232a768cf9306ca3b427f8c01d04b13fbe39d87dd089210ac7f6c00700e53fae17190a08e431c841204fe18d961b3c0fe4fdb856e0edc1584fcf87d2110c2154fcd83ca3f2e17882409cdf39bc3fb47d58faa1fb27e4c1f108713efe2e986629f7318447674fad87ea11c27d5c6f50e2d3e8e84682589f3f15a40c74f91836e044c0a64f8f80be06fc3a84f8d88061b427c5c0c501860fd402b80309f070ba41234f7f80ae10727bdc1bd02993dd60ef85bc9ed30e7429a4f098a9e3bfc2dd815f1e113d8e3ab84909ec301a412d802701bd1a263448f5f8de21c527aec4ef0df61b427abc5c70bc114ee0ab86fb09ee15b43c4853a8817102c2f04f5589e216d42b781890f5d3d460e48e349e9b19a4402c5c7100a19227a4c6670b9219227a3c55d0f5d35d6048808f1ae93cee40e88469e73157c3824f358c8a3dc2795ceb71e470d947bd489d8aee227278cc4c10d5915562aa898c9e1313bc37985349e0b40b43874f038b0215ec4cd4dc39bba37841cd8dc28f73207c3dc4eff8a9e35b26e1c08b011a370c6f04e3b8122022c26a84909c5f171c2f14e2d852637760478e2d1bba068c0d28e3a9bbb38b4045808f1b5e06846ee4e258122023427885729b8738bc1b38e251cea06a46e14efd916a15ec4e34eef89de3b6e2a985068c0318043684e2f8116023476c8e2b035237324a6c0cd004a05744a68e2f1db615ec7774efb905a1f02777d079116938be01280cd1c5e057276dd079138d38b6045808f011a373c76d81a91c5925a61df83c112d13986048808f218d3786045808d1ba337846e84e3d9cc206947064de19dde38f40d28de09ba3374476e494d804a03340ae8e2f129a0e2c2bd888a9deb1394248494d87162532779cef11e3a068c7064e2f812202348904dd19c5e06a46e84eef8342068c6d94eed834a37aa775c2fd03e6096a35fd0ab02891af617b81eb04f2096a28fc6bd0d7e147a774c15709de14d2773c1f903f61b42771c08705c21d42767c1eb04fa096a766c06103ca1c7a764c4a507da))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4293ed27d07524aba958c04f01f6028a664c5930b123322957d2ad19c215ec55752ad8aee15fc55147a78d961b1c3d352ab872a2b5a952cbb70aee2f0a93ec39107521d5c523523581ba48d27aec38b17f9291e7ae8a470af62ed27aec5770afe2912657cc330aee309a418d0350e011ede1a18f5c8f4f09543104757876e1d5a3b6c59319851d5e23a85bd254a1d5a2f3c7b7103a0d5495185e6880713c495743a98eda100c1d4876d09e210542858831076e1e9c950483187521db41db8830967b15fc4584831906215fc1c78631145920c620a84f10a161e9c1c7863116610ea63b68b3d072213c420a85050a7a188c2858457076e1e9c1d4857f14964224430882f24da4ab21d4cbc510621724430882f24da19245e6866507512cf6278856f07224ac2418d08917891e9e26a85bd221612523b6c4f10ade0edc3b68caf255620c422b8a3b040e171c3d3866507522b0c338927c90630edc3b684f10ade32bc955857f167a4aa45ae82070b8e115c95b88312566192295bc5c7103a178a95ac13d00614ace2bf8665075233f43388cf1071e18ac59852ab956e16042bf8cb1255233b2939c383169d32be65792a9254132be5288b3da54e32ba3b6c3b707221db240fc6f70da11db6278856f25622cf45248a3f24e6294c955881f0a8a1db2955d27314a614f43b65273a4aa470a3b6ca490b8e115c6a6876d10c2292c40d85e30c56080259ec4f10ade4ac42bf92ab167a207e27892470a0a105c2db84f10a0a101c2e3856f24ae024422b8921170e46341a48f571032207c41288670c9219941d48bcd24e635348a085430dee2e9a59ec55d167a4acc5e6925524314ace29e85c708ae1db46a68bc510c2206c2f182030c562b6a958d2a725354abe28287af1eff0fd47bf52ad8716294c92a8a3ca5572f0c954c4d50f014a9e9528473005e008c00f855d23194a962568780a547101c096850aa5432f2c2bf8a50a53f32bc547857d155d32be2c0857f195d32ae655857d0afe2a1a655ccab0b022a9a94ec6f922814a6e94d8b990b02291a94dc57d0afe290294ccb9b0b02292294bc4f100b2015428550a38ce249b48518e78a10b0edc842529586860eca3b6c76d24d9100e1db8402a51715dc54f4475895a11d23abc47925161d5a949c6710dba1c328c7c251231d4a461c78b26a51f0e5456c528d872a2b9a23ac4d508e94a2e00f91d4a513007484747a78c921e9c71752878722299a942c867105617e21d4c71b0e2a1b1c1d4856ea507172433891eaa5030d0c93fc6f906f949f655d927b8c56492a93cc6fb02ae14d293bc4d50b7949d626a85b6863b0c9418e80dea4e72f343388bc4a4e31ba438a526f8972199435d40ab80a202aa7c6c4011f19421606590848807100c9378472880700bc00f8402a4df037406591f70c620c9a936c5c90ce21922935c109064d49a625a80dea31f1be48c7508581ba42148fb440388060fd42f7863104551ee63dc8354a38b4714933c391249d49961c18c3aa4a30e449285263a4962942930ccf707222f1a92fc4030bb949761c18c10a4b70e3c58b5259872a2b528fbc4ad23ed495e27f81950add49561e592538dea1c6290ed21d17c549461c78b30a49f0e0c533524d870630ba572cae507122de2925c38f1459492618386baa48f1214256850509e613c423c52458de61b42921c6eb0c4149060658478a47f1aec190863ca47b12b42db523b8eda3d2291cc479095a125291bc1372311476e1c891daa46b036c1ec518d8122141428383f5231932f62c68cbca4670fd49175231906220747ab522f8abe14128f9c1890b7546c68f991b0a45b07341eb522b871e2ce2914c6e107861c3a913c38b16d948961e58faaa4471bb4298522184ce17ea90fc6f10c4148761e18b74a437041c272521987162dba90bc8450d5948462c99210a42b1b74335870ca423109480a4afb871e0e0c57d520f871e0e0c57f520b871e28a2648c6690ce23242904c2ef2339481e018834b240b13ec368520389f6056c6cc5201870630ca8fec383184d2be61c18af8a3f70e0c61051f9871e0e4459b51f7896a1aea7c1cf8302f547ce1c88961870625828f7c2cd0d7547ae21285f88ca3172433886508c9f20c432751e3878231ba64acd4d0e021b645d94c8f991e32528efc4370c4114860a18520a3bb19a484a51db8706310a8ecc64d0cd220b443c870ea3af0e2c5b851d3844e17ba8e8c3911a2147361ca8ae2a39719ac73c51c98ac216da8e3c38f165927fe02f89fe8edb1db484451c594a2470e1c58a3ca38307cc17e82b6a37f1ba438c486390c61c028dec38b16e946ee5bb838b17c946d60e281e0a24b449438751b387222afa8d8c933235f0e2c48251a387162dea8d0cb6707162e421ffc52907fd00de0dc8036a33f09bc8cf516b888a45aa870c6dd21c13fbe0778feea33b09bc8ce4e8b893a3a2a309c0ef0c253ba62a98ee88c3306fc30c43c785d60f1a8cdc2e323453e7e0dd8f9e9d2300e47484ec189523b028a6c0e923f9397e0848e5e9ce30be4738437f82120dfa19ec1bd067915ae275856a852b0bac14a4865894a219242ec4a110b9216e0e0885a90af0bb442b485580c62152899c27b2265026602c914c807b00f404c4e43860a390a8ccc0fd0149212e02f884a8e9b04043a651238c0a448a88cc2ff2231) (ReplayFast.packedGroup 6 0xdf44ea862d0c661b3c19989cf139626146cc85c5134e1b8c21285190eaa20ac2fc90e10cca49c44ef537f86ca3b0e9bb88d101ae0314035806700ca18d49bf898509ca3b0c69a84530abe3b129bfd37711a2261431689cf084a4df67c989a6a6f7147421453799a9e17ba9bbc395071e0e244ec89211da2253a9bac3011dce3f6a4e8c6dd13a13fbe24d8fee878f06e41e3519b86ca466a9b9c6ef2055431617990c49a53018469450c980be432214cc2fb0531407e02f901ea6e30d848a750cb8bea432c7e5536f889e00ec039483f8f261cec0388005048110a67f7844920d220fc008800308514db60428d1aa6d71ba438a8307237d4da640d85e8a6cf1bc434d8716a6cb1ba481553638aba141a9b0c31107c91dce345877290e321c46a6535f8cba4094310535d81160244249535b811a02442b95359a45a0dea9abc15b0a694d56946931aa6a7053c1be53078d8e1b240955219a62246c278ed3071f6a0f8c78e4b3f967e48629a8d22d06ed4d3e36686c506f54d362e88213258b09240fe4ce182a60f5a30dc61b0da133269818172998333246608ce09a2b1bec9624afd9a2a2bf2994c395072215f456a5291872a4ca292dd25b17452efe9488bbe845708ac0f5908a9c3b0cec70e534b8526375a9a4c29305854d1e99e91f6a68b105424a5339882613cc28552058d0219727a5c6f724092d3e1c48b4e9bf7024499c4df19be23e7470382bf1e9d37c66f882bb058237ea6f8cdf1057a3d2a5a2c3c307822d129a1c0c3019e0c9a99ec0dd26794d0617a82fb0cb944c606c9130a67f0be4193533d81960c9a8a6c04122994cee0f682b4a6730fd401842978c8a0a5a200c40108e14cde2ae850ca66b1b2c2f75333966a0e3c5ed5331860e1a9a7ddc51d1a3531e663c83bf18a92bfe1ca838b15fd35de6bb8fbb088a3f02997c3c118b54cb637c928d0da12fae1e08beaa6570e3c588532987222b4a993c3f31f912c1657f83bf16092ba61e18ae8a64b2ec41c78b1ca6473ed47a982bb1f414c861be931f824a1b4298ec0c9018e0f5a98dc6fb24094c661c88ac4a62f198434382aea62b15742e05313867e0d0401849f18daa35341de89f0a51b0d14946531180d20354667530f8d764aae06480cb0d4d4a361a38030a1a30184868525187224aaa660c58d19812f2e9288bca96774a341c8838f1675420e275859321054c360ab92790a7213e421c51258d9e0de21d1c3c1224a0e8a5f6c3c107862fb2617cc631ff630ba985d2330e014c262609020a60f0f741ef8f128fb7018c3ed530587860f045fd411d823a047c368530383920f5a946d28d17d1483e9078ae697972f2c1ca8ada806f07a401b53018782472a667c06701a60f5c1bb4afd8dae333a572d2b715fa2b9295bc391256d4bfe27e8472a5fb1b5436c8cd4a5f7201c28352f98192031c1ec51f9a3f22f8297bc3f3087519262e38648a5eb0be41ec52f387160e445ba4e518cd239446a652f189721ac28f5c66723d5485e40d9216a5df258449952cda59a0b22976d0a713c54bae26b84cf01bd475e1c891d6a5d3119c01847b9840e1ee472c52e78dee1b4489ec5d522794b969598030a5c72e9c2a18b86a5c3103c28552df80b21074017822ea5bb050c1bb52db8422087c01852d987162bc28d1c39123454b5e5f4838318a9422e37d908aa5ab0e445e15265a4ca2f2a913c391244d497692e8ba2a49b49345df5231a4624b3a88bc2e1222d4b4e38090351c5d3c167828842a16342c41f24cbf8b12163465f52d18abe141a967c5c70c954b363d58822985b0e0c61652cb808610fa3e6c7310f994b261c58c38a58f0e5457652c589f21b423c8c4570f214b0e3349228a5830e0c61852bf86221aba95ec8131085386e2e58e1aa56f0e2c1ca8ad0a54f174410985ee8a6341bc298504b82be412a945c39115fb0e0c57e4ef58116024406180d11de949f6032806702f5498626c8490a473019c0328178a4671b5436d86d71895130e26184c51701488e2a08b82a4171724333864a974b2e945e0858517652e962c6858917493c7e27792449e373c6c7fa85b11e3d3c6e2d585a91e35471e78e8ff30b5a3fda1a5c349069600c28d9c5d103f9461e262902695fb0e3c57e5141a472124a842c3f508e532b61a485d10da11eee37c87ba978f13a42824b3f8722499255cc5930e191d5e4c08f3b204d1c0e0188349228111de2bf857d15150eae1fa847687530eac3ab83ab07521c0c5dd8577178d2a561db8b3e8e070eac3818391255d28de2bf928a87570eac278856f25524a9a1d5c3ab146e0ea494d84750afe18d49054a37875228dc540ca4d0afe2f1a51bc3ab09e20ea41db927d195a2aac55a8a37040e157c54086290f122ae49118635152a08b429f84251eb132b62bf8635238d11d6656858115550eae1d49261075615fc8d943ab8afe29321d4c3a90756156c2db84ad248e11d423984f107ea14121d5c3ab0e060ea265ec58919791c0e8428479080248ca1d5c3a909e248cc1d5908508e50eae1d48629075213c42b792b7082e121493e83ad07560edc0c992570f12488c95e86c50dde057431a8703045a461c3d781fd1f1646d403f817aa57b3ce41d452bb870630f295cc6ef1e71488e2a89222a56f13c4917527d89e2105491743a987521d5c93e46c18d820d52959c6f90bae)) (q (ReplayFast.packedGroup 6 0x4f869ef87a11b754f7e9ee8d1721aa03fc98253dd81ea0bc413693db889246429c5c48527154d6e0b28da4a2330b8c850906703d236ac88c8daea337466c6d25159801a0b9c35580f50936018c3a991590ff24d6a9ecc27b22e53b0e6d882e701ea098c22491911b5a1aac24d827d1b5600e403a873f0ff23b0c9adc57d09994c161f18da8a5d336d4106924387c636c290cd05723a3099c6d5519585e6127c21b84390a1e14ac2f88dbf1b7a1c2c0e0867d1d16202c41d517f8bea0fa42548432a2bf143c8ca8dbf09ca12ac38581c122bd181e24f80ef04ee1aac16b80788c03181c30050038efe037a6c7d17f1b1e1124801517f888211146cf4ca18af63282737d1d117a931d663a83bf189539b662283bf18e12fce1e183c117e52fd61e183c117e92d4e29485250da12d165a28b51077e2d4a63cd30518f1120629786d088fb11f473684811b7511f6241847d1b7138b60778e6f1c593efe28a814a9e07007c21c4e37821e4322719c39115b91fd623e8e2d0c8a1fd43f5845c9c5b11f490c4df9809a01fa6eec4ab10d9376e2e9924298bf049c0cb4beb87862faa4ddcc5f077e308a460c3911181207e277881e9123158c4dd85791121257e1c5895e91e30e444784911872224426e7cf03113122f66a786cb26b5220e44188bd1c5a376a47ec8ad11fa37720c1c2930122022c047808d012a37e46e78459030625c26eccdd91c6d26ee2bf857b1e0638ec4dd4ddb91be474c46a499d882a4d724cdcddb133a15dc4cd4ddb8af215f44dd4dd58d9619826b4c3b9064d35562bc89c69a4302440478fbe834b06946ed4d1d9baa38ca671cce31aaa347415d8d209aab0af415f8d549ab7033c06683d0939b27342bb89bc9aa7030c86e4d37811e02341e592949a5f34dc6974d4f8122023c3304d1f9ab619146b4497590aa45fc7cf48fd91fa280c149897499c7347c6a982c11ad53186278850b027a15b409b92e8954b10546a78d4294db1b644184a6b89fa15b2418c8311ead16be2d78c610afe29aa2d7c57b0aee29b22d3caa50afe338a273c5a70b5e139a9ebc40f08ce124a8e9c08f0122483266ec41b23a52aae2e882151a8528de51b8aab0af633729eac6211f66196a9e9c9e30bf607fc11b828c88cb119432d4b83975e13145c153d1870630229e7c1e504d2090a853d0a70bc14f3639a80708fa71f5c3e953cb89161d629e4c1dd0b754f1e1c88918a78b136c9e1c1df0b810e0637c8380a783174c32e53bf8c424efc1b486d0a77f0c0c7d153bd8796463a9ddcee7056147d600e91f4a77310542825355a6aa00c294ed28d253948de2788343032a48da9dbc4ef276b1bec0ab85368fab0fac22e87d508194ece77f854f2763015c28253af878a0ce41cf52058ba648129d6c6b50e45047e08d811f0add4eae33586dd09cd37361b093aa834306a40d08dcca7570bbc12251258d8e44929d4c27b03d60dbc9d3c30304b146462549190a7470c0415b4edf895e10f2723c5b7020e16ea6e9cdd3034a06846f14dd39ba606a476f4e339c6636da715ce2b1b5938de6de8e370346391a719ce41034638ca71cc4a9274538ae71581a31c714e966da8dad1b6e12a40f293a387d2110c86553a193da24041038936a73f19144c8538f80724e3a9cec03900e54e6e136883e9a633a9c698844b1d414e66014841ca72f044c0a353959dce0aba9c9c60b04b54e462b1819887f30fe420e4e77836639da9c7c27300e14e36092815ca71712b4842538988ae15b29c3c1972707006c9c143a186720e829c2c49f0952384a9c1c02d0839471e52e857914b127561b289d49e373c6c8e3538183e60bf412c537f85ee0cba9bec4b307f610fa9bbc00d002642829b4c4ab0cfd4bbe182825ea47b48f42b6527d87160e445b452198932132a02cc05904653cee3568f3b0bc1483e41885e8a3db40a428251afa3ee1a1432d5185905621e28b7c46f0ad9455e8e590f113c5418602c8dfa9ee70b8c8b74ecda41e0e3c1c48b7a97b731241c18bda9d8703d48c24eb780ba455a667c1eb04b104ce1b28132967b129c7e749f1893614547e749d9811e0bf406f496189420fb421541fb85660abc0fd865a8b1706fc8f6403d807a162c425477d8b9a1972071c77d01c625823bec3910ef9272e341865c81c7038c4d7c55f20bd269e11d85fe8efb14642bf88848ddb03b403a40e381c61bb4034806707221df41c5837d12091df606a8069071624141a18cce81c71bb4071806900ce4bbc90c834306f9038e2af877c806b038c01a91668efb034c062806700ca07840bd46eda0c21bb429e927c8ddb2764376877d12c32cf428c46ed93b214644e589610dd21bbc37689a7070624524b0c933135e1bec4b049cb93b2146428789f11266272c37a896093e314642c686e90dde24e41c1896493b30e444f88519235e1bec37a89d9122927c6034806707220e2c48286f506ee27c449c4e8d8952079486549df866e0e824ecc58d127127561b18f72939f01ac03480671d6e3a342fa8eae939728442c689ae934f251c2c68964930b1b34362837c823300e47668118929f278c81a90889243101c9b448d1827e05ca28cc51900ce019483081728a3314644ec8391027e248228ccec326fa14643be806b00d21474289855f1f0d14663be937711a201ac03480671d864dfc4a786ef0c6a) (q (ReplayFast.packedGroup 6 0x474603280ff1ea236bc86a8dab1b020a2c6d882e903ca098c11b81c9289e08fc3c790ed1c22190ca288dc10c8a36e47d9906f09ee0fec0b281710a65360603280ff039243546d5823702e237e403f8dbd0032007c06f8267060e37049d28d81086d03d607a8dad0506184470740f5896636e42578dbb092e019407f81c928a2370407a8db10e9a08341458e9923a103d617880ff21aa36e40448dbf1b7609ac07a8dab03ca08dc0b2944f1b4a08fc8528f8ea8a30c1c89784b70052037aa27cdad06ca4d6a8cacdc10d56127c07a85f105be037428791951b4a017c0de944b1b5a0bf46d78ee3101e19f4a26c70b1b7d512e0de805f06ce053487490f921fe003c123414d8012002c0a65195886a46527f5c08703d2419c7f58dab04c609b49098d169f23091c8578f90a89306c40d994479b4a51161b78db2a63f0dbc0ae8123263d510e0f382e904d20902a1fc109287a36ea854d0a900e950ee0848dbb287a03840808d17020a36a4a1d8dad036200e404380cb0192510c6db943f04b60984131835d00e221b439a82eb218236cc0a5836906e2143c9655443820a36a40808d17021236ec0708429288314746df543f805e032c21c543d893a36faa1dc1b105d246728d6c2e1057646b489454058a1e1474a025439837e06d46d28da902ca502468b5203860600ac09392030da24c6c37b8260a40700b401583030c2a09843929202a86f4304a1a835d06de052c6d254358c161e62a19cf911b49413e24e904ea85b190c15b51d182e236d4247847f1b7a2c1e2268b06a2f3143c17891d10f4245e46d551d18f2641a41b2814a9fdf098c081921323a13a6602591d08fd3098c86a807f1b56007c3c182671b591e0e3088e0f0871151e032810101bd076e3f48dbf0a8e14446de81671b5206d485c836b06ba017407083df1b660dbc6d6826f00f21cec39f87830ff2076c40b800b047d076e0da80e10196031c06291771b7616b40ed858109911fa66df85470a2236f40b38fee8a8f36fc1b5805d01c250cc2a384491b761c240848da90fd236c40da8db901123a64a1682e3283636caa19cdbf101a1f5c2d281df1b5206d42ce8563286610ac4b083e91b7236d481f85bca867077c7f7cda9089250ca3f4c7e9101a0dac0658547088a11246da8dbb07ea042481f848509ba1acc6d8856308e61aa46e0864310b60b9c6d9867906de17d46d6454782ae151c6d48fef286736ec08492429fdf16b463f45478e12059c2248dbd0b5214447f788030a8d50c62f693f4a85f04246dd81051b5203846da847f26de113c39f87f9099216b46df542d83660b9440b542b9b6209dc0708a2f271e00cc0028dab27d217b47f58dad03d609f41185181a30201e2a14c08705d643a2a12cdc1284312ac6df436b86d6345c05980bf092e055c1ae94211b76126c24c849f1b6e36e46e091ab26fa36d42f8861d26de36b439a826f21720912a10c36b1a2e02cc05f849702ae509c889c35d23563b7c21b8db50be21be4021803b06da36b41379112a2ef0b8c1748db122ee36ba1b5c15702ca50846dd941d1b660dac1b99425284f45746db5425808640f2a10c1572841508e7d98db8a843126c24c849f1b6e36e46e0860926f9507e11f90a900f150761ef8da89c3f45f470f541580d24e3c0388dab006607ac01d803122fa36d2974d2e9248650546df541b86de36b2a0ac20d08fe03cc24c85ad09921fdc8719414a827504c6df541985be0b8417182e71b5e36b46e081f305064e4aa0bd3f31b524ba622092e8a7f70b8c07a84b51b7e36e49fd9304a82b2584a09c51d0a223694a08c1691b794fee044849b00c64fcc9fd90e321d206fc9ad5409a7e6018c6d880f504e600e403a87350fae42e4a048dad05c607949ee823f1b820d7425a8dbf1b723a644b081bf0376143c6d28d571b4d50269f98db101ea09cc01c80750e7e1fe439e87b10e6a1f5ca0485f12816370425a8dbf1b72258428e940f8a223694a06c1671b79502e6d8827301ea0b9c76186ab1dd60c5c15d8daea813125c07a915b1b7212d46e086ab0b1f163c266540582ba36926f7cdef019600bc3088438a80707ac13d825aa2bb129c6df4acb87ba36ca4f8cacb1b5a03fc0b88df91b7a36d4171826b06ca45746d587a11b7627c43ee87df20d242940a4800f047d45761b281e51dda45743cb87e11f9d2b2e18590871b82107c182860b05063bac76781711b5e36ac16e8dbd02ca0aec6d282710a2a14e45655087a2b205946d294051b62421c6d6828322b205946d294051b62421c6d681711b7a12a407f8df91b6a3f3c3ee906928060d741b18db306063fc2a03c39707b5421e17384a904ca17d41b282450f261e5c83487e1210e0522a02d159095208346da81711b7a3f3c3ee87df20d24294a028dad05e217d41b28247001e0522a02c0ff28060d749445403829650060df8dbea7ff190c7088daea7fb36b490c93a4a7f725848acd35b0a2a45629fcc0ef00e94fde1728db2a7eb07ac11853f38892111c68b915982e236f22c7c449095220f421891590b1e36fa7f8cff100fd4a2613f928900fd4fc60a9837aa7df0b3489853eda0ee0edc8e053eb87d637e46da50cd810e43329f4c1b51b7d4f9e40b90a10e6a001451753e5810e02246d78db9095a38d29f1c245217e42e400093cc84cb09941368dab1a2e) (ReplayFast.packedGroup 6 0x4672880c0111b5a1d9c852826f002236b41b381ad01b23aec8a790ef01da36ac85dcdaf1b620dfe165837e9c0742ac03c432b8e6a01e20a3c2b708f20e5c7014011865643040088db3028e5072705c0db018e13920a3c1c711ee1ada056c0f101da01be6d480f51a2d004619590c1002201bc0d681cf039a382c6d28d3d1b6e02b40a38dc128d2390a705c1ad039e07346d28d3d220236fa195c7351c160cac68b4e0b80de0a0413e8db11b5637be076938e802301bc13e806f1b560044a2a46b7838e071435b40118656345c01c835d002203b4038873521822b2c3a4c1cf039a1adea3f8da4865701bc07a827f02b3490c6d44113887a36da037c11302b2345c0a9806e82b3056408981c71b5203ac02e8dbf0396369c0e78db3002206b406380d900e21cd487d91030e9209649c081e31b5e0f84a1482951b6212ac24e82b90656370435b8dba8e93054c08941598226036406980cd007200ec6d58db503d6096c12c86f906da056470f4113822601bc3a48dc11b4a031c06c8def1b6e44442f88e0a9bdf03646f78a1d8c22096a3a4d393018e007403f81139b4a345c08994771b49044e6d481c91b6636fc0e28da701b2287412d8259272617c41ae8dc1217612ac17987670226203c0768748943b36a40e48db3038a369c00881f503e636bc1d9839b03ba2c042bf8a1c9fe300e46d54b3d81b6031c88e807e80df031c06c8ff0802306b406380d904c601bc6d281cf038e36cc6df8da900224fbc12f81691b7a51cc2d58dc109561c2c6fc86111b6a2cf46db53ef80de054c6d2406f84c64fbc0378010a7df098c06c8259003a031c03f801080df01bc2f882630c1618446e08db7222312a40638df91b6a0d7407a8da927de36ec88889f11b654fbe25483e901e61104a41842d1b661f740e690691a7a0c3e2c58dbe80df098c06380d91c15004606c8d1700223b3ca2e40119a2e01740d680c701b217c430586110c1e37046db84a9002236940e781cb038e36cc6d38dbf1b520bcc385808501d6152c3a587511b6a43b4407867d0d5201bc12c938103c636bc14a82b9061e0cac6d8406f81a6033412a827506da056470f8daa8023182c6e086111b6e12a468b806f002236fa037cd1701b209640f5945c802336dc28e8dc10be206b41ae814b0ed21f8413c843300de003400890c905ce0bb46d893ef1b5d4e4e06c9392a90b41ac0a5547ba8ee36a2a39c0d902a6182c12f4b3d8a222cf42d090c590161f723a4d0c51b6109e628e8430815b098c05681c90e9236a2056c2831b66098c68b8279000200240568071067b1cd4860833c84f3345c6d982f328ee36a40e28da71b7e12aca3980391b5609e408980ed1b6151ce6df84ab05e6098c02f81ad213a377607694548e9307346d380850506345ca3987491bba51ea3a4cdbf095607346d380851a7a06b406d80d91a2e03aca398fbb0e9236daa41c1ad05e612a4a209481a03e27fc043800d1b5e10cc2f88eeaa8ff42ec6d3547d85960caaa3dc1eb1b5551e698d8436a8ef074ca3ac14302e5044e0898085035a0d8c864547381b6031c06982ed05e636bc6d98f51039e05ca3a4c08526da1d24287803b28e346ac6da546fa1424f3640b8005279937760e48da91bba36faa36d4411b4951ae03f8d16a8d3182c287802f28ce51046db5467896e10faa32c0f51b52518e1b7946187be36caa2fc6bd28bb09d46d54851820a2142a2dc56928b3062c2c0845aa8a7098c141828104fa182c68b8db11b5600e4a298db708924fe439a91030fae5164a049304a8b336c418286a10c8638446d787990e4636e44b094411b4a515e1b78acaa8a700e430584b9096e411ca298db50c86113c9fc873522061f447088daf0e4636e423e849907d61172a2ac2811b61514e18284b70d4147461418782a36f27c46d9849b1a3636b418185f1236e0a0c70551b781ea46dc6d44d1b81ea36a4079806523a217c42fa8dc125d236e468d91b78202490a68dc4b501220c1c06f8dbf039a14746d38085236e346c6d782e3275a36c28e8c1e501ea36a40d891d10485513e4f88db301ea36a40d8944f1b5a514c8e8d1d10f25514e77682df05c636c4a28c28b0b21513e14191118606040c07a8da903620f5403f91111b694e964f88db301ea36a40d8826304ce09c46d68db1041a0c0c080928900fe36d48ae835d222300741f4825b0be236fc28e911102954d6e1068db507d20d748ae80f51b5206c4220842d0fba47468349441029545661b181e504ce0bbc11f90878f2643fc83490e9001205124f8c0f5283923de1b18da481eb03fc07a8db7210e23dc6e08db313e236c41458d8185f644d207ac0ff01ea36b41418783003e01fa07ac0f51b66360407a8db3046e03fc0b88df900fe36f46da8165003e3a646d28377225e0d9c0de8dc115d611346dd9179207927c66c0915913e123de8438dc123a236b49ad828b1b6223dc25893fb1b754d6e8438dc122b203fc9d28db113e327c49ad54339dda36aa9d2c3072269474607f91d123cf0a0c03f51d185060074181825b0c22182c6db90871b8144a68f3814a81eb03d447b4d8185160f746d848f781fe43546d581e5046e01940e48f511b5e0ba46c08263051636c416e944f057608fc3c7879321da41a4894839723a236dc8438dc1060e037c8ac808d1ab623dc6d381572865)))) (q (q (ReplayFast.packedGroup 6 0xd143d392b29f230bc428e85f51f2138e602f806128363692701c49f095212946dd8db71b7202444204dcd85d636ba6b6c06f26de36d48be80730892114c6db8dbd224618445a9843a9a7b127c17990e883670184037826f06c243bc87f9429036606f46d48da502ce34a68f88dbc86ff0bd41bf46ed84da1bb268dc06f097236e423e849909912cf625b801105f6151c00c874c93ff36b40f28db71f961e5c87f87e1282612a417885f500c245fc2198db5001a01346df80f51b5206d487480e101e201fc1458db0830b03d46d48109051636fc0da801100ca354c42c8dc1095601fc00f820d1b6a1e846d586b90be227fc6d681e505e22cf46db8841095e40dc21b8e9905f2169428782411b661e4c3858184967b36fc7f78e391f9636f43cb81690fc2369428e917e93ff004403281090516354c42c8dc11b7e12ac03f801f0f4236ac944878306ba51946db944f1b49216617d91088fe703ac039476781ea345c6d6826f1b5a17c407a8d17089612a43a28dcd1f9a427c6d98dab1b5e0be41bf47458f2e42e43f08735085a001c03b46b7889201bc25482ed0d6e07040df81b51b6636946d482f90e8a17c43b3474585f2112403784a90e8a1d9e3b3826323220a046d64767820a01bc19781670d5236f428885a920a210c23a2c5f51b5a0a041b7918a8d6f112403784a900c60bb404388170e6a1d1435b85f51b5a1af46d5803928be01d235bc08705da12a4031806f0ea61f8440b873508921ada3a2c06300de1d4c3f088170e6a11242f886b79fda20f21f0c06f00c603d41068da91b6a06d422090e6852f0bb414b426787c236ca121cdb1039703d498241ad8c2236b20d3c01105be0b9c2a38db082ab44bc6e040ef81ea36a46d281b122f100466df80ef1a2e03d46d480111b4a073ca3040118d6e36ec24e80ef1a2e03d46d4806f0e8a36dc0088dad01b605540e68db305de0d9c0e585f1087a1e242878db9011227fa0aac0111b5a03bc68b815505c636c482b8dab03ca369c35b8dbb01ea36a42d6849d0e8a36dc0d680db06ca47fc13387670ed2429440882430be210f43c4850f1b7215a42ce41559b4e021469e86b71b76127403780111b5a06b41b290c881df03bc35b8dbb00de1d146db80111b5a036c229844f1b7a36d482391ab0be21824287852b1b7e37046d2911d05e2512c9b68db3039a369a077c6b71b7650f435b8dbb00de05540778da9034e345c3f98db3039e36940e68da7002236b41b291ff0ece0f8c8528db120ae36ac0f2826704851fce077941c839700446d686b71b7601bc0e581ad05de1d146db8367289642fc28782631679072e35b8dbb00de1d146db80111b5a036c0448085016e36e46d383fb039607346d28db32896143c21b41a78d6e36ec03780111b5a1fcc04280010012369c0e581cd1b4a36cc8b481a68fe703bc6d486b71b7601bc3a28db7002236b406d87f31b8218248238db510b20ba41718daf1b624eb46df936f08fa16b48a848598d6e36ec0378155002236b40d691708fe71adc6dd806f0e8a36dc0088dad00c206b406d82f121d243ec9b780731b6a000c1f984370a1e35b471087498a563692077c6b71b7601bc0088dad035a03d40e381c91a2e36949048db280df03bc079806e847303d46d441558be208e468b80f51b521d146db86b71b7600446d680db087210f43c483f307fa143c6dc848f011211fc0aa8da51a5236cc0e68da70aea36fc2b48c7a847317c43a28db7002236b40d680db047210e43c483f31b7236d4044803b04de3ada11cc0111b5a0bbc11e82391b66380c3a44745802236b43a28da5039e36cc17786b71b76071c6d480f310b2345c224849b13e217d43f98dc093e309bc39047f38d6e36ec3a28da5038e36a4079849b0396369c04281ad002236b403081cf1b660bbc40b87f31b7e16b442c8d170892132423d904f0d52030440580db01b217c43528707237e167c31f85630ad2098c6dc8eb71f5a00ec6da48598e8a36940b486b71b761d146d281c71b5236fc2d68dbd0b7e111c288815518fd1d16a2086b71b761d146d480f3093621646d981cd1b4e4db40088dad05c636c442c8db30d6e36ec3a28da9093603cc2148d17002236b482b8dab04ce0d9468d48598d6e36ec3a28da9093603cc21489f11a2d1d1635b8dbb093600446d680f5038a072468b8da71b7e36cc077851d10b11ade35b8d1701ea36a40088dad217636c417180f10e8942ee06c94508e8b00446d68dbf223a42ec04280091b4e072c0e68da51b661d141b390af220d4476253911d1b6d441e0088dad0d6e345c3d09432a1771adc68b87a11b5600446d68061035a03043a89069214a441c85d8da4a20f00446d681cf1b660d8477650bb8d6e345c3d08dab002236b403081ad0e8a34f40e691591b651d160088dad035a1d1235bc0111b5a1adc6d981cf039a36946d390bb20d247fa85dc6b71b6636fc0e681c91b5203ac8838db7223a369c04280111b5a01840d6873b229636ac85d80c0a23b12ac25191119b8244446dc50bb802236b406c82e905c642ea883c6b71b6607346d38085039236a40758dbf039e369469e80111b5a06b406c84a70a3a441c8688fbb20d236c4174873b1b5e452c1bf8daa8d6f1adc6d281c7283944461fd912ea2030f846d446b7802236b41b382ef035a440435b8da901d6) (ReplayFast.packedGroup 6 0x2e46d680610242369c04280b101821d448748753217a429440790e30fe202cc6e0818b096612b46db8dbb0bea0b7c0098fcb04c609946d883a70c86451c33c43a780560e9c15b42df892e10b441e84472822345a0c5c1211b4e02140588497017236b403080c1217a1d4c3f880b3021a00ac6dc818b056e0e5c7cf8dbe831736e424b8085016201843a987f10c8627d40c585691b7d062e24b802d0036118422f83eb08f610746da40b3892e043401584b7096a36dc6df8db90ad23e7c1f682de806f02e46d680610242369c04280b1021a00ac0dc80b303ae0f1c85e8037092e12dc25a87531b6e36fc6dc87f10ad23e7c1f6839b0316118201bc0b3024a048c30080b303ae04846d38085016206e405c8dad00c200b409181250b3e1d4c3f883c7217a04340158dbf006e36e42b48f9f073636bc7ed86550c861b4423083ed1b6e14bca3340379b4e00dc2d6c56f08f100de03086430cae00dc6d7459f9b7e129c2518db71b721206a33872d09010f1e05981d70242369c0dc80b91b5a01840428125024602c401680c11b7e129c6db80a70e49075e01080250022038403780df096236ea059c1211b4e06e405c8dad016204340108025005600446e083c701c201bc06f8dbb095e12b46db8dbf1b7217d438585690b5a14446de80b310761fbc9b4885d0317190c7ed8dae816701bc6dd8dbf095a36e42b480b3217a202c0c5859f03ae059c6d445ad9d92431442d43c79b8204846d381b9017236b40308085016216b4a108751018243a4852880b21c60f1c28786151b6e17d421980130e9d185628781211b4e06e4016852b1b7e36f43858e8b03aa36ea1e3c1211b4e021405881b9017236b403094210ea2203c852802d1b7e0f1c2fa843b1b6d0f1e38580b91b5a02c401593690c863f6c6d78ee506ba0f1a2d6cdc1017236b40308121005a17c42d686f70df20f1c30a849f095236ec81e8db68c2b190c2f88dc11b4e06e404280b10ea2203ca26867e878f04846d380b91b5a048c058802b1fb636bc1b083c68b5b17c46e081211b4e06e41de80b91b5a018409281230162006c01586d10ba6172c7ed8daf076607a41cd85ad052a0ae4a1090cd04c608bc6d582031b7e1c743858c708b5b0214058810d0f3e43b485e874b031e12a425285631b6e41bc6dc43c783720ef40308085051e0e6c77283b317ee1e4c87f87c721d219cc1e340b9829e0494091802b04c202e46db83d18c2e187c36840b9824a048c015826104b204846d380b10506345c6ee80b701710b7e23081a7872e50b205cc2ef0506345c6e084a900c6098c042909d007209f46d540b7837636fa058c2df034e370401580b70162182c13040b1834e370405b860b068e0d740d38dc1017202dc05882df0056096c13182811b620b841728daf1b6619541b783710da236940948da707a20a0c68b43d1a2ce09fe01c8ecf1b55069e05c80b705be00ac33282e71b62069c2b382398502096a0d3c2e71b6202dc16f802b034e0a0412c41a781720bb46d7865905ce36c41798db3034e36dc05b80bf017602c416f810d00560d741a3836f06e21b446d284ff0252369c11c85f104fe345c0c2935b1b7509fe2a581451b6a41a481f80990e7636ec6d58449273908e612d86bd04c609fc6d58d170072459a0d3c0b9016e08e46dc83d11b820bcc0d38db287a300b40158e430c3a194c1a383d0834f009416f8021002208e46dc84b301be02e405b802d003600ac17682e7034e36bc6d886591ce216b413082590c3e0c7c1579207263e05ca2d6c2391b7212cc05c82ed1b5e1964016834728f108e605c80b708ae08e41a385ad1b660dbc30a8dc105ce36c4891865a8c2b00b430e946709f6480c09545ad868e02e405b802d05e60bac6e08daf0c3a19541e8d31b28cd0c9601080250206460a11cc457017202dc16f802b04c2390c2b340b9816e08e46e082ed1b5e470417980b8847302dc16f810d005608e425884b7096a36ec6db8dbf1b720c94130835d07960f446d2851d0b1641ac4b043d1805602dc16f832504c204941ba836f1b664dd46e643cb8892505c68b43258c1602da11cc0b705be0084012802b0022037c11c82b71b5e0b846d8860b0d420c9412d4239804a0b7c010801101be02dc016801b00560d2c11c82ef04c21a8412d86a7064a0f2c9fb8db085df185430d4239805a0e5c05b82df021a00ac09284ff0252369423c8da71b7208e42f8861d1b6e25d46df42b1876e41dc1d9423984c21a9c1e58fdb252902de6d682ef05d236cc6d783a71b5a0b8c6d88011004a0b7c05b85471a2e0bbc6d980211ce236a46428dbb05d236bc1788dc1017e02c4016802b056e19541e8886b068e4c6c5a9868f1b7e0494a338da526f636da05bcdad05de36cc16f8011016e0f5c1748daf05de02e61d38db2816f0bc46e084b51b7212dc6db83ed1b7e00846428dbb05d236bc1718db105de36cc05f80bb017202dc16f810d00561c1c34a82b1056e0b2c1cb83b11b56369c0f285691f3e1dbc3ba8727102200e42cf8d170b5a08e2642c2f11b820044258917696a71c4c32a86d08e5b12d43298eb083ef3fb46df81f503ee2d4c6de81f3005e007421c8dc11b5e0bb4043806f019612cc6dc86630c8a165c8f38d168b2f16a424f805d08a6454c0c68c93192e321426685970e593fb6017843a8f4f)) (q (ReplayFast.packedGroup 6 0x98c12791291b5902de05b8db1015a00b421c85f1086e02c40909069273606b205bc1251b7600840128011016e042442c9424824b36fc037802d087217c421b84fb0a1e00dc6d280b1021a06fc24e90f9010a05346d38dad024e0f42091c075000a08fa090c0371b4a04342878148816f00dc6d2810d005a02dc17b82f905ea36b46d98daf086e10e428785f11ef603c68578ee4816f00dc6d280b1021a00b401080250022037c07081051b5206c486480851b4e049c0948872816700dc47b4061896636fc2b48db8806f02c4086802d0242048c0928da7010a00dc05980b71b820bec1838301060a36c46d98daf1b5a02b41cd8061028e03c46db8dbf090236e47cf84a3216903c601b80b71b820bec6d883051b5a09ac1838db3060236bc5f78037016e37041828dad00c204846d383071b660c046d7839b03d20bec6d880ad0166037404280b1021a00b43c790ff21da42dc874829d031e128432180f0828f02dc6e081250246180205bc037016e36c417c82f505ee36cc6d78dad028e1e3c0a885f106c23b920a8c1470f1e00dc05b8db105ee36b417c8db305ea36bc0a88db706c2215a0a8c03701ba45120a3c1211b4e00dc05b8db105f236cc17a8daf07360bdc6d681e901660374058810d005a43b485b829d031e190c32280f18ac611e46dc40b7806e02dc6d68303159502de01b80c9003602dc131826d28d502de05680b3006e03740908da7010a02c40168dbf095602dc68b80b91b6e415405690cd1b5e0bfc8968db2817302b42fa906727c236aa05bc0b300c204846d3808501621d4485280b71b6e4f347e540b7806e03740168151086d02ce09080a7816e369a01bc1211b4e02dc0128021002202cc06f81471b521c240538dc110a236c424f80f101c200dc6d980b91b5a04846d38085031644620a3c0a71b8250840908da7035e062c0ad8db9014e370407880250042004405980df01c202e46d68061010a02c4086802d005603043a890bd101e069c866867f1b5e190c0a3418b831636dc059802d20a9069e0908da7035e02cc0c58db7005a1c1c82a80b91b5a01840908da7010a02c40128021002202cc06f80e1018242f40c58db702b636e407880371b660494091810d005a42fc866835d1b5e0f6c1cb818f0ac611e432c86d10a5e183421f418b82b636e40538dc101e2009401080110166037c07080371b6602e46d680610242369c04281250162043401685f509520a146d481af01821d4485f8761214242f44078dbf0b5a0d740098643086619fc2c98707280e063a0adc0a71b8203c40128021002202cc06f80e1017236b403081211b4e0214058810d005612940ad8707031636dc2fa82851b5206bc0608751219a42f44078dbf1b5e3e7c0d3867e850b038407a870927e6464468b418b816600b421b815b0e0e029c6e084a5004a008400880b301be038405c8dad00c204846d380850162143c6df81bb0ad2030440585a282b7029c6e084a5004a008400880b301be038401b8db3017236b403081211b4e0214058810d0316056c1ed8dbf072e06ec85a8f9e8317062c6db80a71b82129407880250042004405980df01c200dc6d980b91b5a04846d380b1021a00b421f85f106e5062e0538dc1017236b42fa83c6814f03c40128021002202cc06f80e1006e36cc05c8dad00c204846d38085024a048c058802d050a185432186171b72029c0c5859f0da219541ec8daf06ba056c0f490ef0f1e43fc87687eb21d20a740c382de8317004401b818b1b65029e0088123024a00dc6d986150c2e36e414285f1014e0f1c6db46178ca6062c3684615850a02cc01b8db3024a048c3009330878f03c40128021002202cc06f80e1006e36cc05c8dad0242369c058810d09420dce6df8061010a06ec85f80c106ba42f41ed83971f3d0a1607880250042004405980df01c200dc6d980b91b5a01840908da7010a049409180b1021a00b401587070e261b446df81bb050a36e4251856901821d443a990bd101642943f88f9f0b460e5c28782df056e36bc8f090ee85bf190c2e9846128ce0fb46db40f181660494091802d01e221cc6db40f1804a004405980b91b5a03c46e082651b62151c1d340f1805a0484091812501660094010801101be02e46d686010b3e038401b8db300c2369c04280b1021a062c3688dbf037603043a990bd0fe203c46dc82858ca616b20c5c71306e60f62078c1bb07da516a059c0b91b5a01840908da7010a02c4086849701e20a140598db703160b7a059c28504c602e46d680f1016636bc24b80cb00c204846d38085016212cc25b8dbf1b7237040dd85690ea61fc443293eb074f09bc68b4285817236b407880b31b5e125c01b8db30242369c00882851b6e12cc25b8dbf1b7237040dd86451f350a1605c8dad01e202cc6d7849700c204846d380850162043414282df9b8212d46df8db9037615a41f680c10ea642f43f89458850b125c0908da7016236fc2fa81bb219903c605c8dad0242369c092806f03ae36ec6e084af095a36dc6df85751b7217d42b4818b01e2345c07680eb1b6236a40b38dbd08961d9c64140f19b4e01bc6dd84ad1b7236fc2b48dc101ea36a40788db1030a03d46d480f11b6236b40378dbb095e36dc2fa8b23050a27fc6d5418b84ca36c413792191a2d02ce0908da7016e125c06580371b66) (q (ReplayFast.packedGroup 6 0x440d6426580de0c0c17e83051b6636bc6e081bd010e34f2127c24f0502462a127c6bd1b5600e40828da9021236ec02e80e1289209d4038828121f63baca1e8daf285250eca23423983c646b46d741d79b56032c0648db103ae1a8439193fe83af038435484cd034f16a46df4075807203843f980751b5209cc0828db0833f09b405691a882ab0fcc05684cd0d560552077c0ef1b59056e2e685ee82b30c143058f6082a31c240ac40b1816236c425c81510e124c120a8cdb10d6612c4008815b034e48e406f808f1b5e067c6d6860b0d4a1a8482f8150833f09ac6de81a7015a1acc25881d721721cd41f18da901ea067a0ebd09f21de17c41b083650d4a1a846d98da520be054427141a7860e2b2a0cfcd1700f211442258db51b6e0fcc897415b8d6612c42728db10b6a4c12059d19b1a2d02c635984b1002204240ad85f1030a182c3048d171b5a36dc02e84e109ca09bc0588dbd0b6a36fc6d4911d036a03ac2a58db5090a36e40cf80891b4a4f9c0339176816309bc22580b11b6a12146dc84a107da10b43a287e1213e1cfc6d7807706fe3fc2058c03b07d20044137916b00ee369439a80670fae02cc058842c82b70044258810905f606b46d684230d66056c27285b51b7e36a40da81a71a2e067c6d280670166474c2ad8636835b0a047b041a78a8e0a2c86e419f802203ac8ce917705d243cc6d7415ba47212c4359904d20be108c00880b302a3474c31b414d8a2250320a4c05d0f321a7c6d78dab010e0bac01c909c81e30bdc0788db704b617c4008860b1b82380c2a5806f025316446dd40f185ee287205cd1030cca004418180f11b5e191405c8db70c223ee46d58e111b620a0412d802703ee21046dd40f1894a199422b80f11b620a04775856727d903c60448021015a03c43cc836f1c72369440b81b7021b3a146d340f18fae00442f886110c0a183c6db83ed0866143c98f8da510aa36fa05cc3ed0fa2129442e86450af2117205bc19f1b4d02ce0848858816300840138019005202446dc84a11b6e18247e44021816e36dc8ae80211b7d00de1318078804300ac0788dad01660c0c010835d04b200dc0569454806f02e46d380b300420d7401580f11b5a0c0c1308129024e0bbc0a48daf010e00dc6d281bf016e36dc28e80b1021a38820a4cf5f0ec500860788dad01660c0c01b8da5037e02dc6db851d0172369c094812701620434015858b0ed21f8401090f9010e02240068daf1b7210cc1d885f12382098432c83710da1008601580ad004205346d840b381e236b40158db3016605240568db105ee00840a6c5f1047105266d980b71b6e043401b8da50166162c3b487e1219e03c46d681bf0a3a02e46d3812700be02c401590f9285200346d7843305fa17c40a882611b820dec6c586f50e1626d2090c5f11d2903c609081491b6202dc6db815b1b8217d407880371b4a06fc28e80b1021a00840a690f881e302dc6db80371b4a043417a82f91b5e36cc1b380f10b15056e0a48db1006e36940df80b71b6e1474058810d05f6075c71081518172369c016802b010e02246d781511b71052601b8da5037e02dc6db851d0162043405681491a2e03d46d481a71b8238840158087011236bc6dc815b0cae4e8a0d3c0ad006e36940df80b71b6e1474058818b8bea0994060415b8172369c1d88266829302b40a44151896a195c15b819508f1052601b8da50162051e0df919c81831d849bb8432817302dc6db80371b4a02c404280b91b6202b46df84a71f7502e605c8dc1018236b401b8da5036e02c4012801105f6075c0a38547233a345a0a3c0b91b8200dc6d281b7010a02dc6db805f0162125c25a84b10ea636e46df8dbb0fc20fb428e83cb085502e60608dad006e36940db8085016e36dc05885f5095205240a88db1015a02e40ad8d1706ce051c6d94151829202dc6db80c11b5a00dc6d282f505f236bc6d981e906ce3e446df4149816e36dc0608dad0bea00dc6d2814906ca00820a4c0371b4a03046d6836502b5008605b8db7006e36940868021004a0044070806f01be36ec2568dbf0c3236e2060c02b02a203040568db105ee08e2060c18b006e36940608303029236ca060c085006e36940db80b100be05440c580c120d202dc6db810d005609841ae830e831702dca134151816e36dc015818b0606069c0d6825906ba45740a841ad835a36c40c58303034e00dc6d281b7010a02dc6db805f0162182c6e08283095209f468b88171b561cd49c741ad805606b4140908e835b021401b8da5036e02c40c58303034e02dc6db81ad1b76126c086835d219106b60c58303050216420d3c5f1016e36dc01b8da5021a0084012802b0022038403780ad01be36ec6d884ad0502423c6df8db906ba18620c5c03702fe4c1c015818b015a36c4140908f068e0dea0c5cdb30c163704059815b816e36dc2548151806e369404281b7021a02c48644149836e021402f80b1021a030483480b3028904962578dba824300dc1b28da4816f02dc01b8da5024a04820a3c2f905fe36c46d780ad04da4332092c611005a10e405b835d006e369401580dd04c204861b28dac816f02dc6df80371b4a125c0df84af1b7601bc08680b1096636e404490c8816f00dc6d280b1005a006c00884370872143c2f881251b7602dc68b80f5064a040c6d4807f0362) (ReplayFast.packedGroup 6 0xfb406080eb1b52061421687d9039643b4131832f06520bd415c8daf03d20a5a0e5c4a921963a340f48dab06fe36ba0c2c0ef1a2e112c27285b51b7903060448159016237041788db709521ae408c811701de345c0108011028e1c8422584e51b7a16d46df8da9036a42fc060835d2809056608c8db7022e03bc68b80111b7601bc224849b041636e48ad90e30fee05646d7808f22da36b40c286a90d6a132c6e0847f05e2072c04c82691b550566147820b1b7236dc0778d171b76112408c8011059636b4140912302b245b4331939f1b810b2e08b80ef1a2e456c3ef90a5057709bc84f420b9b6e36ec24d80ef1a2e11240378119022e0044048916d1b5a082c0c282bb1b5d061608b80ef1a2e004417a9175065a0cbc03382cb04c636946d5836503090aee17489f084870bd4a3e420b82320044048916d1b5a36ec6db80ef1a2e1ad46e082f104de072e0778d1700de4f6a0a3c0ef074d046608b8db702324cf408b811901ba03bc68b8d810b2237046dd82cd048636ba08cc0ef1a2e098c14382811b5636b401c81191b823f343cb90b90fc21cd45178da9024a36ec2568dbf1b722154a078ec8824b11249fc411981de345c01c8021002202c46dd8dbf00de184c224940506ba061208bc0ef1a2e008400881251b5a082c13182871b5600e40a38db70bea17dc2f98dc101621ad414c8dbb057201bc224849b03964fe46df87350e6e1f5c85c87d10f0e4dc47488db306a20b5c25a8db901120fb44b081190a2e1474a0287550d860d74416811721de0aea16bc5f51b820bec2f880110d42190c25d82cd1b5d051e2f881471b76397c82487890925051e0778d1704160a1c6d5803904c604946d685f100de0b5c24b84b3096e36fc6dc8dc105e20bbc6da83f308760bf42298dbd0a56051c6d242fd811201bc0778d171d6e06fc6d2852d0a56141a177c4b9089e11f471683eb27f2199c39a87d108b90b5e0778d1704160a1c6d58039024a36b413185f10022411c6da844f27f21cd485c93711b660be409442bba59e15a4230420b824a36b42f88d811b8217d46db8789041636ec72f90490925082e10582f5059a0c9a132c4530b520b5c9fc420b80de36046e081251b5a17d46db85f10f1236e4252808905e203bc68b8daf03d219141058db507e6411c21d933d1b7e0ae432f82970b2e44e46de8f8f0e91082e32284b9094a00ec227847d07d61f543fa85df0cd9072e13481e500724fe4105878b0e7904a603580df005210e2092c28105ee04a42f882811dd636bc00881cb1b820bdc7b081251b6e03bc68b82438d6e36fa0e5c28105ee44d2092c2f701de345c0d68124830b4f3c01c90a882ef4c7c6d9414d85760c5a07ac07f1c1e3c0a077c0f51b5203bc145924281df090c07a8da91aa603bc6dd806f039636940d8805f020206146e0849f20ae01fc6d5801f02ee05346db87831b5a0d9417890871dd905360778dbb0396369420f814d274a27fa0c2c0ef1b7603d46d48011167a0c3c6db92e91b7103be0e580f502ee072c6d28dbf01de36c417e8db70a3a0a2c05881850d7218fc9388dc10f4236ac2ac93a5163e2c643358b1a81df02c46e081cb1b4a03d46d481031b7e12ac3d08dab0362017c0328011015a506413280ef050636b41b28eed22b243fc6d993e521d103be0588dc10396040c03f801f207a1e0c0774265a83202b40588dc10396369407a8da91b7e12ac0d88db704ca147400e804d203e36d48bf83e91b5a10cc14185f129020d7412e41cba822072c6dd80f51b520bbc92182fd895e0614781874c85df03d46d482fd039636ec6df85ab01623704255850f1b6e09940268db51f9e110c3ee880307c615346d886ff0516061435c863e84cb02c46e087a11b56040c03f8263050627fa0e5c0f51b524fa413281cb1b7d099617e80f51b5236e49748db70a560bbc6de41cb839636c41068db501ea0a2c6a9826509720bf4008830f1b820c94295874d07f636f42df8783089a2c2c74c8dac864b12740e58db1041a36d4132806f09720bf428780f51b6e11041f4842b0fba438c40587f70b421334335866f07c205a42df8986861f12d417d854685fb03d40b48dbd05fa0c3c6db8dbb04ca111c6df85bf0a2231fa187c2fd004200440ae81691b7a03d46d49243016237043d08dab041a51949fe42fd82d236f407a8da91f660bbc6dd8edf07c606146d842ef9b7212e40e58db1051608340808db5091e11fc3f48b0684cb03d46d485b1282105360b48da5029a438c132824285bf126c22091ce84cb126c106810120ae4a246da8dab06ba11041f493a5236e10b20a6c1691b4a0a0c07a8da925d236e40488063002209940e58db10a8e04049448e0f0be24d6a091cdb71b5a048c6d582df1b824f740e58d1682470b8c031806f092e032c010801127be370425a8db91b7e02241f683cb029a1d4440b90e9214a1cd4871842b280a0d7409190d51a2d05360da81bf1b52369407a814d1a2e46044b042df85c60c2c25a8db91b7e0f2c044806f092e4fec68b803928123adc15bc1b51b510a161858dc1096a36e46df83cb07da02240f1806300de125c0108011046e07ac0f98dab1b5e0b8415d94390ea243a488b913921c63844215842d0c8e501428d85170a3a1d6c6d283992889099e0df81c1288d06b60d684b7050207dc50e41ad849e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36dc2598db901121d2c85b826d01ba02c46d78011017236cc05b870707b221ac1ae8397076208fc6d3800f00c2063a05bc50f00de01dc6d682e3015a03bc68b805d0166029c6db84b31b7202243a987c9102209b40198dbb096e370435587ad057236fc06e80b11b5e3a2c33d8dbd0c86149429493ba816300cc6dd80b3014e36dc03780771b5a0b8c0778d1704da02b402e8011010e07a48668ee321d217c489c880f21f602bc6da83f30f121c9421c8db91b82037432286ab053a19ec1e08f9b1b6502be01d844f27f100ce05880a71b6e03bc68b806f00ee36b413680ad016e17c48248db5007600cc8aa87ec8067029c6db84af016e17c421c83e7006636e46e0801100d6045c0578e351b5e008443285631b7e06ec0cc8da6816f00cc6dc8dc1014e36dc257801100d6045c0578e351b5e191403b8dad03d202cc03782e301de345c1368021213e1e3c3cb90ed0fd61f2414e8679072e1aa4270847b08be158c0c380b6822f00cc6dc8089017a01bc03b8dad05c602b40198db9011203bc68b805d0166029c6db826d0be241246da803b213902f6059806f00ee36b417180ef1a2e09b4056805d28dd02be6d981c11b7d00ce0538db70f1217c403b8011014e36dc03590d300de0c2c6e080af061236cc1fd8091095e02cc6d682e3015a00847d9906d0a1e512c6d2852d1dce1c740188033015e36cc0538db71f6602cc03780ad00ee36b41718dbf0e1607041fd84af01de345c136805d213a20fc476880b22bd02be0538db707f612bc059806b01de345c03780771b5a09b405680111c6a36bc81e87890be202bc84f8feb1b6a42e401d87350dda11446de852b024502ce88e8dbe814f008400880a7017a02cc08b850f06d60572053c0771b5a029c6dd80c101de345c037826d05c604640568721089636f49f48da902ce048ea008da4823301dc6d680a71b76030403782e301de345c13680ad0042004405981170a1e05741ae93e2818317d40604117a2ba029c6dd806f00ee36b417180ad031603060588dc0816701bc03b8dad01de02ca053c41f00de01dc6d682e301de345c13680ad00224f740918449093637040538daf011e0c0406f80671b4a030443f8116818306f40928db2814f01dc6d680ef1a2e01bc13693dd1b82107c09180c11b660c1c08c81251b4a138c04680a6824b0c1c00881b71b4e023487e80de823301dc6d68087093603bc68b844900de0b8c13680ad022f017408b40c180ee36b40f480c0822f205c19540c181de345c224806f00ee36b4171826d015a507c03b83611b5901de03b83031b6602e61ee806e815f03ac902938a80ef01a403780ef1a2e004403b8dbb21a636e405c8db704ee02ba05cc0771b7601a400884af01be00a430881d4815f36fc03b8dbb00de03bc68b80af089602c46de8dc1017206d40df8da902ce369205cc2e707da128404480ad01de345c02e8021002243a487180b910aa10cc6d29457280902e617380ad01de345c02e875f0e6a17c4767938f1b5502be250808900ee36ec03780ad01de345c0588dc105ce02bc3948eb70be209fa057c0ef1a2e07046d980b9065501de037830b01de345c03b8db7015e17c43058dc11d860b9c35580c104ee02b40778d17024a00cc003803b007220f46da8dab0fbe17b40f587b1045e0ae418b40c18d56126c0778d17089202b439a873f0fae1fe42c740af80ee36dc037830b01de345c0088ecf1b5600e413981250e7a1ec4a0580af04b60a147b040af80ee36dc037830b1d9e36ac0778d1704e600e4092873d0f62502c6e080ad28a61aa406080af1b5d0306170814c815f01a4037830b01de345c00889d9248650246d4407780de02b40778d1700ba18447dc8dab1b7e00e4139849d00ee37040fb82e704c2099c3c48db90112427203bc611002212dc094406f81de345c6d880c100ee36ec0378dad05ee18440d6406f81de345c13780771b7636c4060806b022e03bc68b801100de36ac08c8daf213e1e3c85c90ed0e6a05640578db90122037c17d82f91b8236cc24f81b2815f01bc6d581191b5e36c408b909f0f1e43b485c873502b202bc03b8dbb018201ac0778d170022115c24c81b31b660be406f88d90c0618243318dc10c8a237a0acc1e9015e36c406080dd096612dc6dc8dc1227e0a5a08cc0af00ee36ec6d880c100d603bc68b801122ea090c04c84b30d5236d46dc803b089e38b2037c0771b7636c4060806b022e03bc68b801100dd02be03b8dbb1b620304035811701de345c0088263050e0a046d58dad00df01bc39a90b928863f346d78dc1096e45d2037c0ef1a2e01bc8a540779b620304035811701de345c00880b10d7212bc72f8dc122ea13946d785a505da04646d681e902b2098c14382411b561e4c85c803910161cd45178da90b6a36fc6de911d00ee452c22880af1b6a44ec242850f1b7215942ce41598022030425781191b5a01ac8ba8daf03d21ae40588dc1022e0cbc19482f9057236cc0ac878f0f2643b440582971b723ecc28787891b82180c714856310b636fa0acc0ef0576345a08cc28105ee18447b040c182b21ae40608dad05024dfa060c1590d7204646db80ef1a2e03046dc80eb1b6a11146db811902b21ae40608db901d636d41f480b11b82051c0e540eb890a1382060cdb702b202c46e084a90d72046408b80ef1a2e) (ReplayFast.packedGroup 6 0x36946d981bd01de345c02e800b01c242740068db3000e36940438001001236bc0098dab03da00dc19e8032806f002c06480ef1a2e098c13682591b5900ce00580e101de01c468b40139b6603bc68b8009000e36940de800b01c20d8c01d400d9b6600346d68013006636d401080871b5e07cc0448db9001603148308dab00120d740038da5037a03840778d17006e36c401dc14521564e3a01bc007001603bc08281728067004c004800106ba001c6d281bd001603840778d17006636c40848dbb089e1afc0394033802600240038da5037a002c0198709220100ce1ae80071b4a359c0778d170e6a09dc0574013800e36940de80ef1a2e0d7401d90d91b6100460f58e1e801f004440b90e921921cd487f8003001e4dbc03982471b6a11242f890471b6d004600581091b76001c6d280e101de345c04380091b5e051404c90691b6a1cec9b7400d800e08dc1bb40078066055c0038033001603bc68b800d1b5a093c37b8012801b002c0038105006603bc008800d0fae002c00381051b5204246dd80330a1e03840778d170892126c7608961086237046dc85f1275a36bc17493e90fb5004e00687d70016001c0848dbb0066143c06480ef1a2e093c84b85f11b5600e40098fa30a5a36dca1f8e488027002c0778d17000e093c2f881091b760414019850f04c6184c008c17d0a5636da006c00b000e04246dd803301c203bc68b8735001a36b412786f7002236f429585271b6e42342248013006e423a009c00b000e04146d4800d28c636b2008c033001603bc68b8007001a36b412786f70e6a04246dd80e1018a030c010845300ea4dbc6d58db5212e07ac1b68e1e801b1cd40778d1704de002c00381091b7600cc07080ef1a2e47c46de852b1b6e112403c40078066001c6db852b1b7a03bc68b801108a600346dd40118066001c6db8dbf0a5636f40778d171b6201846d6800b01c2067c3fb800d1b7612742d484c9099a055423f86ab222100366d8800b020e4c12003cdb100c236b417180ef1a2e09b4019850f00ee1cd43eb90b9014e001c0608241002610ba003c00d1b7a00cc28780770e6a1f5c05389611b7236c40308dad05c603bc68b800b01c209b48c88dc10e7e1fe485c91030192031401080111b76126c7e78f73085636d42f885f70be6001c00983ef047e075c83081ed1b5e0d7c1b087551b6620b425d8dbf1e920992006c0770e6a36c40308dad05c603bc019850f001636fc00680c102ce042a053c0770e6a36c40308dad05c600cc28780ef1a2e11246dd80c1001a36fa03bc0ef1a2e36c40308dad04da002c070807908920542030c033001603240ab80611b6e14b4297908d0c220982030c03302ae36c400580e1019203bc68b80610e6a4e3c6d581eb00df09f412c40618066055c6d8850f1b7e018417382e11b8250d46d7406181de345c6d882772206002c064801100c236cc00685f11d9e1e6413082391b55003625387d7001603840778d1700ba10c42198449001a1c2415b881680c3129c3eb800b01c203240778d1700ba070440b8121029100ce010801102ba01bc6d8803328ae36b2019c06f1b6200cc6db80210022057400580e101de345c1368077018236ec224806080ef01bc6d882e301de345c13680331b6e0084008815d06d60d7400580e10a961c8412293e31b6a112485c80b50e121cd4a158da880df00cc6db80210022057400580e101de345c0848dbb089200ec6d9836f1b5a09bc030c07903b61cd201dc00b020a5072019c021002205741b5800b019603bc68b803302ce46ac01d810b285e508a01dc0210022057400580e1019603140778d170212444c6d8903d1dbe45dc17285d50df205dc6d64033801603bc019870902f900ce00580ef006600ec6d84033806637040778d171b7a114c010801102ba0dac00580e104ee01e439f87f9034e05546da860926fa346a019cdbd00c200cc6d8406181de002c01dc10502f900ce0778d1708a6069c303400b81de345c03780a71b6e00cc6dd800b007612dc6df8dc1036a06fc6d48da502ce36f422985a90c0d00ee0538db701de345c03b8dad001600ec6d281bd1b6600440358e351b5e018439a90b9026500ee01d80331b7602cc0538db700d601bc03b8dad05c603bc68b826d004200440ae835d00c21cd485c90ef047e09146d780050be2023c9be8f3701be36e46da830105de3702030c03b006636ec0538db701de345c03780771b5a09b40579470807700cc6dd80a71b6e01ac0778d1700de01dc6d6826d015a004405c8db31c6a36bc01d85f1213e42e439a80610a5634a2030c123001500ee0058123006636ec05980a71b6e01dc6d6806f015a03bc68b852b1b7a36fc22985a90f12067c6dc87f70992055423f400b806636ec05980a71b6e01ac03780771b5a0b8c0778d1704da02b400880b11b5e01846da803b089e02bc75b87350112002c85c8db9047e12cc71a83611b6501860588daf011e00cc6dd80b3014e36dc035806f00ee36b417180ef1a2e02b402e801107e6018487480891b7212cc71a80df1b660c0405b91951f6502de0538db7011236e4259904680c302c46d7808f006636ec0538db700d601bc0088061087238d406f84371b660c048ca4061a1fe029c6db84b31b720224030843b0be202f2030c0ef1a2e017403780ad016601dc6d682e3014e)) (q (ReplayFast.packedGroup 6 0x15b2217c28123820b72216d27d24b910a63ac82dc884f13dc4ac839d0a65108e3cc8261060a1df220fc4f712b21bcc38c9245039a317a1fccbf31cd90fc65c4839119190fbe8f9895887d70f044ef43e18732141a1edc1810b7d0f46093819c87970f1488743c7878a41fa1d3c6db0daa308a1cdccc119cd0e6609b92b4872f053c94e42cb820e0b2a13cc4a704f10dfe2338a6a86e7012c9ec43718aa64eda19ec6ff06790dae27793b286d303f49e54367868e4c8219ec6d515f90cae1a292b2864b3ecc89d8490862f03e43ac430fa44e493202ac0550f950bf60db939681d712b407542fb8d8e459203bc0771b1e112c22384431b1901de03b82fb08a211346c942fb9ffa114c6c4407780ee3ffa17ac30304bd0bc609f8eee85df19ac11f407989d2148403c42e98fc20b7a134c26915010b9612a81fc859b1b9c21289a6853b156c8408297a71a0fc428342859f661232134c2cd053a2f7c14b8be3050a2e7c1348bad0aae16dc26782e517ae4c3436e866b243a08fa172d05917c20e2c5ba927902ae40cc1334269852e09a490e8be30dbe0b3414e8bdf047e19ac5eb82e517c2158482c42e5a37a09a63c0829717c60a7436f937317c20b9442f902d04d2164c5dd855d05ad09a65f183950e2209a457042e5852e2f8c36f8b8d0a861c02134cbe317be0ef41e08b7f231e2f5c1348a9483e715740f942d792564e2c41b42cd89721e0215dc1cd03350a5e2ae82970b6e16ec723892d125e0b2c15d927117c10aee497892d1c8e16ec2db82bb059712c40034297a37e1c6414b8be085770a5c38a41f39dfe13bc0f98504856f014c8ea429d850a4aa45cf42978dea46f2142c581149909fe2e285f880ef01dc80541ef89e24a5c0f7426d9c8e13842db4269862219ac424921482eb17041ea817484cf47e41c8839515c109968dd838307223142127d1a325ad091e041805d21b509163478566848719a490b8f568483198432d83010d4908fe78286ac847319ac03a422b810e42ca105c4f11dfe153c0c683f5271616e429941f7880e2a3c20a8f57156d07ce2db904b0b7507a633591cb230a17ea0edc2ad03f9075e19b835483ab0c0c13041cb82ae424405b928d045507062e2887510ee206c41493d2836b157c40341b3840e206c3da86c10bc506b600786cb0f39069e2038a6c833f0f048874199822219820c7c4f112dd062e30592ee830b1bc434c871482ef1b8c28f85fc82b3010c21b4155a1e23d5a073c0e70e31054606180cd03c10536149920a8293150c21292852111051e09f85070d9e13cc27a92db06b504ee3258efb073d04ce19d8e1d25c904a62a993b709de0f44845404f809e4662052c0f9009e0292092cb3f24c9048e5c18ba682430efc7fd873307c904666608cfc822f30241c18b90822700bc15782b506020812086c46b218d04262ed800e803700ac00d822e81e34b342f140ef8d061c5a060c6871e2102f620b850a81730cec09d835a816f01540258178816b0ed41eb40b38aae16da058c31126c21f3435740af812201a41829268815b162466340a78b0a335204cccdf197e339203cc6c70d9e0dea03bcd8f089e365203ac5c51e7501ce4fa83f90cb501c63bf93c501bd0046034801080df05fc1cd857308ae428a030c4ef277100ee33386ac806f0a4c9d740339036171c717835110a500861528660802700c42ed82ad001f11ac330400d891a124c07e80a280171b343628378801312740e08816800f0c1c73340058d3a1a9425a86608007121c0544001800e36940779475000202fc00580ef1a2e04146d882e305ca36b46d98005001209cc0018daa800b000400581051b620b946d982e11b5e0b9c6e082e31b5a02ec0038da5000a36dc0068735288250da006c00b0e1203bc68b81051b6200146db844901c201e2002c00105ca36cc1708daf05ce37041718dad0176002c07080cb018603bc68b80210c3a40c41b483712596143ca0a94370e6900060058001000a50f43844005800e3694077947a8007002c06481eb04c6096c37c80c5018603bc68b802106d2387c13b8db501e236c2000c00b018a030c0778d17004200040028dad0006098c004836906e209dc13a8db11b5607ac00880f11b69002613180071b4a002c07080c901de345c12f90991b5609cc6d88109020a18446dd8da91b6e51b42144003801200040028dad001a001c6d2800b01c203bc68b805d213a000c01c90c91b560d74009400d8042021c042810d1b5d00160a38001000e36940069401000900260038122800b00246d88147000e369400580e1019603bc68b805d102e43a484e90d10e6a43fc002850f00f2090421285f1022500360038da5001603840778d17010e021405a8daf1b4e44548564009800e369400580e101de345c0828da903624672000c0071b4a002c07080cb01de345c02e8db3037a00046d881091b7600246d68367084e003c6d54009800e36940778d17001600046d881051b5200346d980e1212e36ac01c803310da01c4004833c806703bc68b90971b5600e4005824f000e36940848dbb037a038402e8263211e4e040fa8daf0c1e50a487d8d6c800300340778d17000209cc13680371b5607ac6d64001801603840778d17000e36946d981bd00023aec6d64001801a03bc68b8001007236ac009c1eb001603240374001800e) (q (ReplayFast.packedGroup 6 0x324a01860503d60d9c37c85f10206032c061905700ca02ec05f814b06db3a6c1708eaa829709ec025807f0192500c30281eb06ce1be4061806506da40a436840bfa0ae0bcc17682e71d2e4ea47cb40bb817e02ec1ae851502961da43f0843308620f9c1f68447251a13fc23c901705da3ea22fac5f31f8e0bb47cc45f385c20b9c7d34279837e1474a4282788b7f40042418e188b7322a44568669117116c65618aa30b262a6205ac0cd016916b61c58ac68b53127c17386ab0cf914de37d85371f2a1b3c2d443a7861a0c4c5b140f38db20e9a074c0e901e637aa2d5d0290a15018e1f480628b5334549aa45a38a2a144c7e2459f8b3e14742898fe48b3f3f9c28a8ff68b3b16741c583891639167657783951841018e03184a921c9164637c85908a130e642844597833604aa2c8c33b06f5163e1ef83e31d3913fe36884fd89fe13f4018458b8b16310c1ca8af48b170e2c1c48b328acf159c1c4839514cd159e50d838b1459158e59c8311159d15362e6852f88be0902165c2cb0e31042e03e81df0215149e64c8391171d11866758ccb0b1a343a0dcc391178906de2ed82a30cb906be0d781b7036206f476e41af88c206bc0dc8e7e88c339dc73a40f585064744308802f01ea032412d43af839a0ebc62f43fb87f6118453a44a1979a164c5d344978eda33ba205c5d90bb60e621f5c3a9106d0d9e03f80c904b103c6186820301e1075e28885131d5d015e248911f091900ce02b84a10a0600cc278813b87d62a3a02bc3b914a2492c0198a8f0af2128455180571e8d01be2e2840a80af2a8c278806f116222d41db8a730772294409680570706299c1b3813b0f66075c0ff81370ada0fd46fd928d07c30a8c2ed92c486cf0ef41e0854c827743dc4ef817f228501be1dc8a51249e00cc547806f09e60fd42b683ea80df00cc54783eb0276140455f803300de1bd438a856d096a11ca037c501080e00cc54783b714e60ee4528818d15322b0c36f806f1576189c55b856d0c56115c7a68ac082772afc0198a8f077229441db8a73116222d40c68a9907c20d9c55d86e300de04ec27883eb8af22a8a09dc6f507c2141c36883990ba247d2037c5c9066e2b0c1e08671214604ec387845910ea2a8c3de84f100de0faa1b3c3b704a21be41bc837d029e054c1f78367092e4c743ac4367830a0d9a1f0c6cf068a0f821b3c6f904a20de41be83cf079a053c06f83ef063e01f41464033894222c445a83b914a2063454c8383071e299c516855d00661b4c37186df15762b0c1288367030a149c20b840f251a0de41e783cd01be4bac9e1403389420ee42ae8a51071e28b41c18a670a5e22c445a927500662afc31b836784a21be42e983670ace141428686cf09e6158c1cc4567882e103c94680310ac70fbc0fbc2a303f900ce250852f156e0ee4528838f145a157493a8ac10706299c23d83b714e60cdc45888b5031a2a6432185c70066094437c8527082e103c0fb928d10320df439584e9072d149e49585050a1a1b2c36784f309ea0e648a083ef05a607f2019c5c7157600cc41391eb150500ce40d80330a4e2f1a2a8c46b0acd152e0ac86208a5f12841dc8a51071e28b42ae821d0a574ee43658d42894322c445a929f09422aac295821d1a862a942e783988a570ee493144a18772294492592af031a2a641db8a73155e128443d819f1586208c55b852b077a0efc9298a668a574a7c27883b914a20e0c533852b0a5e25bc55f452b86fe13c4285852b0a9514be2038f5689432adc94f8aaf077229441db8a73066e063454c87c509422b04297832115762a0c2e2853f0a8e2a8c278855113be47140bf852b0f3a101c55f85331ead154653983bd077e0f04533854da4a62b0a2a3c53f09d616143bd4533884a1b8c40c882110261f9c13f926f204112863e2929f155e22c445a83b714e60ee452892ad09e20dfc2a385f10a9602f4285853313be0e0c8e2817f09424a341cb8573025637ea2a5c8b1116a29441c184a10731151e35486368a6b0d1c8c44533916222d41de83bf14ce09449468397070114be1dc927b14a114ae27888b1116a24ac285818f18c2058c2b68abf068a092422b90a306fa1bd456145298546176c0fe45279576101c20a8ed7156d149634187148a2f1544030418d8a2e07cc0c69079255d14862bd8c8087e713bc777855306e20e641f985048a3f2fac62c451b9dce0b7228bc1f3031a0ee427bc391148d138e07f9212899b1e1c10444cb80324e62264cb6d0af628f225dc1c901cd0be61eb82f9249112ce18383d6895f12bc2db44999bc222d224bc3b72256126222fc6930acd109e9438a3c87f7118452a43ef841e086c01842cb8b6e0b2c2dd418d884e155c1db842712b20e740c684f70a6a0fbc2db85390dee0fec8208178884f117c37d907909ee0ee4092856d084e0ee42be842c88bf125c22f44a194ce0cac55d44978722125c89083b9084e4a6a22fd07908be4a7a24ecc6b0afe29ca24cc86b05b9125e27b83b7073a154c29a448f877e0e82230c3c1077e29a21ffc9590de61c641ff8460890f48ac5f2448187222e6a23fcb33071e2f4a20fc39124b10ffe27b915312b2107c23f856d096a0e741ff8d98887313dc21c447f89ee25643798f6888fb1c64230c1cd01cd109e1db837f0aa6109a22fc3b706fe13dc2a98439884e) (ReplayFast.packedGroup 6 0x74c0bc887d00d20ddc1de835d00d6052c48a854300464c4449c9281125244348448d951d8a425443888690cee19d42cd87cf21b20f92011c88500ce01a417d8f25031215bc2bd891a802f03540338069018a46c417d8065072205e40bd80171e4a06242b788b10af6270a00bc06501aa019c062839102f6074c0bc812d071e239403491b106ee0ef417d8023002e4c440718a11250227dc28280d72396282493a90c281af101c034806510ea21ec40d87b50f9e0f94185828d03fe17b41aa899f13d103562ae80e281a726541c8890c818b03147688144818b0354069827b07b209e406286290c6a035c1e181b081af050c817838911ae109483c88cc818b06f413c806505ce1b8406289931312035c91488790e621abc1858313119618b40e0898a81af01ac03486650cd619a44c58ddb131d031606a80d304f60f6413c82e70786050c37080c5071205c431686eb0892238406b8665047d050e035806900ce06a206bc06b00d2019c31085d311b619a479540c581aa034c13d83d904f20b9c1e18171037a035c03580690d4a03144f989cf06ca275422584251eee15644d640c58c760f0c1c1806900ce019416f8929018a0a3410c88f906223a741b28f6a818b0354062814285bf01a416f42e7837a09e406a80d304f60f640628999141e27bc1c4838311d624e431689fd02860e0c49c838911d601ac034806700ca0a340ff821913c6240c40c882310360c4487b87ab108a0b0c35884c5076a14644bd8561077e123c69891b91ed506f613c80d501a609ec1ec80d70c6618bc31281bd0d4a06c41e180690712235c16fc66b1e46273a13cc0d504f6035c062806900ca259416f86330c5e1894461832f037a255c352827885bf09ec4a0895512ca019c032855f1f2605e44a3813f120a0e3c38288c30d8e1bac31a850512ae256c20382b98b8a10942f089ab21c109ee374905f01a6158407383b501c509e6335901d208a3dc20dec95b071223820d8c38911d506a64ea8eae82e301a403380651aba0d94699414b80ce01a417d806b1b3505169b980e282870ee4196410f81a60314033806503c2234207ac9d51d5e0d8474740bf8b3e3aca05dc65b0cc20c049ca409b81fe05c46fc850c80c732b4903405f967633041c88ba509422ed2025c7ab269100f607a804b04f601fc06494030c1600f2020c04107224caa020cb91072a2b4a01ec03d0a7a012c13d81eb00fe0194061943123d900f613d905709c6018c01e816f1f860f8c797403d8136018c05f804b04f6011c0f5836720ae01fc064940301760d7408180e109c608c43128623007a379470c8e01000206c49c286ab021e4324505839511c500f604d8063017e02ec13d804b00fe07ac1b3835d01c2138c041803d1c823ccc087849f219206fc798403d8136018c05f805f009609ec02381eb06ce415c03f943101760d7407081b1007a39ac7318e57093e120c0208a3505720af40a58e4e807b06c4041810f007a432424f85be8137018c05f827b009601fc0f5836706ba040c82b84e3008e3f04709900b1e5a05bc734858705720af40a58fa480c709ec025807f008e138c82b81032862018c04d8e0507c637a204dc27b009601fc0f5836709c6415c070810306ba02eca1880bf00c6026c04181431c8a3d0408784a9219206fc79f4143810609ec0f5804b06ce0d7403f810301c2415c0d883e31fa6396c2548e36813705bc7e883e31e79018e05f80bb009609ec03f80c9280607ac1b385f106ba038482b84e3008e018c04d814308820b7c13c87dd0fbe41a4407814502de0f8c6f541458be20d7411880010c4a188c087884b028a37b40de86ab0b5221c464c4143813607ac13d804700960d9c271905700fe038406494030be202ec05f806307c6378a04dc1eb04f6011c025836709c6415c03f80e10192500c2f880bb017e018c24d835d0106026c0a1816f07c638fc08790c9037e3ca20a1c3e31e4d026e16f82ed0fb2177c3a191730572026a031c04b028605bc7eb8f131c0e3ef40d880830882018a0a1c35d0462177c0a180011bbe37fc174884a8287126c04182ed1e1a39540d88e36817f012c13d807f0192500c0f585f10206415c2718047028602fc1738e7d1b8a3a94753816f0462389c2f681a91d3e453439c82de85cf012c13d807f0192500c0f58143017e17c408180470462177c2f682e71da6372c75f82ed8906010422083e905be1f4c20642e7809609ec03f80bf0206138c17383e31d0d0b9e0a1827b009601fc064940303d60d9c11885ed0c46189405f84e30d560b9c2c8852708823a041ef8eac85cf0194025827b00fe0324a0180c303d60d9c30286f906d9050e82b81431d4205a47e1414384f6138c05f83e31d0502fe13d905709c64ea40b48f1c8177415c05d85f5059e052a05dc2e706e6050c0a5877d017602fa0a5d133076a409205fd057017e052c0b482ec8287019402581eb04f601fc064940301860d9c30286f905ce44cc0a1859106db40a49df42ed9fae0b847d742e7859e0b9a174c2e90ed10b9e15c827b009601fc064940303d60d9c1ae905709c6011c9e080bb05ce02fc0a581691e8a0f8c7eb42e786da0bb41738f071bea3e742c3816f1c990db61b682e11f5e37f4785816f0b0e394a1b6cfd71c123c540b785871cb9052e82b80bf06d902ee13d804b00fe)))) (q (q (ReplayFast.packedGroup 6 0xf048ee44bb89761c6223bc57b0b02329223ac47708e91d2e445857f12a5092e125874a8eb3330c2bf8a928eab15fc55a475394de15fc6324751827e3bfa3a7ca65157a28e48758a708e9b3e0c0e7817a8e4b1c942c08ca08e970a840fe45418a822ab42bd8cde8a8315042bf8a968db71b6436d8c1e8e9319a46824497997a125a3a2c3c315a115ce0c98572834b2fd463a41a19c5606840d28ed88e731b5c39c474387160e445b94539839e14e239dc38b0e531cec2bf87288e7f15fc2be8a208e7b16048e1473b94b215f452f47398db21b6c60d473589ea0b7a14dc29b151a15e4550429b8b0215ec65340638b961bdc277854f06d60a6c2098062875f0ebc38c47338aa613bc04b83991ddd1cb6520857914891cae2c0857b18191ca62c08c0e8e4f304c2c08a688e4b2a6c2bc8a868e430e2c38eca610afe30ca389c39116d51c461da83d28d3307ac12d4071879a1bd433d855d00e117ae2f586988e1f032c19646ab879e4fc2346c77d241a1a5423844fb89f61aaa1e6c3cd0d1a3eaa376c4130dd91c2e111821300611c269c4926c8e0705f41ea85c08b9f173c2e881408de7181c16f46ed8b96106c33146c3857e1b061cc93628d7f15ec2c08ca28d7b2e042c08a3e806b388c6d18ed5006a3c02342c6851f591ade98183768d571bec9ab469f87224a6a34cc5010da11a4602681788cff134424a467d8ba20e62030c55300c1134626c84d101bd078606580db03c119ee37a83cf0e3119e61c88baa8cef1ebc8a1811f073a06040bd401f805e007c1174497892e336233ac1731bf2142a337cde7270e450a336c4f10da1198e15f83ec8cb3059c1be461582a60dda189c61b062505060a086148c97187c323c5070a0a103c1cc461f89e60afc1cc84170a1917562eb86cb0baa0e64283461d83ba05ea30dd3b10a0d186683e85c08c2f0e445e44615827200c2099c6f904a2181c05c81328c0f0d1c9a9460587222f42301c391175117de1c88a488beb0e445ea40b9843e02e22f8c3550da116ae1c88bce89f30e2c1ca8aea891f13e42474145828a17dc53d42458b56091408b85ab132e30241c48147162116ae1c585ab0716045c4a1839515d6051e2ae81468b7f153c14d454b88de196a293c79b0415148609f8f468a3f1a4434980de877f147c1df8beb1815146e77382b480ab015428d4245991615fc54141b188660d6a0b8c68f0ba6091437881b081a717d482f85270bea14842df857f0af6045c37a8ee902e2034c2a58c8a82e305c4643454b822e152c30140d59e8e04f406a45bf8a4e0fc2290c6070a41149e1da85218bea417c2fa85bf0bea0e2c1ca83910c2a17c429081171dd217d42f883910a4e1812290c13f0f5e15fc29046138c261ff230ac88f143e295c51f833b027e184c1ad45f18c1a0e541c885f10716185409f85070af6161c27a84f313062c241a587fc8c2b15ec5c245f1911e287c0a38a3e8b7f2a0c2f8860d0b7d184e10f82110c1f0afc28342cb85961c52306c4f10f5e47cc2b746038722180a303ca8307220ed451f45f78af229da2fac55f0aa6157429e85f50bee17c4302c5f50bee0e2c1c885ab0c0715fc2bd8c7f170e320436c813f09e21c043fe850b10c207fc4904601827e1ff22fbca83111e29f453c838b072a0e4436c870114ae287c51f88610dea04fc3fe833b0aee206c0ff821f042229ec2f185c309fd17d653f857f191117c62bf8c8a8b7f15ec64345ab94ae15fc60045a98256167e05e80308b0f295c2bd8bfe86330c6418f80de852b032482e4117852a045a2acc55d03c1152e1c8852681f71ba4938936b01f6039a29bc3cd26cd149e9118b868807100c41b45198d961b3c2a540fb81b61a82054c0fb015103c62e2809501e1005e00b85aa8a13005c29b44ff802e13fa27ec01709f90b2e00b82ca8943005c284440b802e102a031c01700c50fce00b83f280ab005c02a43ef802e0fba1ccc01707310e5e00b83968397005c0e5431d802e0c720ccc0170331051e00b8146893f005c89e448f802e4b9a099c017026501c600b80708183005c0604483802e434a219c0171c3d10c600b9060800f005c003440d802e400a1f6c01726590f9e00b883887cb005c3b94373802e37ea1b6c01726250d9e00b92ea86ab005c946434b802e4b6a197c01706950c6e00b87028627005c8c6430b802e3d42176c01722e90ba600b831a85cf005c3ae42df802e40ea06fc01701bd00c600b8030857f005c8144295872246820fdc2870d7504362b792ff0ae103be341846b021a34fc0fd86c505fe03ba13dc5c50dc64bb2098c1310ae109e6069826d0d8e48f210cc33b02b1070636486cd067e03bc83889ca837b174c9af41b19f664d7a025c04b1c5d06a63c8864882e30e445c2414b83fe0d6a025c04b104505162c0857b18f5050e20784170025027604e8490822313c490683ad0ae5004e00b841d0f3a0654009410f87222e22071c6d101af005c08840d5802e13c42ae8e470ade034c91e8505106e16dc8c686c505ae121427082ad1395034e00b8e2505961c5204bc40f0a0900fe01f82bf03ce025c88d8294818b1c047258f1880d711147c040698b9247aa033c4451e590196367850a8047167c75a40178046005c2ae810e8047005c0338065027e05e200bc0c501a646c406a801700ca019c062893302f6) (ReplayFast.packedGroup 6 0x31e42f49035261521265f689ba9083077c0bd474d83921d3241fcd871fce11247fa47f98cc21fe432d483d82b60dcc05d449982a2126241dc6cb1a9e0afa41cc117253d20862bd8ca88e1f0374387480fa62e196a039c373262e01ca1fdc0d9018e0cb2000c3d300020fec3ee429981b2031c15792050cba098414c828c8fdf0dfc71280308e930abc00242ef8dba0bba322c5d90fee07c4352445d88d219821cdc6670e91046666081190736161466b401588ba0052247cd75091d09be77a80d6834719143f741a19a3209bc0d040e9964e15ec516403f9a8a36146cf8d251ade35646a880e9034600fa3eec80f0fba11142278fe2901f3f746be84491fb1123e2e9848e8003347468c84451ba6000440781a31c61123e7a5848f0061207e7d682409023113c2248fb6901f38fc2228e408fe3174c40f43098612037a3eecd7f0882360a0dfc60b051906ee0dd81bf1a5901ae035826b0fe235cc6bb84411ae11e6e3ee879a9017056c1b9920c806b0d9401a4803a40a1df431e4005800a19723fcc301055d1fde32e865f0122035a3fac99112fe25ac47a888f0306260a322c26b04de19123f7c7e904ee1fba3f9ce65080901ae0358d651abe11046b04645a32e35ec3228d6a8fe309bc035c06b089e11247be406b80d63e123f7cf671e6a3db23f6cd71088235ca3eecc930fb91fa668f8d628fcf2c742128b34814f19a411f4099814e02623f0c6cd08091f7e36f92828fbb324464d4099998e33ec2c98098814f32fc05380988fa3037487a479b991e325a3b0cc9d0af62a12396c72d15491afe35f8a888ebf01c44488dce8e5b267420a93392282014400b8aab0146032c07e847920e9043639685810ebd00b633d86f524aa1c5409884b508e6043401681968353206c41781a91ead1d6e33d81850a6e0d9c7ba80de8ea33894450857b13791cae58a85811449116e2c187d108b51c4e554857b19b51836512857b1641161e1bf8354893f127c1f641498db20522139c0d317250176139805c822f18341c5811714c6161c2bd8521185518361c581170eb5161e08b92f284170f74357414b8cd219c46234117822e052c1c5820b0e6a1484395420b8716045c0a5858700c2082c2df45878296045c2ae838b0dfe1e6c21385810859149e2ae80d50c19045e0a5838b022e15742908751027e143420387610b0e1e0c60a857b14b5045e8eb814b0716045c37f85bf084e16042bd927d0a4e489a08bc14b07161c4c37f855d022e109a3eac3050e2d052e1c586ff0e76052c39a87da8e97297c2bd8c248b3b26745528d43026e04f41f3414b87161f743ea87dd0e760e2c178813f0b3a1e2438e874b25a61d740a547dd87161bfc3edc1250afe109a3e5c7cb26f11f6637f81250afa49f23eac2f117f9167636c86ff0b3a03cc39c406580ca0d6a3e9c3dd26911cd64ce813f0e691f3677f87028f97089c00b47c98a4e16fa198c3310e351f1e712899a8f6b33642bd8aa68f371e7c29593b90f62105484884f10a1a1e6c8a047b38186033c19647b1933a2aac30f93b88f5b19a478c479f933a172620a93b9254e187a0a4c5c902911c0e2ae850d0f3e026c3814117822e1e0c203892b0af6489a3cfc55d0a0e05f40bc84f503ba05723cec5c7214d1cd620a85cf0f121cd4285479ba136442c8828f828f2f2a442bd8cba897f12fc5d0479388260db2105c20b0e551e46262803a8e571cac8e3478f857e0a847f045cf9a8626742e78aa487fb10ec1fe85048ebb1b3c3ae43af8d920eba3c5c4d509291e2627992e080bb017484e47838a8629b23b6c74317b501a637180688ed31304813475f8af62e5a3a7c6c70a3111de23b8a8a8db720dc23980db1146450a079c3b901e50ebe36783af0add19be06d866e81e7189c31580f28a83107428641cf913a22620d3c6cf09ea13cc1a5835a81e7150407981cf0db6034c128833b211604fc3c185210aba1db42868a0313ce150c0d346db839e4ef409f878302a223f22a0c0f305e215044af81468a830ed436d85410e0221843de874f0afe4b222a0c13f0a7a1ebc2a040f38ebe03cc0e7c33b0df209441bc837d039e1da41da87fd22561dee0b0828c8ed302e437c82510c0e0cec1bc80b5093e0df40e7834b00860ed43b440b5819e02d23b4c4b30c4103ce3af86ff048a0bc41da87890ed21dec07983d3027e051c2ae808d011625c44b48e3d115103ce079870110be40b41c58bf7186e067c60e47698a861da47ae4789876a03cc3c4878b07a604fc0a3855d011a022c45c897d12d238f23c5c70110ce1cc41c58c3d230e2d423c4c5431eba26dc0a3477ba3ba39441888b448b4f169c2bb857b15611d7e06986f10ebe1dec3c4818504a2148409f81470aba4d8c04580910a1a14642658665092212e4356876d108e1b642a188628f131d7c3c18e250f0f3bd44cd4783827e1ff410880b9057e04ca3bdc75f0eeb0cec128908a8ebf0ed43af47738aee15fc54d475f8de21d7c0a3876f819a039a3b4c38b0ed11db60a388950af626923b4c949028d1d7e178838b1eba04fc3af8de7080e1c743ad8a6d182e15fc52d475f827e32bc394875b0ebe16bc3a58311009607fc3b3c35b0ec71b3c970875c8eab1d54674476194c215ec613447d89e211f42b7475f946215fc5a5475d867e050405e836c8eb730dc2bf8a628e33)) (q (ReplayFast.packedGroup 6 0x51a15dccab25a611d20d3c0f301ae0cec09f87fd0dea084422f80990ebe03cc06b833b027e1ff437a821101721f1c0d8411385760dda06bc113043e08440d3809901e611541da813f00e60d0413e84990d0e132c06b848f1a9d132e0a7860726a24c1a24cc1fb207e203c32f90710015123e05a800a88c3030432e44558226087c1088099076a04fc33783f7883a4e0c1b98850829b0cec1be91370299044e30080f281af035c0898030855f48b42b74299806211bc0cc41cd8fee023c06b854b0061069e04c80f302e31bd429240f38132000408b83b5027e07041ad82110d06149436289cb20e21c6a04cc171067603cc0b880990a7a0cec05c813f06b607fc10882f10a1a141c20383f70d8e1b2c27a81a703e20dcc0478661039a02d41bc82370ea20cf429e87af0bd2206414c88130b8a17ec2dc857b0f36150c4d241cd819e14f428386cb011e198435086c70e29053619d83790ffa0ed4895877b06f904e606b80311f1a196c3308697055d02660b8833b013203ce37c80f30ba61b4409f8d75034d02661da817102721154108821f029a07340ff82f1067a1c04430881b0846051c04c44238ea2278c14c41cd90760cec09f866f0846053c8c4819b01b207349a78748829b115410881ff02e204e419d8499091e1b4c37d870110c2217c40d882f205a04fc2908de7080e17a40a687530eaa349c38c8460893313c47128455043e084409c916f028225bc34943419c4a13c48b7803112de4e0a04cc33d0e02217c81685a7146e16bc6938719013104e61da817102721154108821f068106c60d380170da241ec0d8448f89e219b492f856c868307fc37a833b027e117c1a0819c88bf38943368de720f610ca1a0c751129e0a66452857b138104e609c8455043e08440b8833b027e0adc3c3819d8dea0afc00b8433029e46241bd83cf033504e622a81710dea389419d821f053204e40ce84f122de0d0420e44558c0205c214cce25053105366828d0f18e22d840a68d0a889f147c32e44458cd64afa1d5c5d327a90da625c81a88683084405c84fd12dd05c608b8171056f051c09f808f012237549b14171822e0ed4000873b056e1a3c69081710fe208143ae42b78e7604fc17880730f123bd439c8f5d080e1d74390835b03fe483a0dfc4f122de389400086f10ba619b419f8341028215b41a581be837b3ecc0de429981ae19b2033cd491e42113c03341818b9a07f440541199d7a34ec2228ec680cb0eac2b640018002019431a8119025738ec0a3411980ca04fc1da811902560a241ad412b87a61b343b18d4f022e31e424c4119876a000409f8631048a019403984070f123bbc1e983b903024bdc37e8299034e1d8c283835b0da214f40ff82110696170c2ee848f12de132c08c8167056e04ac93091b4823305cc1ce81ff080e09f422f84b906d21acc6e8845526162aec08c8f7888ab2184433881b0fca179422a8a93084a2aca22fc1fb08be199408c90950b4d132e242865303f50a664a6815102e50606315800080e74d740ce4065800204fc3188eef07720ed403284cb23ea4e0c0d381470a0e157c41c862b0dfa06c4366835700e602ec0c0804d053205ca0c0c1e10302450c7d6429985320572032c13f033a019428680c3019a25342ac8733851205ca266c4cd0e6d10c60e38296884710c42118854895f01942858211043e20ea211c5db08450f2e829828c806f12bc21e4001879608841ac8037000218dc2ad92fa8d47106c3c945a98836104c1b68497827e0d6a01bc3b5077200043168037028e045c06780d10d450fee95884948797000409f835b0d9e4d8a0cec1a70a1505fe78b83e31f6100de0008d75028d00061fd83590422087c0008ef5006e0afc968403787720fec110819d076a084408b80011dea0d5c10f835903fe1e2400b82bf080e125c39987670b5205fc01b87bf0f8a207443d85e90ea61d646218d11079633b201bc1170ff215fc5ae8c6b19fa30ec01b8cf68ff32afc5398a3b26962b0a3b3c39d0add125e08b92ae87f331bc1498b5e833b0fec108800107f2087c110835910760672247c53d0abe212a1fcc357043e08441da83b90c5a123c2e987f908d63ecc1da8221048a3bd41ab821f04220d640ff83d3002e0afc20384850a0e1b4429e86d307f2117c08c85a7241e125a22fc289107d0fe61fc920f18f100061da83b907f6088422f83590422087c3b3800109960afc0cec5070abe18da000c0ab09ba142c6f3801709e613d4277819d01a205443fa843f051200023b3c1170c5a4a7a22fc3b907f6088410f821106b20ed422f86938c8a19be41d850a8c8b10749c183730bb2215222fc221043e08441ac83b51aea174c00b938306e6198422f906287f70fec77a813f0ecd0fee1fd813f06b61b2479c442381ae191404787f687f70fec41c43ab875619bc8c943fb827e0d6c1a0833f0d9a1b2436783b5077202ec42d84230c6e06fe7d981bd0d26142c1b9804d037e414c1fd815d02e5108e313815b084620f43a4804d26820a3242ecac10b0232da42dc13f06b61b3c76d4043808607c496546a38d46023c1e98a07120225e450a8a0d18f227e22f1c5c50bf226ac2f147e18d9e1f8242cc22102b5215e2ec81138226117242ac24101ba1d2232ac0c901961a92322c69d01ae1954067864490a31764407484b87f2) (q (ReplayFast.packedGroup 6 0x8a437a8001079a1a6430380430272085c1148001027e141c15f80c302a2484c0be413980ca1bd4036833b0efe08a4303821702720df40b1865902d20cec10b82290dea000439a819d0bd6030c9a187f509be019a04cc21106b20844039c55d0bda1432036c2f10772019437a8073042201b4000813f03de05d46f3406d8772026403280730c1601b204cc09906b2084204cc06506760004194821100e61bd404c80270032030c0688d75046217b439a81590fea01fc28684e10cb2019a04cc00100ca084404c86f50de61902108c60100c907561f384fe8383220c4644139a3a604e20dfc09f081903ce1b380f305ce17020dec68f0ef901961da80648363174c3479065243d060e2e686f10d1e4f520a6c6970d2a037a09dc389189103a634793812781019617883b900c9039e09d858110410256394838d01cd019603286890129019607480950de200040a6813f1bce05d40f784fd00c905d671285cb0d4619b20a6c175029a4aba0bac0010c8202547af80950de211f40c280e9029a000434d855d0e6a04fc9e4850d052e05d40ef818301bd0536074811682572cb42bf8a2882432cac2bf8a2681d3025437880e906624812074c0950d1e1bc407480f180021902074c1bd13e9039e39f872a812b0ee404a40a587122c5a04ac095029a045c073813f0d9212ec05240e781ce025400083af029a045c39280e9024204ac1868203009603c20a6c09501ce00040e0863881cf025407383570299069e6e4872c829b1b3436485ef083210443b7836c81cf039c1ab809481cf02541d786cd01ce045c0c186a30bdd039e36680e702b504ae08b812a812b04fc04a40fb8aee288a078cc7314e603c462d4095812a04ca055c00101f502a602391d502f90256039835b0452085c0d3800122f607fc39a9339015610ec0d881172676053404a80a90bda379a054c117024202a42b341b19cc217b400b41a780021c0a04ac095145905369a38472812b2cdc5678b03162e2c443f38293012a37da09acb310afe28b2099c0010c7902a608b830d015204ac9a482930f4643dc7fd8c2f0aee30ea095c389189d02a66398bfb18c6316c63b823b08b202547b680a91be504865a78ace81f74b7c6f340d781ae1df205cc7730f69026699c801e80e718fc000c3b500e618b403980b90eea000405c83ff000202e404c8f09255d02e6039862d017204ac03984f11c4a04ca05cc12b027e379c20380990772389405c80fb00e604d4032876306b607fc31581210bd2206441190f70f561274077814721d60a4c8118c50828f2afc2bf8cf682432adc6868b5f07f233b46378c4303b20c440904135825601cc31581be8257026407d92ae805b3894036875b0d1e00b207dc52101323bf40a340b98c4e01ca033c1fb07c6019a039c3b5027e04ac03980fb0dde18d405c81a71dea06c2095c07326e603ee05c8073000218d407d40b9843e04ac0d381d50772215c03986ef0c6a084405c813506b209bc1fb814c842301cc3778635034e1ff477a8210843f07549b98072842309f4303834a83f735dc40887ec83ab0004095c9af00e70ed403940f386ce1242077ca3b0afe2d72039c07303aa03bc00081a702560f9471284ca80e704fc0d380f301de00043fe80730422087c1a08099056e4aba0eac13f01de00043fe82210c6d03be1dc80ee839f1bd435540ef85e203ba052c33f014a1d8a077c1d5034e136404c8735027e034c3c48073080e14cc07787af1c4a14f43b1835b0696073c2428836839f38940fd86650d16450c41b819108ae0c7428f8805039d14ce04c92af03ab069c09584d8814b02940ea451f956e15fc67644d989b218da27ec13f06b61b3c3b193631de9136639a81a68997026495743318a4a0cc20d3c3b5034d12be55d8581196511562b6847301b6228c2b74423884a178a0d3c4550846000419d813f034e3674032449998fa1604541448f9972160456144719962160455b41b186761ff41088221043e06c222ac13f08e2108c000833b0ffa0844110821f08aa1bbc13e8379016a06c222ac47101320ee422a44759aaa268a238c423027e069a22fd1e31a210fde124824d0e91069e00083b9034e1ff4108821f095e0fdc3224423827e108c22f847100c90fe61fc8d0880cb13c40328de688e308846ce86cf0d921b342f7856d07ea11cc25a871488bf108c1dc8099135e11560c18147253d108e15b89af0845060e50388b512f224044d18183138d108e04c929e83ab25346ad88b512f2370c4b140a584c207543ea404f814a013c2e04331a07208d438b41cf9a2633442998ed681af0cc42b740998772026406b81a784421802079c2210b9d039e36786c901760fd41d7847101b6039a06bc0990442045c42c91d30b51026604c862b05e202640d380f301ae04ac29e833b027e1ff428386130d8e05440be803d06f202d406985430a8a26a206bc099034e04ac07981a701ae026409f87fd03fe073c19e83e51c4a1c04430881b08450f9609f87fd04221e2405c833b057e0d2c0a7918908aa13641f2445583f64aac1f2d1b50e65073e09f878901ae03cc3fe82110bba01cc05c833b0dea06c4368845f011a022c0a885011bb2073a15dc67b07c9069e17881a701e614f405c813f0a0e13cc2a041a7834e0cf4079813f0ffa07fc06b870110c2206c15d85210846) (ReplayFast.packedGroup 6 0xcc4303840d09a2083c10d82db0062032c9eb8f6286830edc0e2c249050613c4712837f024e1fbc1cc809f029e14d48da81728337016c1db80e280b7028409e841700b5038e15f80e30d8a0dd419f8031073214d40b981c512de066a19fc40f040a11a43f940e3857e038c1a3814f026e4d6429a40e3857e00c4071840f040a11a473287e084a70edc12983450a51094e15f864702de05a43c48377130a00c4129922d0a690b4610783ef0732053c0b98377052a4c0a0eac1d5081e11a4168849286630f3437a828d065e01f4206432f879e1852159c5df00020acc34f432d83da0a3218ec6690ed6029c1b48874862f081432e82ad0061093e37f8aff0002093a173c14d08c90b4e51e857f16dd0b1e1c582c705ca0b4c16cc00105e204fc38142d387160b1c1c884c884d709ac4e842c7858e063c08b40138f1213c46f380bd0025066626a923e8323135434091ef2409014e71d84d508d641cc2488053013e0b6416986bb035a06640c880c0828713c40a19072835319940d442e58e9615fc17240fb8c1a15fc07d42e58aee2972163c2e5058e00041c592c685cb1bfc16380010b02159a163d27d07221cf202cd1f500b10ade1c89298856b0924845406d80da1804086869f0aba013c20142b384960432153c6f50d1e09441d5420384060b1a151c5d307d901b6151806d256d0a8e1c886ff00021cf4216429b87220e2c5b542798b8a2074414922113c5094e06c82ff08c1092e2ae8402846b2e742c08a4a83f316045b441db8aba4f220adc5d702b507562ec845c812f13cc04b41cd935e010a0adc3490495056606e854c8267107c92d409b82d6026a093c27d085d046e08d83da81af19ac78c404f812a013c08e80d7021a172c2f78cdd082604ca08ec04f012a1bfc313841f023a15f45e585270219047604a80d7009e189c20f81310c464a4437f812702b6099c08e85450a862f2c92881590b7d047637f8b3b1a9a219c2bc857d0e622f2c2ae8183072204720adc5cb02b6106c20986ed06aa06741f6412781ae013c31380950dfe2cec311841f02624a4437c85cb06861edc33692510a8635344338731039a099c3d68391024d07361a185cb02b6075437641839c4a13c4495832b0dd904ce71284f107d903a637f9329179503162368836809f025434f80950aba07340c1809501ae3ba4027839101d1013e02780d7068602540e68ee9037a157409980c51c4a13c47a3892b2286186c20986c3049246cc15082a707620ddc0b0828d22c60cb20e6d1d302b6104c20d86c301ae0d5437f804f0c7e02542e681db039a0eea074c0e90a861af2074cb950b02290a027c095009e1a7a06ac39101d1013e04a855d01aa013c0c1c183021904c61ca88c0809f013c1dd40d5812a035c11a80d5021b0e4408640d58836104c0fc8e2501aa04c211dd3350a090846368867d0a0d04c620d841324ae1b0c1d483e70c6204c410842358bde1b2c28142218732379a108c3430aba13c48a1866d247a15cc1d681fd04a60dd44208f6083ef13bc2a984a083b709240fb41cd8492076a027c15b0826106c8e986c30aba0a8c0e68211009e3d1a108c5cd0cc21a143be41f9a3a61b0c2ae82ad0efa1acc13785c083e30e4413441cd8efa1ad416e41bd8db21b5c33c41b182c64d3a0c1c8370f5e24ac1fa86da82f3104c28241598b961bb40ac834505c9056637c823520ee0ad415990390a3607e406e87a7070214b428c40c5818a0a6a0a2c15702f24ed4026932682630f540ac4127977a15e45d0411d970a2ef43d68bc0818b051406284770d7e1d843338148818b16042bc80c5153a199c54f40e9a5c61514911402188d6008412080db0261035e08b815b082a08440c680950dfe2b9408b815b082617341088cdd01d214f406b91d3012a1bfc31886270dfa060c40f87af0cda047409341838a7a037400282a3057e07c408e8506830321241df84250349049e27883b7069a15b415181b708da1954826842881d31bfc04a8ae5012a035c31886270441035e10881170476035c27885cd19ba189c0de868f01d206c40c182a3039a049c4ac40d7812a1bfc5728095022e084411d87d90c6213c42e68cdd02b6474c1d7856f106e035c236872304f20b7414083190322060213cd199062e16f211dc0950dfe08ec93e4211812a1bfc108862715c909be0ee81df018108461088631012a4ada10fc6b926821862108c211012a045c0ad91d30826106c19783ba84231bfc10f92330422025408b85cd1a861d0c132824f0cd609bc0f984e7024909be37f927d0dfa19b411dc579061d087e108853d012a045c0ad85cd1a86104c20d8f1f1eba474c13c821f077508c62358d3f0482195425880568423025410882218dfe4c2c42f902d10ce1cc43a18265049e082e335820b1cf1084608b85cd1a8602543ec8211022e056c20d84130b9a350c8e9855d04f2087e34682ad0d85084604a83ba841b0e7489388a283ab09540ed419d84aa0b9493f912502eb054c4354159841a4c3c6fc4139a67a1aea099c6ff0c7d0256300809481331acc81f89f4812b1bfc2e7806d01ce148494f406d892e1b3c000813f26c60252032c3a70ac5010e1da82f100da1a241dc813300ca01b41e686f50002084434c86070086019419d86f50452085c0ea8091039e04c2021c09900ca0cec0368211042e))))) (q (q (q (ReplayFast.packedGroup 6 0x5140aa8031001627ec0688029000210fc4cb89b313ba24dc00c80270bbe109409883b71a6e4e841198a150b1a3d6a098c5c512f20cdc2a3813082ab00a40128019004e3f241b841458c5a27742bb81319c4a271a08cc819103640b4422820a822705543b540e99e0a4afa02cc0590f21016e2bf803280b34af403440318062016c954805881c7134c3c040a182a6187202dc03100b2177c02d8079a6e618da02dc55d0c9602a40794059801600c49b985df0aba100c073403180b204dc09e81b3001605d40c2863500b60cc4124803106fe4aba02dc1b3030a18d402c8175026e04f400592af0642161c1db84f10fde083c12481b9051a1b140b081fd06ee0a7c15740598366177c02c86f5014218ac1db805b0f120464292833106aa09242ee866d00f102860058059135e03a202dc059135e051202cc1b303ee1e2402d80e31bce142c8a084f501420fbc01883b700b1038e0d983b7001605bc31a805b03ee4abc3c481b306421ebc20b81c501c60a2416840e389e20a340b48377055e0bfc41b848905b9016e0fb8789036605bc315805b082e0d541db81d102621e240c78031057e044c126828301c507de0b78635028905be0d981750f123bbc095816f0abe1434283864b082e07ae10782490f1e01620e8c20f07c1016e3c4850b0d9e13d41f7805b07c219ba095c6f904a2181c1f783b700b604ac24f41bd826e26bc0cd863681d3177c0ba92af017b1e244d784f11bce02f42c38637072e03a20d9c00b030a18d40d992ae8227053c0898534836705d40c2800b036506e61069142836713c431a800101de4a844b781470366171c10384f10ada127422b83370526179c32741b380020faa0c2c17500164ae42ef86370df20944303819b0c5a4aba0bad2b9028b002c94f4131815213bc2a98d4b09f60512095c4f30d9e1b2c363825120661eec1538ce080b309247f0912502ea0bea005c0590032009c00585df025608bc30081308257177c00580590032009c000823302563ba4045855d000223c4047806d1c761ecc6f893c70a862442095c00100b2389427b40e984a249fa070c0fb0726291a055c81b03664a8c4c040599dd20162054c34505690166055833b0dfe010c00080590016177c30083b5027e03842ae93630c961434365801d03d602a419281850c79038602c80ab027e000430081ff01c203a41ca812a81d314f43d780e882574b4c07d818f025506c6332871482df177c31b40ab80b202ac954816f24a21b6494885430e02002c0d8810b0dfe2f2c430881b0bbe278c2bf8200836305bc005805901d2066c91b83ba82df02ac02c92a9036206f406a8701001606e420384f701aa06c40de80ab00b2002c2ef8de7027a07440b781ff04664b4c0f6810903e1074612481cf86fe08820dcc861103606e42f4416f9256379c0b7828d0d720fea0dcc8611036177c76b872f0afe06e20d8c62b01570c6402c86ff0bbe02ac0d7c63701e715743258249068a025c37c80f30baa49fc153815306ce16da055c0ab00b21be4128860704a505b61c8839515c6461c56240ab8bbe26fa02cc00b0bbe02ac2ae80590002180409f92df0a190166055855d0bbe002c036805912560432055c00b0bbe1a7c0008601027e02ac07440e18dfe010c00080e082c7148c11b92dc8253011c90981030929042e1c8839515bd027e26b809f063e042a08cc21b00b501e601882bf00f103a61ca80fa80f715f4099405b80f6016a03cc347029e04dc0e78596801706341dc800b24a21b6403c85df0aba0d0407492910a86046493a806c82331bfc0ff92d304ce0b3c90240e98dfe190203cc3b900f1038636a86d9072a2c7a03cc00b02621bfc2ef807902ae154c1b8863d025210d41a2835503ee0e64348407980160cac09886ff06821be40748689252249445e580d516761b64380858d2126218442f88710cca20bc3fd83bd05e601e410282670b8e1e0c3b28673080e142c282813d02c605b40b781b106f60ddc199834506aa095c50e8853080a13b4231834306ba161c1e881af0232074486480e101bd08162e981b7040a198c1cc80bc8683177c37f800b0c790cae00583198dfe0b6e2ef8640830b1be493f83790c42054c259400b831a002a0b2c3911929049e128832f030a14dc1b380df0632027c085402d89aa0c8401682b3076e0be41bb814f024e0a340b481651a550ace06c80db0d4d049e1f782db0e8e1242016c26f24ed002e00081270df218ac12882b3005a0cac2ae809702f6023c04880cd019e03441db8ea307ae10dc005862082f7157404b82510df2181c2ea83ef01e60a9c0bd834302b6187c368417b87ae4c0c0a9817a854f037418391de82f7094493f817b00f60d52079c2510f7644941a286c0805b094400085df01a60cbc15383410aba00b40c28537012e11e4079935d080e0e44134878312310d06000825106571be43038ef504a713dc0cdc4f106fe0cac1cc859e824f1bfc2ef863705664aa415985df0dfe18dc00081bd01aa0e44093834904a609f4141824d0492016c0cd8341148d094e000832106960a3403e807b04a609a44188407148e24ac0b78de6869700040ff828925a609a40ea83b705a1049e00086f5079a0edc1a483310a4a09f4141812700b6027c20681cf0b0e291a1a4ce25124615dc48f433186420f3437a8525065e) (ReplayFast.packedGroup 6 0x420c3158064805b013c00580170c6a0164003805707e2150c36c862b013e06640328665057610947378d4d10ce20ac2ff82370059015e00b8631009e005c31a800b02ee015a027c0170c62013c00b863500164aa4238404f802e18c400b8635000e002c02d8cec802f001c00b821d0142167402740a1800e02849b98017043a157403080af0476106c209809306aa4d3415080b903d64d8c22a80e68173157437a82ca815f05a42e68cdd012502860508007002e08742ce80a9809e4a7a050c633002d01e636e81e8802f01e400b937300160adc005847080f3002c6558017800e005c03c812702f501e603c801680cb16ac681401780164ae402b80651cde1bd400b82510c0e066c0b6857702a9019600580070e0e005c095837f017101663018ccc80af4b546764017a57218da003c00b002e015c003855700b207c40e5852b009d0166054800780b2015c0038017001607c408e810d0aba17b4495400780b2019400b84d5000e49da032c05700b2058c10292510db21bfc02085430e02219c39880650ed2107a036c391251d019602b80590dfe002c0f880170aba10542ce864b277218fc0948255014244941dd878107920d9a02cc0590c62019400582b700ad019602c92a9002d016602c8057002e019403682230426024e2ae86c3057e05e2032c059002e01862ae85c880b3002c02b85f700b21604240405980ae1bfc0d7801680af03bc030801726e6498c02b80590aae072c0e8862302ae3b8420c81b321160954308850880b3015c077862300c2005c9b9926303a2018400b80ef26e6016424380650652015c2e58041082a3b840ff9091025202bc25c84cf09ae1ac442287a505920b0c049828f0aba060c24980a101e502be14281fa80af018400b937300ae18fc931927703a1015e030801726e6498c31f805709aa074202bc01700c24dcc31f800702664dcc2c09262800f077c0ee8007267a4cfc8b6810e800f077c02b81dd0d7647dc00380af021f0ddc0b385b681e7113c23c40ef80c2005c005937308fd02f69be8edf039d0186030863100c2189c00b937300c202f42ae85270b92039a05ec01726e601842ae85c901ce21742788f4703ee24ac30d81370d921b1436984130e161b0c12481fd095e123c14780310cd620bc90580bd0b0228ec55f80e9055a0f0453940bd96aa32d407482ad265d018603080a981520fca030c0bd001618d455b80172552018205ec00b002e4dcc55b80bd01e6018205ec079002d01862c08cb0802f018495c8017008101860778061017903be05e80170016043a05ec017257203bc6454017a57202f45e580bd02ca005c00592d50c62185a05ec165002e4ae405e81c504020814311810b1dd21bd4928817104ce06c40a44205872247320e2c1c50c6208060b2800b02ef15fc2fb4163872a4c62002c5cd000902f677480bc82ab0e445db40bd82ca151495c80bd02aa0804311833d0e02219c42f882b205a1fec59d92510216443c212858d077a058c0bb4201801605540b281f1872a38ca0aac0bd0c6202f43158165001605542be848082ab002c0b28545067a1c0443081550bea16ac278882f031e1c240f8415582ca002c0aa40bd802e05940e2854525fa02f20e2c01702ca01840e241cfa5ee12320e2c00b0c0905960b292b9002e33e45e592b9001618c46764165a572059495041bd8dbe06f20b2c38f02c906f69499185250505b62bf8ab682cb4ae409a80efa5724ab495c816501de4a7a0b2c57f040103be20a92a71bce088409e80ee82c310f48084017802e0e5495c8017071e4a8202cc1c51681005e95c805917963ba4005805902ca4b5434f8627039e005a030c1610d3d005e03085c9002e14f4380886710561e5c3898069146d059602c92b9001633b494f81cf255d005e2e684150b3a4a9c11182bf002e0cfc1cc40618db21b5c66240598d524ae400580590afa04d42a281331c66018492886d9017b1c04433873102d9016677480590d3e02f402c85450afe15dc20a92a70b3a088c00b8399001a115c23484670c4e2a7c91d8a9c82c31054953859d0446005c1cc84f701df119c00640bd80b215f42bf86a9001603bc0aa8481037a02f20aac391254903be005854502ca219c3989187146501662bf92b90016016455b92ad0c4e14ea02cc57f0402189c2bf857d25720804077820502aa058402c8c9e840b4ab40e7c415254e073a077c57f2572080494f85cd098a03bc81388450f4a4ab4007828f204607fc6a14201a572002c55b41f789e224ac30d841306aa08420d9c41108320d520a3c6ef0836140420985f0805319ac685400b83660ee400581b3257200a40fb82db0bbe0d64025d2a925be4cda005c1b3077200a40fb92b9001606cc0ff83b5026a127494f92af01de0c3402584f112de051a0fbc601036506e612b836f199106ce00592b9005206cc2ef81b914a216045d192a90c8106ce0d9800b00524ae492581b9255207462c0813283734ae400581b9254107161c78ace837300a495c8bcb001600a495c857f249506ce95c85df005219020c2c6dd0cd609e442386af04e209aa0bac11913c505be332855082d30d140e8416199ee15f465a415599e215f465941318ba610d42348130828b081c2114131881e1012018c84510ea082a014c0290062002c9b98e251df900a695c800b0062)) (q (ReplayFast.packedGroup 6 0xed400f803f26460ee4077c5ad159d03560fa835b02d63c7201fc2f7020235a201ed381008603545728711076a00f484b908f05ee038c015827507720394898832724d641f40668101007d00f602180d515ca1c441da803d22f6038c13880f2807b010c06a8ae50e220ed407780f304e200f4071c04301e100f69c0804301aa2b9438883b5199e00f418280e31b0903c60788f5281e7010c5728711076a3ed4078c2c718f103be9c0804301aa2b9438883b504ee3ed40c580e398f24f0408b40d581c2035413b827501a63d3a070d0592315035606a905904ba097c00e80c900fd03566bc82711ab2034e82c917a8087417c02140d1800e1d32067c3730cb503361da819681870f0411f40b5800e1db405a8001166902fe15280048173065414c40b5800e04ea057c0070b1502a636f866915710286242903f01d613748fa93831f1623ea04fc60b060a1a62047c00709f1008e01180be80f3001c8eb4045853647ec5d84031811e027c0228031000e0e449e84031808a001c1c1838f15d618cc31680d31806301460586dd0b8a05d408c80311dae0d44203885309d248ba022c0071216243c5b3838907162b4c5c880a107861b840548b890c5a2e2c33590d70b8a455c17781191dae03a443b887910f601e402288290e620d7c1b281e5047a082487086af10661e141f4849b07c60c543eb88170e3e10ac2cd8115038502a60038b6707162e441c4863315a502863198272813f001c04f80a1039a302a050c007013e000427c8c0915d6023c0508c03030a157c82c8c0481430ee4003809f011e000427c8c09168e02843128c048143001c33586dd01d20ed45f5409f800e000427c808f07122c4404f8b0b26ca40ac58986d30dd60f0c58683b90cd603a4564409f80020e2404f81cd1625027e1c48001013e2c3404783c321ae21ec3e783b915924d840ec8a1e813f000400384f907122c443758f38812704fc97d40918dd618ea047c007180e023c1c18b8e811f000458780070712301a046c0ff1bf1022e0038b6680f7001c95b4073800e2b92036cad707062bba033cd950a2634d2032c0070087010c572405f83da08cc000914880430084118405b90f6067a02cc4d503521aea02bc207066e0a4c72c8819104643dc3d587d3073d013e3048e6480973f5401bc5a31d521444750402383ae008a00fcae91609006e06e9160802312c4352400b8cae1a9a003c0070022002c83c8d23008602d200bc091011e23a40d18a068017004400080070016006c9b980170c0204fc039401b80220734008801b0016001c00092b9002e1be40688219002200040038019018601fc1dc934323a605441da833b01a23894300813f0e6a05f426f87f50bd6019a00dc00701a2033400880b50676000406780c300163d841bc86ef0002034406780cd01863d840a8801900fe00041dc83b50116023409f81c103420e5445a401791aa0e544f640118022001c9b9800b002e38944ce810d08e9005e493839113d900460038011133a1f1c0034011800e389400589cc800f004417880068023005c0088623006d0046003813f006e005c00380010c52010c37c833b076a0d6c1dc801b003e004493f837902a60be41eb903d0d6603743d3874f0866142a008c00b000e000400b80370c520ee419d835b00361be41da804304ae4fd401e801100a206e42c881530cfe07bc3924037802e001c01b804b0c4a010a025c017000e0cec01b8e1b0096172c19d8217076a0672025c007002e1be401b804b067618940a0917d06b20004770404b802e1be401b800706760d6c2e586d10452085c15f4037a57203c40034017802e001c1ac8601000d005e003833b002e00dc1ad82170452024a020cedf087a399409c4037800e005c95c804306760d6c1148217076a000415f93390a0e016c0a782de802f00dc00392b9008600041da8601027e0ee4025800b002e04841ca8ab71a22333422f8ced061a443c0ec90b0806f001c00092b90c71005e566839516bd001e01b800b009e4dcc00b8057000e15740c187b100da15e409940379dd2013c9b98017000e157431f8071076e16ec31f855d015e00dc0ee809b16760104032842500be01b402c83d710d60c1c40192110ce2099a02fc55d0ced016659d806500da164c07182e91f8a0f747f3405783e211fa027c007031a013c02b8623002e013c02b862f1796016437a805f0ba20d14336857700d9017e00b8057000e01641e686f5009e18bc5e5825b065e01ec20a805e80b3005c02780570c5e2f2c0038059155601ea032d2512649017e0df867e80b702840324059809e005c02b862f179602bc003807b16760164020859d082a089c3e5813707320754133805b0fde017a02dc671037a424c9924057800e013c02b805b0c4a085455580a880b7005c31f86ef0e0a001c0278057002e18fc02d85d1028d01b60368bbe80b301045e580d50a7e4c9202bc09f002e4ae45e5807b009e001c02c92b9002e105428581370336015a057c10b2665027e00b809e81430a540b3825b0d6d027e95c863e80cb05cc33a803d263a0dda02dc5d1042a17ba02cc6cb19ba0afa02bc0e1255d013e00b800b03e24ae4005847f002f001c0c68016805b0fbc16e4017802e18c400b8057009e18d40058059005a016c0388e6e80b70fc42a18d4d10be1fec2ae840302aa) (q (ReplayFast.packedGroup 6 0x53a074c085010e375c3e2887b26020c8c028808101d215541dc8917110e1b7c2c083a302de244a074c0810133024c052406f813203c403783b901d101be3df881d01020ee402980fd0c52243c037891281e30ee44984099810202644eb93730706257204cc34f0132005c078409981020e3c04c863511a5026604080530ac2100a028c08100a2026450083b904d20e3c31a88dc81330edc09d8099010a021c6eb83b91211026609d83b700a2044404083a512e615fc04c863526e6231c1c2893c8277014404480870f8220b43b2865106460ee409d80fd926203f44928017014904ee040813b0c52279209dc0810c4e18a407d41118102229c45581390f8220b43b2862f113d01461db8089010e01442bf88a7027a04e2028c3b70222014209cc085010e375c44641118112021c326882d10f220d43e28081010a375c961809926e624f2028c08113a6156c02840818112021c459813b141605042bf858113b6268429387c9142626c436f808111fe044450291d9078204e2088c141116616040c789a081030504459857f13b6149c5098581134204ec50580810112020c04383110f1a1e8c3d590f7104a213c0a9864d12ee2814235811125e2050a0a0c8b30af6271209dc8b30276005c4f58151140a05043b288ff106a0edc3e2815312ed05460aa89c5116605440ad83bb013a055a0adc155138a22cc02981578b0226820aac57b1165054e0428087074a375c49a81cd1425054600080d511cd053e1c189448293001c4b3414787060292037c06f064505063b288350f5605040a389350002239a0a3c083010e080a0a0c083010e1e5209ecefb0c9904ee2bf89da82730edc4bb4133800e222207ec57f110d01e603c80fd17a50136286804d0c1d04c68088edf203504ae2bf80a4804b00949c141299a72368c28e8d94801b1ec4006412783be135c98a400d812e069c20a813d12560032048c0912055009601580250c950496802851d1d95042651581090afe2cba090c007084d03561c780d48087001c0214061933a018208ec0070acd045e0038ecc81fb001c8ed400381fa000a068c6d701a10456003824e821f083c0ad410d800e4a2a085c007061d04260848b250af628aa084c0fb0a422b8a07dc00715f5023e003808f15a60e0c575408f800e023c2af9079027e1ebc38180fa81e718d401840f18c62027a072cc35078633ca052c0e5178a0294316809e81d3029407286291789039605280e5179a03a45e4800716de435c5c388790e6221dc414866b01de035c5e18b990a2e2e9c31982cd15b503be2e2866b10ea21dc43c881b10521cc476b90e108821ab2074c635013d03964d780a481c71b9433580e1878603a206cc4ef02620a8a052c0070249027e04f800715e60e0c56d409f800e0e241c78b6e8133001c04c8c6b01c2026463580010149026604c863301c6027c0528c6a813f027c79c855f0dd6036482d409f800e027a052c0070149038e00080999602001c04c40e196020e345f840d998ce18cc31a8c6518d2315c79c855f20f21b1c3748c5d18da02e643782b881673b5c40c902d21ad02965be838717e1027e04f80991601027e5f8800116fa18d41c38c6a8127157c049409987122fc204ac5610b7501ae22b883680cb019425184ab2011019680384a52029005e2ae80170b75013e2ae85ba802f02542f6801721be1e2a00bc631012a138c311862f0132013c26984db0b6a1ae4359800715ca010c8bd811703ba08941da801726760f4c184404f8c6218bc03286310c5e01cc31780a501b2188c35d809905660ed417c8631012a027c27185ed009e1f740358007003d013e059804e814b18c404a810505aa44c42ac85b6812b18bc05c8001012a001c1a780cd014a159a068c6dd0dc6335a060c007085902668e9809909aa038406080d081c349dc04c408f811e2c4206cc631011e126206ac389019902662ae85bb1c8e16dc35989f5013207742414099818216dc35989f50b7617348d780d50132100428240d58efa0aac7aa40d184de1aea060c0c1000217341dc855d043d030631780b98c6201ca04ec0d101aa11ac45e81ad0212197c05c81930d0e0304268809c81ab0ed41f540d181a211ac1da83a881a30eb42b840a58b021cd405240cd800e2de4066800705b103360038c3b0afe299a051cb6b16f6164c5b6407f8b022e82006d14101464904006405d800e0992028c2d72391011e54c8425150500fe1c48c54807b2b7c1c18af68073010c01c92f905ea4e9c18183d90c22007429c807f01a100e601f80e1007a4e04021805100720d3c1da801f1ea64c8c1dc8f1d01e2361450b80d5220a05ac12c835b1c7a0364148403980a200fc070803d270203347d08fb51ea64c8c04382e101a60b741db8705131a1bac0c5825d04be3fe4015802f01b203740ae843f1fca12a402381971b0a3bc401c80ed0e820172066c03d0086007c0668051007e038401e9381076e034c00e8df101461c1406486eb04bd034e5628383158d033601f905904b90146069803f95ca0ee4021803d27022b9438883b5003e00fc84b8fb5199e03247d080ef057a383402880a2807f010c01e938115ca1c441da801f2516038c2b3803f1b0a03c484782f700560ee4072913120fa033477940f180723e840f38fb5264613346f7403f95ca010c01e93810e22) (ReplayFast.packedGroup 6 0xcc05a804d0026073429380810af6055409d814109d6081c043827b0cca0cd491281388027022405a8013024e008404e8636804302042bd814502ee06f409d401380f202d40108013010215ec09d80810af602240268593010a4aa40ab40139c4a004a010c16d028a15ec0408013813a004c205802080670edc019404582ae16040b1403380660114029405982323b5a029c04d01ce149c0a28581029d0116044803300b201141dc805280b305342c0814680a7014c2c080c080a702d436e815b02ae19ac26080c2808b01340738017049500ce02280330101011605a804d0a4e1f240688089000e050c02983b9008a01620a1c0610c6d016609380b5002e066403c86650d6a09fc02c8826826b001c09c4061809a04d403080a2826b10540268627007605742ae857b12560202026c04d007604d2026c00102ea001c1c187da80933dbc28e85111d250066821801d003201242af804c80e3001c4d78071028605442bf813882870734038838302e901162128044806715ec0194071a5524d940a181cd02ca05cc1c1807102cd050e2938579010104f601d8142824f001c0a9803b070604f40008268815f049c05740eb824e03aa01fc127007d016e093805a808f049c0234177824e16c205ac127016904d6093813482eb049c95040e7824e039a019c127006505ce09389a282e3049c457416f824e22d20b6c127142905a6093854882cf049c6084165824e2e8a0b1c127196d05760938a2c82b7049c5474157824e2b020aac1271475054e0938c4e82a3049c61d414f824e32e20a6c12718b505260938be8828f049c5394145824e2b0a0a1c127162d05060938a50827b049c59b413b824e2a6209cc12714cd023e0938c4f18a219a462a40298052023a099c4f10101049e00382c6821715b404040efa2860202057c00724e501e6057800100f101de03b808881d7299c3738a98817300ec00f408581de485201fc6650cd600fa041c4c101110206075810b0272022431a80070102020c5b6408181d6042c093813901124d9404085610c6a18cc099902b0dd61b1c2aa8007010a0e0c61480b9182904e601d800701d62b641c18af08267001c07591fd176d020e5de86330c5a2edc5dc808301de435a093c0eb0266051c2bf81268267001c1724127800e03ac522838314b903ae0938001012603aa093c007000200ec96c40eb80762c9a06fc55d0c96176c015801d2792049c173814d01d6037a08ac44d011104462258088821b114404440fd88a60222079c449011103c6622866b188100a601486710cce343a047ccff07363402014c0291a0d0226044803b01e6023a018c031014903ae15487f681d325a449f40e383924bd206ac17f07ba0f7c787400b860247dc00540cd81aa00040668baa81ab00ec58c40cd800e0e0c60d405180a247a2004c0510011028e31e80170c7d022e32a869d002212c4075852e8113001c122403fa78202d2018c031098612fa01dc389071e0334049803b071e022a01dc00701aa00fc07480e30aaa0e3c81585610d8e1bac5b9808916d61c1c13486710fbe06f44158829014621e44238e790b6e15b41e084b916ca00ec1d48b768113001c1c780e9147a022400380e901aa038c1c7902b0d8e28f44b781f881d30d3c04980cc80f71ae4194403f800e01ec0e68115012600fa03dc00700f60e3c5bd407b81aa098c03d8007071e4d945bc40d581aa038e131810d019b0e5406640d5871e001c04982d2811315ec04440bf9eca0d4c73940998b12164c60b4089800e0e241c78b6d072a024c06a40878dc60512042c0071859020e4d78081800e30c40408389165102060008bc1000e4b02037c69d23ca0c1c05f87d080b72b0455f86691585003e2e9800e80a3001c02d805107220e5448380011189016e1c5805180a2016c037800711e501be02d805100de23bc0008389117501be028805b000e0e0c479405b80b60204041808700de0214044878d0f56213c2bf862d135e0c8c22289e0811301bc0408085011215fc02d40898c6a275a042c06f010202140448083010e1e343d5884f26e64d943168323257e19ac074408987064dcc31a895c810b001c03780010102241c00093650c5a18d449d832301c624c2037c05b00de02140e981d911a60254040408580de016c0408085010602242bf81ab11a615ec09688fb119d02260378087000e23143bb90f71ff6231c1c183b5117d01be0038083010e0c34044806f05890226003805b0102074c0ec8389012a2542037c05b0f521de42bf8081010a020c0d5857b025a0e244a888fb1295016e078806e80a3014402d8089112e15dc44d408980b601442bd857f1371016e040936500b622dc028857b1391016e02d80810112001c4a8838301310226040805101120ee448e93730706252a044c57b0112202407e40898102014444b8085011215ac83c889281fb1f0c1db813880b70ee402d80fd127503a61c1896680a3014407488b7039a221c078c383026503a6028857f01e203a407ec383029103c60e68527014a0e0c003895081d30ee449d405180b60142037c8870002220400383891111016e1db818d0afe223409c88930f8a016a028c3b700a201bc446818f0b0225b2037c051010a021c6eb806f01d202140438dd70f8a21ec9808323010203c41c7862d110103c60c780070b02)))) (q (q (ReplayFast.packedGroup 6 0x6401681df000201cc07f81070182036408792f9018e0a5c32a8077080e03e405a807f0d8a1974248845700260034021802900460e0c09140438afe2992014c3c30706010a009c0a5001e0484072812710323b5c38e802919d6004c5ad4127a05a20949368cf521ae30da090c023023f0e0c60b401981ae03fc08287990659002600c8008823b18bc00440a18142002208dc1b50011045e14e80088227417c004410fa1020022075c98d0011039e314800881c31bbc00440df8dd6002206cc6350011035e3168008818318cc00440b58e0a0022056c0ad19a902ae1e180b480db00ec003806c80ff034404480ab022e00ec04480c1070601fc50c40c1801200ec0038089143615fc8e4809e8157002406880ab0c5a001c04480430706312c00480d10156157c316809b00e6001c6118047201601142db800e8157002431a800701ae0f0c316863301561e04039855f013603049d580990266141438e84070471030660f80c1187102ae00483df07ba0344003808916e6311c61f81a500e61ac4422884d102a023c81586c701560edc5a6408f819a30d404780450b65035e004863501a2001c31680d70706036417780730abe026c60f804720163f8c02292f9246a479461c900f20564c540a586c50616197462640d98012035c1c191c9001201cc066855f01a2001c61a808f008a406a06bc08901ae01fc52540d781120bbc03f8a4e81a326bc00440cf800e30fc1c18bce812300240448091013d03162af80088087010c529409d81b6032c06e809c80230024312862f13ea056400885b68187022408b400f8112003c052409b80e64bdc1fe40438012026c316855f0086002403f809b0c5a045a04dc009135e026a060c047008a402a04dc07f01362f54095800926e618cc5bd838915cd026e03f8bdd0136074c0ec804f0149026e00485c5013601fc5f385df00e62ecc371855f0afe02949b98b7b20561b1c36280470a0a186c20380250bc2206441188130f9e17f42fc83610cca199c9b08269168606dc067409b801201fc0388635022d01fe03f812b2552026a03cc0090ab6164c2db805b00f2491a04dc07f0256026c2bd80090ab640ac36385050f3e02ee004855b0b6e028402d409b801201fc095855b0af604cc9dc8090812b002404d809481730244004407f80fe00ec2c08ad4815f201c004407f80124a6c2ad93730c6a18cc81586c70a0a101c03f84b9239101fe05780b5046a01fc5e883c305dd01fe11c807e816b2dc45bb823916e502c68158008815f0024375902b253502a636e86df0199028e6cb8d910ad2350204ec48300b5025e00680831629024e69a83631afd023e0668c350b1a312a033c03b00ce34d46b0836515dd02260498008810f0024314898d0879021606a804d1e3901a61e980688103403480d81111b4101e6019805a80e741e40044069817201a2035cadd07062bd2034cf1b013d018e08b8589013d018697c923509c90176099850680b704cc085405788420222029c441011101462238088809b110c0444047884a0222022c53f011100fe2b78080807315d4040403388d60202010c30307b1005e003803880271b84070400f800e4aea006c4c501110026004800d0b020304004800d0b020212006c11d00020082004c009009a157400680811e8e24ac41b84850236450a006c04d0aba003c0068009002e15ec09d814709d6001c09c8339024e01e400b80eb027201343ce8407266e04fc022400f8012022400b8013009a35d400780df0066063c0f180810af6055c0a3814502ee04d400b857b02761b7c0b88643009a16941e383c510ea21e43de8731275e0e841478187007e08fc35784c7097a0b8402880b10455003e0078009002601340c883ba801f01342ae927500021cd43204009876a004c0398047009a00242e98d75002e037c019801d0056043c1568317001e1994040857b0276055c0a281550dbe03840904047a5520132004c04d25520ed4004806100f1002602e8127009a00242bd80810a4e011c0a48053080e1574495405380d63d32023c3b7009a00242bd80810a4e001c09385c70aba3d1c495812d080e178440d8845015e1ee419a808f257d00ce2ae864a8013004c0a0800924ce4ef4039400982ae02240308079024e005c09d817108f601342d2814500b61b7c00484090066210c35783dd063900ce36f902d104a02a438686490b32116a004c6df0b8e178412192310226206426382eb205a02a438680090b05005e009804d1dfe153c1b584ef0b7e1bdc01987c9012e02042bd816f002e04dc18d4017809a00cc3e480810af6005c03c85bf080e004c0a3804700a6049c0c6815500ae0bc40a040538dee13bc2e9818d0175011e02680330f9202042bd816f0a9e025c00986f709de0dac29880d90fe204e43ae804587060502019c017009a153c20180e6802f01342df854f0026105420980e7087238940314013809a07cc009804d0066005c022863f00020302022c013009a00cc00b804501ce022405a80530b0204ec06b88470fc620a402380690b86049c0628087080e4c2429e826c810f20dc2378e251bce17bc08f870b0145011e05a804721c10216000813c8067004c073824b009900860a083830241004e026801300660eec00080a28027018402680130f9202042bd83b51dd24712009c0790112) (ReplayFast.packedGroup 6 0x25402791a5003100261db8113246a032c000803b0026007c004801b0d72026c00c8df900510026089803b0002007c044923501b603ac036800b001212c425b84b500fe008c6ab938d0072164c7fb80511fcd002600080db01d6004435d800909a607847c14011822600ec000801f246a022400580eb002602a408480150172004403f8083004203ac2e080bd003a0062010c03b15aa0e0c576401181b6032c06e84b90906029c0088af904d1005604480eb000201b4005809f008a16347fb400f807601aa006c00701a5002e000811301850006003811300020364006800b00fe16ec030400d81d6002c03f80d90002035c76f800d01aa3c7404280c10226003c00a85150a22163c7444015811200ba007c0d9001601fc00085bb1c160a5a006c28b001601fc00080d9001a382c7c1400d800216ea005c0eb000e12e400080c101ae036408980890b82003c054802100160294018866b009a005400691cb10ee20a42fc85c52401005608a8014801b0f7c04d8f2e8017008400784b9001a002c02380450b1a3d0c01283df1e35009691a8160804300cc1c18c35001a311a00ac043005d003e007800d17ce0e0c62940018002030406b80d902260224039809b002a001c91a8055004a02c436385070a0a05ac2038021005e0604011402583c20002010c00100aa036c06080b10d92009401085b727220272010c113000248d406e80c101ae03641d983b70f3200b41e5401581ae01cc06080d90226022400a802109720454003802f0b6e010a010c01501ae026c039800101ba030406c8113011201fc010835d246a015407a828304c2024c086802f0046010c1b184cf23ea3ae2010c00100fe12c406c80d7013601cc0898089000e48d402a802100463fa4066800b0cd6308a010c00700aa000403f809d01b2035c04d80730226008460f8c530b260f741e0804b17f20edc3874021800e000403f809d0962036400a80d7013601cc0608113011200840138c19019e164c0789014804f0f740448007000201fc04e807303a6030406b80d902261ac4422881b004e02c43638505080e3b5c0d283b701561d5c5a64027909a2054421902d013248540474021800e308c022800f099e1c9a00ac0d70136000400a807f095a027480885652009005600084b90b6e0782000c0c101ae03640898089000e005400081dd01621b1c36486c526c6141409b80bb00e6101c017816b00aa026c13193910f0209b425c80a1091609040158021004e012402980351da9014e28e85691cf5009e09885691ded000606b809b00e6005400380c101b2044c044921b00fe014c8088001004e02b4091800d023d000609980ef00b60c4c00091b480a7015404d807301e6014c026802f006604a40b5828900ba009c05f405580e610c2026c053008e00ba019c0a5001a2f6200ac0070182035c06c8113011200540e3803300fe486c0f9811680670454019850f022e010a00ac0070182035c06c81130112005403f811500661e04021c045014a003c01883831866016461a4033822a01cc0174031870630e2017c0cd001600c476b8119005d005600380c101ae03640898089243607cc05886c70d8a005400580310a0a033425c8407014201d411c82410cce334a00ac01501b2486c05886c50d921b1c06b81f3087a077408391a5000e0304089808926c604dc282840f0c3602ec0b580a109164e4404580650482028c010803301c60a1c17683b3004603d40fe80e90d85008613e87990502008416e82b1077500ce0608263051a00dc01680ed0be600cc2ca8513048e371a019cef91d8e467c7c4401581b2486c05886c7002a05ac9b1403198320e0c5d4400b8016307a00ac0d9243602c436385050222036490d80b10d8a469423d81dd03e6169408380070182035c08980250142122c045805b272200546a38d3b0a2a0bf40978168802b044402680c101ae036428884a7037603340b4805710021ffc3f590c1101a16840188015005a0bb4146402d859e00b200ac0150fd234bc1b28fbe8063033413e87990502338c16e8b57169202cc5ac402f98460e0c5d9402d816e017a002c03b000900ae0929018803b03fc05a80c1011a43543b84019803a006407e80511afd00766c18fe302223fca00ccd8501e63f92005c383175d000600e80e700320404064810301b2043c12f8071023a03dc0448001016a1b1c36486c5262a14148fa92610d76002c0fe822d076e01a2014c0291fca3fcc0298fde805300a47f1804d1fb900a608a80511fb1007600c80f7020600749a280010b82022403e807f006200ec04b80fa803b006403e905a8033001c06380eb00023e0a009c0df0169000601780cb000203ac21b40058212003404f40018026041c07f8077003217b429581df023a041c07f80770226000406580c90052007402e80ef00b6062484282ad000900a604080291b2e01446d1402981fa03cc808401d8112018a00cc013020e03fc03b8113000203e408280cb019200bc015801d0c76107493086bb0d4e195c0198019015e141a013c5850b26003a00cc0c700e60224064815f016a4e4436480e107b20ecc01d801f004601b2009c10701fe01dc07c8105005e00ac013801d01be046c0448507063601541dd400181a2041c07f802f019601cc21b8077003a035c060841d020a03e40158027021e)) (q (ReplayFast.packedGroup 3 0x3f0c17190110b32164c2cd810b007e000c6ab8e15048e0b0403387a11eb1003e0368015008e3b7c04f80450b1a4042002c01300fe0024075800b0002044c0448007007601b40068015008e16dc002809f023a01142c6822d001e00940208f591fca081c3a24009800e004404481130002002c07580130012021c00c806d00761f341db804f02be0f4c00f80228033005403680470076027c022858d004a0062008c0890002004c00a800901d601b401d800b02260424008866b087a011c809863b00de00667f283b7003d005601d803c8023002404480eb000201b401d801302260edc1e9801f087a011404f80910f62) (q (ReplayFast.packedGroup 1 0x2c4363807b0076003403680030a0e14140ed8297009e391c88580370022385c16091a71eb500462c9807902160274270811d1efd000e01d80171f0e) (ReplayFast.packedGroup 0 0xc5000a004c0758edf000e00240058001011201b400a8047001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34360 : (runProg 6 (evenMask 217) (s34360,get4 s34360 0) p34360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h64 h76 h78 h94 h96 h100 h106 h111 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s34360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,Z7802,(R u1 Z4 1)⟩,⟨Z875,Z4711,Z875,Z875⟩,⟨(R u65 Z1703 65),(R Z5447 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),Z6985,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z194,(R Z4051 u78 78),Z194,Z194⟩,⟨(R u116 Z1003 116),(R (R Z4998 u78 78) u100 100),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1931,(R Z5680 u100 100),Z1931,Z1931⟩,⟨Z2852,Z7194,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z366 71),Z4248,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5108,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2164 106),Z5854,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7392 u111 111),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z602,(R Z4478 u100 100),Z602,Z602⟩,⟨Z1393,(R Z5352 u100 100),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6850,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3471,Z7607,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R Z4910 u78 78),Z905,Z905⟩,⟨Z1768,Z5479,Z1768,Z1768⟩,⟨Z2665,Z7026,Z2665,Z2665⟩⟩,⟨⟨Z292,(R Z4100 u78 78),Z292,Z292⟩,⟨Z1054,(R Z5033 u78 78),Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z5726,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2874,Z7241,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z424 65),Z4286,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1221,Z5165,Z1221,Z1221⟩,⟨Z2212,Z6720,Z2212,Z2212⟩,⟨Z3318,Z7461,Z3318,Z3318⟩⟩,⟨⟨Z653,Z4547,Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),Z5370,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z6875 u111 111),Z2426,Z2426⟩,⟨Z3524,Z7656,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,(R Z4941 u78 78),Z940,Z940⟩,⟨Z1819,Z5496,Z1819,Z1819⟩,⟨(R u116 (R Z2718 u100 100) 116),Z7075,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4128,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1088,(R Z5054 u78 78),Z1088,Z1088⟩,⟨Z2042,Z5794,Z2042,Z2042⟩,⟨(R u57 Z2946 57),Z7272,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4322 u100 100),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1271 121),Z5206,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6772,Z2248,Z2248⟩,⟨Z3372,Z7482,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z4632,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1557 32),Z5396,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6900,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3594,Z7713,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4960 u78 78),Z969,Z969⟩,⟨Z1897,Z5559,Z1897,Z1897⟩,⟨(R (R Z2770 u118 118) u125 125),Z7141,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z334,Z4178,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5084,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u100 100),Z5821,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3031 57),Z7300,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4362,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1346 28),Z5302,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u76 Z2287 76),Z6811,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3424,(R Z7554 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4671,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u32 Z1614 32),Z5413,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6937,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3651,Z7776,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7822,(R u1 Z12 1)⟩,⟨Z885,Z4722,Z885,Z885⟩,⟨Z1715,(R Z5452 u100 100),Z1715,Z1715⟩,⟨(R u116 Z2645 116),Z6991,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4063 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 Z1012 116),(R Z5007 u78 78),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1957,(R Z5687 u100 100),Z1957,Z1957⟩,⟨Z2856,(R Z7199 u111 111),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z370 71),Z4259,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,(R Z5130 u100 100),Z1177,Z1177⟩,⟨(R (R u106 Z2186 106) u122 122),Z5858,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3228,Z7428,Z3228,Z3228⟩⟩,⟨⟨Z620,(R Z4490 u100 100),Z620,Z620⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5357 u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2404,Z6856,Z2404,Z2404⟩,⟨Z3491,(R Z7615 u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z910,(R Z4917 u78 78),Z910,Z910⟩,⟨Z1782,Z5483,Z1782,Z1782⟩,⟨(R u116 Z2697 116),Z7047,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4108 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1062,(R Z5037 u78 78),Z1062,Z1062⟩,⟨(R u7 Z1996 7),Z5730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,(R Z7245 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),Z4294,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1230 u96 96),Z5171,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2223,Z6733,Z2223,Z2223⟩,⟨Z3322,(R Z7465 u111 111),Z3322,Z3322⟩⟩,⟨⟨Z663,Z4596,Z663,Z663⟩,⟨(R u94 Z1476 94),Z5384,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2459,Z6886,Z2459,Z2459⟩,⟨Z3533,Z7673,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z945,(R Z4946 u78 78),Z945,Z945⟩,⟨Z1825,Z5501,Z1825,Z1825⟩,⟨(R (R Z2740 u54 54) u61 61),Z7089,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4136,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5061 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2052,Z5800,Z2052,Z2052⟩,⟨(R u121 Z2957 121),Z7278,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4336,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),Z5213,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2265 u12 12) u42 42),Z6785,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),Z4647,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1590,Z5400,Z1590,Z1590⟩,⟨(R u57 Z2518 57),Z6911,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7718,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z4965 u78 78),Z973,Z973⟩,⟨Z1903,Z5569,Z1903,Z1903⟩,⟨Z2827,Z7153,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z338 7),Z4184,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5088,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨(R u121 Z3045 121),Z7326,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z581 76),Z4368,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1378,Z5316,Z1378,Z1378⟩,⟨Z2310,Z6817,Z2310,Z2310⟩,⟨Z3430,Z7572,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z823 1),Z4686,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5417,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6941,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3661,Z7781,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R Z7827 u111 111),(R u1 Z16 1)⟩,⟨Z892,Z4730,Z892,Z892⟩,⟨Z1744,Z5462,Z1744,Z1744⟩,⟨(R u116 Z2649 116),Z7016,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4080 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1025,(R Z5022 u78 78),Z1025,Z1025⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5699 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2863,Z7221,Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),(R Z4268 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1197 32),(R Z5136 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2194,Z5862,Z2194,Z2194⟩,⟨(R (R Z3234 u61 61) u64 64),Z7438,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z638,(R Z4500 u100 100),Z638,Z638⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5361 u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2412,Z6863,Z2412,Z2412⟩,⟨Z3501,Z7622,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z914,(R Z4922 u78 78),Z914,Z914⟩,⟨Z1790,Z5487,Z1790,Z1790⟩,⟨(R u116 Z2705 116),Z7060,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4114 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1072,(R Z5041 u78 78),Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z5741,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7259,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4303,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R Z1234 u96 96),Z5176,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2236 u111 111),Z6753,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3335,(R Z7471 u111 111),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),Z4615,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z5388,Z1487,Z1487⟩,⟨Z2472,Z6890,Z2472,Z2472⟩,⟨Z3550,Z7698,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,(R Z4950 u78 78),Z952,Z952⟩,⟨Z1833,Z5506,Z1833,Z1833⟩,⟨(R Z2745 u61 61),Z7112,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4162,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,Z5073,Z1108,Z1108⟩,⟨Z2059,Z5812,Z2059,Z2059⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7284 u111 111),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z523 76),Z4343,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1290 28),Z5221,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u106 Z2271 106),Z6789,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3388,Z7533,Z3388,Z3388⟩⟩,⟨⟨(R Z754 u111 111),Z4655,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1600 u96 96),Z5405,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2542 121),Z6923,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7723,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3880,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z981 28),(R Z4976 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1919,Z5576,Z1919,Z1919⟩,⟨Z2836,Z7162,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),Z4192,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5094,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5845,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3055 121),Z7366,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4408,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1385,Z5321,Z1385,Z1385⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6831,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3446,Z7587,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),Z4695,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1675 1),Z5424,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2613,Z6955,Z2613,Z2613⟩,⟨Z3670,Z7786,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R Z7837 u111 111),(R u65 Z20 65)⟩,⟨Z901,(R Z4905 u78 78),Z901,Z901⟩,⟨Z1757,Z5475,Z1757,Z1757⟩,⟨Z2656,Z7021,Z2656,Z2656⟩⟩,⟨⟨Z269,(R Z4092 u78 78),Z269,Z269⟩,⟨Z1047,(R Z5027 u78 78),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R Z5705 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z7232,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z415 65),Z4280,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1209,Z5160,Z1209,Z1209⟩,⟨Z2202,Z6715,Z2202,Z2202⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7455,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4510 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1458,Z5366,Z1458,Z1458⟩,⟨Z2418,Z6869,Z2418,Z2418⟩,⟨Z3517,Z7636,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,(R Z4934 u78 78),Z924,Z924⟩,⟨(R Z1814 u100 100),Z5491,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2714 116),Z7069,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4120 u78 78),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1076,(R Z5047 u78 78),Z1076,Z1076⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨(R u116 Z2923 116),Z7265,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u106 Z476 106),Z4310,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1248 57),Z5190,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u111 111),Z6760,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3353,(R Z7476 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),Z4623,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5392,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2502 u110 110) u111 111),Z6895,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3568,Z7706,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,(R Z4955 u78 78),Z964,Z964⟩,⟨Z1879,(R Z5531 u100 100),Z1879,Z1879⟩,⟨Z2764,Z7122,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),Z4172,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1116 94),Z5080,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2072,Z5817,Z2072,Z2072⟩,⟨(R u57 Z3021 57),Z7294,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z531,Z4351,Z531,Z531⟩,⟨(R u94 Z1331 94),Z5282,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u76 Z2278 76),Z6802,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3413,Z7548,Z3413,Z3413⟩⟩,⟨⟨(R u32 Z774 32),Z4666,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1604 u96 96),Z5409,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2550 121),Z6928,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,Z7769,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3884,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z997,(R (R Z4993 u78 78) u100 100),Z997,Z997⟩,⟨Z1923,Z5586,Z1923,Z1923⟩,⟨Z2848,Z7182,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),Z4234,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5098,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),Z5850,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z7380 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4416,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1389 u92 92),Z5325,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6835,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3456,(R Z7602 u111 111),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),Z4703,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z5428,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2634 u52 52),Z6976,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3696,Z7793,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,Z7808,(R u1 Z5 1)⟩,⟨Z877,Z4712,Z877,Z877⟩,⟨(R u65 Z1704 65),(R Z5448 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2642 116),Z6986,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4052 u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 Z1006 116),(R (R Z5000 u78 78) u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1937,(R Z5682 u100 100),Z1937,Z1937⟩,⟨Z2853,Z7195,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z367 71),Z4250,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),Z5113,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2177 106),Z5855,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u116 Z3105 116),Z7405,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z609,(R Z4484 u100 100),Z609,Z609⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5354 u100 100),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6851,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3472,Z7612,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z906,(R Z4913 u78 78),Z906,Z906⟩,⟨Z1771,Z5480,Z1771,Z1771⟩,⟨(R u116 Z2693 116),(R Z7031 u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4103 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1056,(R Z5034 u78 78),Z1056,Z1056⟩,⟨(R u7 Z1992 7),Z5727,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2875,Z7242,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z427 65),Z4288,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z5167,Z1224,Z1224⟩,⟨Z2214,Z6725,Z2214,Z2214⟩,⟨Z3319,Z7462,Z3319,Z3319⟩⟩,⟨⟨Z654,Z4548,Z654,Z654⟩,⟨(R (R Z1471 u30 30) u61 61),Z5371,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2427,(R Z6878 u111 111),Z2427,Z2427⟩,⟨Z3527,Z7659,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R Z4943 u78 78),Z941,Z941⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨Z2719,Z7076,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),Z4130,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5056 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2044,Z5796,Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7273,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z493,(R Z4324 u100 100),Z493,Z493⟩,⟨(R u121 Z1274 121),Z5207,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6773,Z2250,Z2250⟩,⟨Z3373,(R Z7483 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z728,Z4642,Z728,Z728⟩,⟨(R u32 Z1560 32),Z5397,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2507,Z6901,Z2507,Z2507⟩,⟨Z3595,Z7714,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,(R Z4962 u78 78),Z970,Z970⟩,⟨Z1898,Z5564,Z1898,Z1898⟩,⟨(R Z2771 u125 125),Z7145,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4179,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5085,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2080,Z5822,Z2080,Z2080⟩,⟨(R u57 Z3032 57),Z7301,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z576 76),Z4364,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1347 28),Z5310,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2295,Z6812,Z2295,Z2295⟩,⟨Z3425,Z7556,Z3425,Z3425⟩⟩,⟨⟨Z811,Z4675,Z811,Z811⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5414,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6938,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3654,Z7777,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3742,Z7823,(R u1 Z13 1)⟩,⟨Z887,Z4723,Z887,Z887⟩,⟨Z1724,(R Z5453 u100 100),Z1724,Z1724⟩,⟨(R u116 Z2646 116),Z7003,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4064 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1015 116),(R Z5008 u78 78),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1963,(R Z5691 u100 100),Z1963,Z1963⟩,⟨Z2859,Z7209,Z2859,Z2859⟩⟩,⟨⟨Z386,(R Z4265 u100 100),Z386,Z386⟩,⟨Z1182,(R Z5131 u100 100),Z1182,Z1182⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5859,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3231,Z7433,Z3231,Z3231⟩⟩,⟨⟨Z621,(R Z4494 u100 100),Z621,Z621⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5358 u100 100),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2406,Z6857,Z2406,Z2406⟩,⟨Z3495,Z7618,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R Z4918 u78 78),Z911,Z911⟩,⟨Z1787,Z5484,Z1787,Z1787⟩,⟨(R u116 Z2699 116),Z7055,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4111 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1064,(R Z5038 u78 78),Z1064,Z1064⟩,⟨(R u7 Z1997 7),Z5732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z7247,Z2888,Z2888⟩⟩,⟨⟨Z436,Z4295,Z436,Z436⟩,⟨Z1231,Z5172,Z1231,Z1231⟩,⟨Z2224,Z6742,Z2224,Z2224⟩,⟨Z3325,Z7468,Z3325,Z3325⟩⟩,⟨⟨(R Z673 u30 30),Z4603,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u94 Z1479 94),Z5385,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2461,Z6887,Z2461,Z2461⟩,⟨Z3534,(R Z7675 u111 111),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z947,(R Z4947 u78 78),Z947,Z947⟩,⟨Z1827,Z5502,Z1827,Z1827⟩,⟨(R (R Z2741 u54 54) u61 61),Z7101,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4142 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5064,Z1103,Z1103⟩,⟨Z2053,Z5804,Z2053,Z2053⟩,⟨(R u121 Z2961 121),Z7279,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4339,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),Z5215,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2266 u12 12) u42 42),Z6786,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3384,Z7508,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),Z4650,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1592,Z5401,Z1592,Z1592⟩,⟨(R u121 Z2535 121),Z6916,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,Z7719,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z975 28),(R Z4971 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1905,Z5570,Z1905,Z1905⟩,⟨Z2830,Z7157,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),Z4186,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5090 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),Z5840,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z7337,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4376 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1379,Z5318,Z1379,Z1379⟩,⟨(R Z2321 u61 61),Z6818,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3441,Z7579,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),Z4687,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),(R Z5419 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6942,Z2596,Z2596⟩,⟨Z3663,Z7782,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,Z7829,(R u1 Z17 1)⟩,⟨Z894,Z4731,Z894,Z894⟩,⟨(R u106 Z1746 106),Z5463,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2651,Z7017,Z2651,Z2651⟩⟩,⟨⟨Z247,(R Z4087 u78 78),Z247,Z247⟩,⟨Z1032,(R Z5023 u78 78),Z1032,Z1032⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5701 u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2864,Z7223,Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),Z4271,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1200 32),(R Z5137 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2196,Z5864,Z2196,Z2196⟩,⟨Z3255,Z7440,Z3255,Z3255⟩⟩,⟨⟨Z641,(R Z4502 u100 100),Z641,Z641⟩,⟨(R u28 Z1409 28),(R Z5362 u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2413,Z6864,Z2413,Z2413⟩,⟨Z3503,(R Z7624 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨Z915,(R Z4931 u78 78),Z915,Z915⟩,⟨Z1791,Z5488,Z1791,Z1791⟩,⟨(R u116 Z2707 116),Z7061,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4115 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1073,(R Z5042 u78 78),Z1073,Z1073⟩,⟨(R u71 Z2016 71),Z5745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2910 116),Z7261,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),Z4306,(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1235,Z5181,Z1235,Z1235⟩,⟨(R Z2237 u111 111),Z6755,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3341,Z7473,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),Z4616,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1499 u125 125),Z5389,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2479 u64 64),Z6892,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3563,Z7699,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,(R Z4951 u78 78),Z954,Z954⟩,⟨Z1836,Z5507,Z1836,Z1836⟩,⟨Z2757,Z7117,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z327 71),Z4163,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1110 94),(R Z5076 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2064,Z5813,Z2064,Z2064⟩,⟨Z3018,Z7286,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z525 76),Z4344,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1302 28),Z5234,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6794,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨Z3390,Z7535,Z3390,Z3390⟩⟩,⟨⟨Z758,Z4659,Z758,Z758⟩,⟨(R Z1601 u96 96),Z5406,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2544 121),Z6924,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3632,Z7726,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3881,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z982,(R Z4977 u78 78),Z982,Z982⟩,⟨Z1920,Z5579,Z1920,Z1920⟩,⟨Z2839,(R Z7167 u111 111),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z343 7),Z4195,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),Z5095,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5846,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3056 121),Z7371,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4411,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1386,Z5322,Z1386,Z1386⟩,⟨(R (R Z2346 u110 110) u125 125),Z6832,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3447,Z7598,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z849 65),Z4698,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5425,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,Z6965,Z2629,Z2629⟩,⟨Z3689,Z7787,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R Z7843 u111 111),(R u65 Z21 65)⟩,⟨Z902,(R Z4906 u78 78),Z902,Z902⟩,⟨(R u106 Z1758 106),Z5476,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2657,Z7022,Z2657,Z2657⟩⟩,⟨⟨Z270,(R Z4095 u78 78),Z270,Z270⟩,⟨Z1048,(R Z5030 u78 78),Z1048,Z1048⟩,⟨(R u7 Z1984 7),(R Z5706 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z7237,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z418 65),Z4282,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,Z5162,Z1212,Z1212⟩,⟨Z2206,Z6716,Z2206,Z2206⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7456,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z649 u78 78),Z4524,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1461,Z5367,Z1461,Z1461⟩,⟨Z2420,(R Z6871 u111 111),Z2420,Z2420⟩,⟨Z3519,Z7637,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R Z4935 u78 78),Z926,Z926⟩,⟨(R Z1815 u100 100),Z5492,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z7070,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4123,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R Z5049 u78 78),Z1077,Z1077⟩,⟨Z2032,Z5789,Z2032,Z2032⟩,⟨(R (R Z2928 u118 118) u128 128),Z7266,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),Z4311,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1265 121),Z5192,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2241 u111 111),(R Z6761 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3355,Z7478,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),Z4624,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u94 (R Z1547 u78 78) 94) u96 96),Z5393,(R (R u94 (R Z1547 u78 78) 94) u96 96),(R (R u94 (R Z1547 u78 78) 94) u96 96)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6896,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3589,Z7707,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z87,Z3841,Z87,Z87⟩,⟨Z966,(R Z4957 u78 78),Z966,Z966⟩,⟨Z1893,Z5540,Z1893,Z1893⟩,⟨(R (R Z2766 u118 118) u125 125),Z7123,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4174,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1119 94),Z5081,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2076,Z5818,Z2076,Z2076⟩,⟨(R u57 Z3022 57),Z7295,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4358,Z535,Z535⟩,⟨(R (R Z1338 u92 92) u122 122),Z5292,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u106 Z2280 106),Z6806,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3415,(R Z7549 u111 111),Z3415,Z3415⟩⟩,⟨⟨(R Z780 u12 12),Z4667,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1605,Z5410,Z1605,Z1605⟩,⟨(R u121 Z2551 121),Z6933,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3645,Z7770,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3886,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z999,(R (R Z4994 u78 78) u100 100),Z999,Z999⟩,⟨Z1924,(R Z5655 u100 100),Z1924,Z1924⟩,⟨Z2849,Z7184,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z363 71),Z4235,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5099,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z5851,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),Z7383,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4418,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R Z1390 u92 92),Z5326,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6838,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3467,Z7604,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z856 65),Z4704,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z5429,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2635 u52 52),Z6978,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,(R Z7795 u111 111),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,Z7819,(R u1 Z6 1)⟩,⟨Z879,Z4715,Z879,Z879⟩,⟨Z1706,(R Z5449 u100 100),Z1706,Z1706⟩,⟨(R u116 Z2643 116),Z6987,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4058 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1008,(R Z5003 u78 78),Z1008,Z1008⟩,⟨Z1951,(R Z5683 u100 100),Z1951,Z1951⟩,⟨Z2854,Z7196,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z368 71),Z4254,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5114,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5856,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7417,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z611,(R Z4486 u100 100),Z611,Z611⟩,⟨(R u28 Z1396 28),(R Z5355 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2402,Z6852,Z2402,Z2402⟩,⟨Z3488,Z7613,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z4914 u78 78),Z908,Z908⟩,⟨Z1773,Z5481,Z1773,Z1773⟩,⟨(R u116 Z2694 116),Z7037,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4104 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1058,(R Z5035 u78 78),Z1058,Z1058⟩,⟨(R u7 Z1993 7),Z5728,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2876,Z7243,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z428 65),Z4291,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1227,Z5169,Z1227,Z1227⟩,⟨Z2217,Z6727,Z2217,Z2217⟩,⟨Z3320,Z7463,Z3320,Z3320⟩⟩,⟨⟨Z657,Z4592,Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),Z5382,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2454,Z6884,Z2454,Z2454⟩,⟨Z3528,Z7668,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z942,(R Z4944 u78 78),Z942,Z942⟩,⟨Z1822,Z5498,Z1822,Z1822⟩,⟨Z2735,Z7077,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4131,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5057,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,Z5797,Z2047,Z2047⟩,⟨(R u121 Z2955 121),Z7274,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z514 u12 12),Z4327,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z5208,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6775,Z2259,Z2259⟩,⟨Z3375,Z7485,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z733 71),Z4643,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1566,Z5398,Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z6906,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z7715 u111 111),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R Z4963 u78 78),Z971,Z971⟩,⟨Z1900,Z5566,Z1900,Z1900⟩,⟨Z2825,Z7146,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4182,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5086,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u100 100),Z5836,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3033 57),Z7303,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4366,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1349 28),Z5313,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u46 Z2297 46),Z6813,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3427,(R Z7561 u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z4683,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5415,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6939,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3656,Z7778,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R Z7824 u111 111),(R u1 Z14 1)⟩,⟨Z888,Z4724,Z888,Z888⟩,⟨Z1735,Z5456,Z1735,Z1735⟩,⟨(R u116 Z2647 116),Z7005,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4067 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1017 u92 92),(R Z5009 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5696 u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2860,Z7218,Z2860,Z2860⟩⟩,⟨⟨Z387,(R Z4266 u100 100),Z387,Z387⟩,⟨(R u32 Z1193 32),(R Z5133 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5860,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7436,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z623,(R Z4495 u100 100),Z623,Z623⟩,⟨(R u28 Z1403 28),(R Z5359 u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2407,Z6858,Z2407,Z2407⟩,⟨Z3498,Z7619,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z912,(R Z4919 u78 78),Z912,Z912⟩,⟨Z1788,Z5485,Z1788,Z1788⟩,⟨(R u116 Z2701 116),Z7056,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4112 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,(R Z5039 u78 78),Z1067,Z1067⟩,⟨(R u71 Z2007 71),Z5734,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7257,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z440,Z4298,Z440,Z440⟩,⟨(R Z1232 u96 96),Z5174,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2230,Z6748,Z2230,Z2230⟩,⟨Z3326,Z7469,Z3326,Z3326⟩⟩,⟨⟨Z705,Z4610,Z705,Z705⟩,⟨(R u94 Z1481 94),Z5386,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2463,Z6888,Z2463,Z2463⟩,⟨Z3545,Z7677,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,(R Z4948 u78 78),Z948,Z948⟩,⟨Z1829,Z5503,Z1829,Z1829⟩,⟨(R (R Z2743 u54 54) u61 61),Z7107,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4154,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 Z1104 94),Z5067,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2055,Z5805,Z2055,Z2055⟩,⟨(R u121 Z2962 121),(R Z7280 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,Z4340,Z519,Z519⟩,⟨Z1282,Z5217,Z1282,Z1282⟩,⟨(R Z2267 u12 12),Z6787,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3385,Z7516,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),Z4652,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1597,Z5402,Z1597,Z1597⟩,⟨(R u121 Z2538 121),Z6919,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3617,(R Z7720 u111 111),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z976,(R Z4972 u78 78),Z976,Z976⟩,⟨Z1911,Z5571,Z1911,Z1911⟩,⟨Z2831,Z7158,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z340 7),Z4187,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5091,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),Z5841,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),Z7347,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4379,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1381,Z5319,Z1381,Z1381⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6823,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3443,Z7582,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),Z4688,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5422,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2602 116),Z6945,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3665,Z7783,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7831 u111 111),(R u1 Z18 1)⟩,⟨Z897,Z4732,Z897,Z897⟩,⟨(R u106 Z1755 106),Z5473,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2652,Z7018,Z2652,Z2652⟩⟩,⟨⟨Z267,(R Z4088 u78 78),Z267,Z267⟩,⟨Z1044,(R Z5025 u78 78),Z1044,Z1044⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5702 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2865,(R Z7224 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R u1 Z405 1),Z4278,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1202 32),Z5141,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2198,Z5868,Z2198,Z2198⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7443,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z644,(R Z4506 u100 100),Z644,Z644⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5364,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2414,Z6865,Z2414,Z2414⟩,⟨Z3505,(R Z7627 u111 111),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z916,(R Z4932 u78 78),Z916,Z916⟩,⟨Z1805,Z5489,Z1805,Z1805⟩,⟨(R u116 Z2710 116),Z7062,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4116 u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1074,(R Z5043 u78 78),Z1074,Z1074⟩,⟨(R u71 Z2019 71),Z5748,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2911 116),(R Z7262 u111 111),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u76 Z469 76),Z4307,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1239 57),Z5185,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u111 111),Z6757,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3351,Z7474,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),Z4619,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5390,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2498,Z6893,Z2498,Z2498⟩,⟨Z3564,Z7701,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z4952 u78 78),Z958,Z958⟩,⟨(R Z1839 u52 52),Z5508,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2758,Z7120,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z328 71),Z4168,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1113 94),Z5077,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2070,Z5815,Z2070,Z2070⟩,⟨(R u57 Z3019 57),(R Z7287 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z526 76),Z4346,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5266,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2274,Z6795,Z2274,Z2274⟩,⟨Z3410,Z7540,Z3410,Z3410⟩⟩,⟨⟨(R u32 Z772 32),Z4662,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1602 u96 96),Z5407,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2547 121),Z6925,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7727 u111 111),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z164,Z3882,Z164,Z164⟩,⟨(R u28 Z984 28),(R Z4978 u78 78),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1921,Z5580,Z1921,Z1921⟩,⟨Z2842,Z7173,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z344 7),(R Z4208 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5096,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5847,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3057 121),Z7377,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4412,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1387,Z5323,Z1387,Z1387⟩,⟨(R (R Z2347 u111 111) u125 125),Z6833,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3449,Z7599,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z851 65),Z4699,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5426,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6971,Z2632,Z2632⟩,⟨Z3690,(R Z7788 u111 111),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z7847 u111 111),(R u65 Z22 65)⟩,⟨Z903,(R Z4907 u78 78),Z903,Z903⟩,⟨(R Z1761 u100 100),Z5477,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z7023,Z2658,Z2658⟩⟩,⟨⟨Z286,(R Z4096 u78 78),Z286,Z286⟩,⟨Z1049,(R Z5031 u78 78),Z1049,Z1049⟩,⟨(R u7 Z1986 7),Z5717,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2872,Z7239,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z421 65),Z4283,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1215,Z5163,Z1215,Z1215⟩,⟨Z2207,Z6717,Z2207,Z2207⟩,⟨(R (R Z3263 u111 111) u125 125),Z7457,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z650 u78 78),Z4528,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1464,Z5368,Z1464,Z1464⟩,⟨Z2423,Z6873,Z2423,Z2423⟩,⟨Z3521,Z7639,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z935,(R Z4937 u78 78),Z935,Z935⟩,⟨(R Z1816 u100 100),Z5493,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z7073,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4124,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z5051 u78 78),Z1079,Z1079⟩,⟨Z2036,Z5790,Z2036,Z2036⟩,⟨(R u57 Z2939 57),(R Z7269 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4315,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u121 Z1268 121),Z5201,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2242,Z6763,Z2242,Z2242⟩,⟨Z3357,Z7479,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),Z4628,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z5394,Z1553,Z1553⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z6897,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3591,Z7708,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,(R Z4958 u78 78),Z967,Z967⟩,⟨Z1894,Z5552,Z1894,Z1894⟩,⟨(R (R Z2767 u118 118) u125 125),Z7127,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4175,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),Z5082,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2077 u100 100),Z5819,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3029 57),Z7298,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z545,Z4359,Z545,Z545⟩,⟨Z1341,Z5296,Z1341,Z1341⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6809,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3418,Z7552,Z3418,Z3418⟩⟩,⟨⟨(R u76 Z791 76),Z4668,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5411,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2556,Z6934,Z2556,Z2556⟩,⟨Z3647,Z7771,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3911,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u116 Z1000 116),(R (R Z4995 u78 78) u100 100),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1925,(R Z5661 u100 100),Z1925,Z1925⟩,⟨Z2850,Z7191,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z364 71),Z4244,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5100,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z5852,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3069,Z7384,Z3069,Z3069⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4420,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R Z1391 u92 92),Z5333,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6848,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3469,Z7605,Z3469,Z3469⟩⟩,⟨⟨Z859,Z4706,Z859,Z859⟩,⟨(R u65 Z1700 65),(R Z5445 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2637 u52 52),Z6981,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3722,Z7798,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z7820 u111 111),(R u1 Z7 1)⟩,⟨Z882,Z4716,Z882,Z882⟩,⟨Z1712,(R Z5451 u100 100),Z1712,Z1712⟩,⟨(R u116 Z2644 116),Z6988,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4059 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5006 u78 78),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1954,(R Z5685 u100 100),Z1954,Z1954⟩,⟨Z2855,Z7197,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z369 71),Z4255,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z5127 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z5857,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3211,Z7423,Z3211,Z3211⟩⟩,⟨⟨Z615,(R Z4487 u100 100),Z615,Z615⟩,⟨(R u28 Z1398 28),(R Z5356 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2403,(R Z6853 u111 111),Z2403,Z2403⟩,⟨Z3489,Z7614,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z909,(R Z4915 u78 78),Z909,Z909⟩,⟨Z1777,Z5482,Z1777,Z1777⟩,⟨(R u116 Z2696 116),Z7042,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z296,(R Z4107 u78 78),Z296,Z296⟩,⟨Z1060,(R Z5036 u78 78),Z1060,Z1060⟩,⟨(R u7 Z1995 7),Z5729,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2877,Z7244,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z430 65),Z4292,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u96 96),Z5170,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2219,Z6732,Z2219,Z2219⟩,⟨Z3321,Z7464,Z3321,Z3321⟩⟩,⟨⟨(R u46 Z661 46),Z4594,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u94 Z1475 94),Z5383,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u46 Z2455 46),Z6885,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3530,Z7672,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z4945 u78 78),Z943,Z943⟩,⟨Z1823,Z5500,Z1823,Z1823⟩,⟨Z2738,Z7078,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),Z4135,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5058,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2049,Z5799,Z2049,Z2049⟩,⟨(R u121 Z2956 121),(R Z7275 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4334,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5210 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6776 u111 111),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3378,Z7495,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z736 71),Z4644,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1579,Z5399,Z1579,Z1579⟩,⟨(R u57 Z2512 57),Z6910,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,Z7717,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z972 28),(R Z4964 u78 78),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1902,Z5567,Z1902,Z1902⟩,⟨Z2826,Z7152,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z4183,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5087,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u100 100),Z5837,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3034 57),Z7314,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z579 76),Z4367,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1358,(R Z5315 u100 100),Z1358,Z1358⟩,⟨(R u46 Z2299 46),(R Z6815 u111 111),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3428,Z7567,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z817 1),Z4684,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5416,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z6940,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3658,(R Z7779 u111 111),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7826,(R u1 Z15 1)⟩,⟨Z891,Z4726,Z891,Z891⟩,⟨(R u106 Z1743 106),Z5457,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u116 Z2648 116),Z7010,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4076 u78 78) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R Z5010 u78 78),Z1023,Z1023⟩,⟨(R Z1973 u118 118),(R Z5698 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2862,Z7220,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z389 1),(R Z4267 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,(R Z5135 u100 100),Z1195,Z1195⟩,⟨Z2189,Z5861,Z2189,Z2189⟩,⟨(R (R Z3233 u61 61) u64 64),Z7437,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z625,(R Z4498 u100 100),Z625,Z625⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5360 u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2408,Z6859,Z2408,Z2408⟩,⟨Z3500,(R Z7620 u111 111),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,(R Z4921 u78 78),Z913,Z913⟩,⟨Z1789,Z5486,Z1789,Z1789⟩,⟨(R u116 Z2703 116),Z7059,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4113 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1070,(R Z5040 u78 78),Z1070,Z1070⟩,⟨(R u71 Z2010 71),Z5736,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7258,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4300,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1233 u96 96),Z5175,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2235,Z6752,Z2235,Z2235⟩,⟨Z3328,Z7470,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),Z4614,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z5387,Z1485,Z1485⟩,⟨(R u46 Z2465 46),Z6889,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3546,Z7684,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R Z4949 u78 78),Z950,Z950⟩,⟨Z1831,Z5504,Z1831,Z1831⟩,⟨(R (R Z2744 u54 54) u61 61),Z7111,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4159,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1107 94),Z5071,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2058,Z5810,Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z7282,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4342,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1288,Z5220,Z1288,Z1288⟩,⟨(R u106 Z2269 106),Z6788,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3386,Z7518,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1598,Z5403,Z1598,Z1598⟩,⟨(R u121 Z2541 121),Z6920,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,Z7722,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3875,Z160,Z160⟩,⟨(R u28 Z978 28),(R Z4973 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1914,Z5575,Z1914,Z1914⟩,⟨Z2834,Z7159,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z341 7),Z4191,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5093,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5842,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3048 121),Z7364,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z587 76),Z4403,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1384,Z5320,Z1384,Z1384⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6825,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3445,(R Z7585 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),Z4690,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z5423,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6953,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3666,(R Z7784 u111 111),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7836,(R u65 Z19 65)⟩,⟨Z899,(R Z4904 u78 78),Z899,Z899⟩,⟨(R u106 Z1756 106),Z5474,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2655,(R Z7019 u111 111),Z2655,Z2655⟩⟩,⟨⟨Z268,(R Z4091 u78 78),Z268,Z268⟩,⟨Z1046,(R Z5026 u78 78),Z1046,Z1046⟩,⟨Z1977,(R Z5704 u100 100),Z1977,Z1977⟩,⟨Z2866,Z7227,Z2866,Z2866⟩⟩,⟨⟨Z410,Z4279,Z410,Z410⟩,⟨Z1205,Z5146,Z1205,Z1205⟩,⟨Z2200,Z6713,Z2200,Z2200⟩,⟨(R (R Z3259 u125 125) u128 128),Z7454,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4508 u100 100),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1447,Z5365,Z1447,Z1447⟩,⟨Z2417,(R Z6866 u111 111),Z2417,Z2417⟩,⟨Z3506,Z7634,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z4933 u78 78),Z917,Z917⟩,⟨(R Z1813 u100 100),Z5490,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7064,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4119 u78 78),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1075,(R Z5045 u78 78),Z1075,Z1075⟩,⟨(R u71 Z2022 71),Z5750,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,Z7264,Z2914,Z2914⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4308,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u57 Z1242 57),Z5188,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2239,Z6758,Z2239,Z2239⟩,⟨Z3352,Z7475,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),Z4620,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5391,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z6894,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3566,Z7705,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3839,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R Z4954 u78 78) u100 100),Z961,Z961⟩,⟨Z1871,(R Z5525 u100 100),Z1871,Z1871⟩,⟨Z2761,Z7121,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),Z4170,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z5079,Z1114,Z1114⟩,⟨Z2071,Z5816,Z2071,Z2071⟩,⟨(R u57 Z3020 57),(R Z7291 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4350,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u94 Z1319 94),Z5279,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u76 Z2275 76),Z6800,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3412,Z7546,Z3412,Z3412⟩⟩,⟨⟨Z773,Z4663,Z773,Z773⟩,⟨(R Z1603 u96 96),Z5408,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,Z7729,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3883,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u28 Z987 28),(R (R Z4991 u78 78) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1922,Z5582,Z1922,Z1922⟩,⟨Z2843,Z7179,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z361 71),Z4220,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5097,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),Z5848,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),Z7379,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4415,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1388 u92 92),Z5324,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6834,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3451,Z7601,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z853 65),Z4702,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z5427,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2633,Z6975,Z2633,Z2633⟩,⟨Z3691,(R Z7791 u111 111),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z7850 u111 111),(R u65 Z23 65)⟩,⟨Z904,(R (R Z4909 u78 78) u100 100),Z904,Z904⟩,⟨Z1765,Z5478,Z1765,Z1765⟩,⟨Z2659,(R Z7024 u111 111),Z2659,Z2659⟩⟩,⟨⟨Z289,(R Z4099 u78 78),Z289,Z289⟩,⟨Z1050,(R Z5032 u78 78),Z1050,Z1050⟩,⟨(R u7 Z1987 7),Z5723,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2873,Z7240,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z422 65),Z4284,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1220,Z5164,Z1220,Z1220⟩,⟨Z2210,Z6719,Z2210,Z2210⟩,⟨Z3317,(R Z7458 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z651,Z4535,Z651,Z651⟩,⟨(R (R Z1469 u30 30) u61 61),Z5369,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,Z6874,Z2425,Z2425⟩,⟨Z3522,Z7654,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,(R (R Z4940 u78 78) u100 100),Z938,Z938⟩,⟨Z1817,Z5494,Z1817,Z1817⟩,⟨(R u116 (R Z2717 u100 100) 116),Z7074,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4127,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z5052 u78 78),Z1082,Z1082⟩,⟨Z2041,Z5793,Z2041,Z2041⟩,⟨(R u57 Z2945 57),Z7271,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z4316,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,⟨(R u121 Z1270 121),Z5204,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,Z6764,Z2247,Z2247⟩,⟨Z3359,(R Z7480 u111 111),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),Z4631,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1554 32),Z5395,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6898 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3593,Z7712,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,(R Z4959 u78 78),Z968,Z968⟩,⟨Z1895,Z5558,Z1895,Z1895⟩,⟨(R (R Z2769 u118 118) u125 125),Z7139,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4176,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,Z5083,Z1129,Z1129⟩,⟨(R Z2078 u100 100),Z5820,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3030 57),Z7299,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4360,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1343 28),Z5301,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6810,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3422,Z7553,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z802 76),Z4670,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5412,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2560,Z6935,Z2560,Z2560⟩,⟨Z3649,Z7772,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3927 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1002,(R (R Z4996 u78 78) u100 100),Z1002,Z1002⟩,⟨Z1928,(R Z5673 u100 100),Z1928,Z1928⟩,⟨Z2851,Z7193,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z365 71),Z4247,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5101,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z5853,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z7385 u111 111),Z3071,Z3071⟩⟩,⟨⟨Z599,(R Z4472 u100 100),Z599,Z599⟩,⟨(R Z1392 u92 92),Z5336,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6849,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3470,Z7606,Z3470,Z3470⟩⟩,⟨⟨Z864,Z4707,Z864,Z864⟩,⟨(R u65 Z1701 65),(R Z5446 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2638 u52 52),Z6984,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3725,Z7799,Z3725,Z3725⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34360 ok34360)
